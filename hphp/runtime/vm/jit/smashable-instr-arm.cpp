/*
   +----------------------------------------------------------------------+
   | HipHop for PHP                                                       |
   +----------------------------------------------------------------------+
   | Copyright (c) 2010-present Facebook, Inc. (http://www.facebook.com)  |
   +----------------------------------------------------------------------+
   | This source file is subject to version 3.01 of the PHP license,      |
   | that is bundled with this package in the file LICENSE, and is        |
   | available through the world-wide-web at the following url:           |
   | http://www.php.net/license/3_01.txt                                  |
   | If you did not receive a copy of the PHP license and are unable to   |
   | obtain it through the world-wide-web, please send a note to          |
   | license@php.net so we can mail you a copy immediately.               |
   +----------------------------------------------------------------------+
*/

#include "hphp/runtime/vm/jit/smashable-instr-arm.h"

#include "hphp/runtime/vm/jit/abi-arm.h"
#include "hphp/runtime/vm/jit/alignment.h"
#include "hphp/runtime/vm/jit/align-arm.h"
#include "hphp/runtime/vm/jit/cg-meta.h"
#include "hphp/runtime/vm/jit/service-requests.h"
#include "hphp/runtime/vm/jit/smashable-instr.h"
#include "hphp/runtime/vm/jit/tc.h"
#include "hphp/runtime/vm/jit/vasm-util-arm.h"

#include "hphp/util/asm-x64.h"
#include "hphp/util/configs/jit.h"
#include "hphp/util/configs/repo.h"
#include "hphp/util/data-block.h"

#include "hphp/vixl/hphp-compat.h"

namespace HPHP::jit::arm {

namespace {

// Snapshot each instruction once when decoding a live site.
uint32_t readInstWord(TCA addr) {
  assert_flog(addr != nullptr, "readInstWord: null address\n");
  assert_flog(
    (reinterpret_cast<uintptr_t>(addr) & 3) == 0,
    "readInstWord: {} is not 4-byte aligned\n", addr);
  return __atomic_load_n(reinterpret_cast<const uint32_t*>(addr),
                         __ATOMIC_RELAXED);
}

/*
 * One instruction, read once.  The decoded view points into this object, so
 * the copy and the pointer share a lifetime; a free function handing back a
 * pointer into its argument reads like a cast but dangles the moment it is
 * passed a temporary.
 */
struct Word {
  explicit Word(TCA addr) : raw{readInstWord(addr)} {}

  const vixl::Instruction* operator->() const {
    return vixl::Instruction::CastConst(
      reinterpret_cast<const uint8_t*>(&raw));
  }

  uint32_t raw;
};

bool isNopWord(const Word& w) {
  using namespace vixl;
  return w->Mask(SystemHintFMask) == SystemHintFixed && w->ImmHint() == NOP;
}

bool isNearLdrWord(const Word& w) {
  using namespace vixl;
  return w->Mask(LoadLiteralMask) == LDR_w_lit;
}

bool isUnsignedLdrWord(const Word& w) {
  using namespace vixl;
  return w->Mask(LoadStoreUnsignedOffsetMask) == LDR_w_unsigned;
}

/*
 * The inline site named by `inst`, read once per word.
 *
 * `inst` is the site start (LDR near, ADRP far) or, for a far site reached
 * from a return address, its LDR. An optimized site has NOPs in place of
 * the load. A live bind can leave the load intact. Both stop matching
 * once the branch is direct.
 */
struct InlineLoad {
  bool ok{false};
  bool far{false};
  TCA  start{nullptr};    // ADRP for far, LDR for near
  TCA  literal{nullptr};
  TCA  branch{nullptr};   // the B{L}R the load feeds
  uint32_t branchWord{0};

  explicit operator bool() const { return ok; }
};

/*
 * What smashableCallFromRet() relies on: the LDR is always the word before the
 * branch, so subtracting the site length from a return address lands on it for
 * both forms -- a far site's ADRP is a prefix and does not change the distance.
 * The backward parse in readInlineLoad() only works while this holds.
 */
static_assert(smashableCallLenInline() == 2 * vixl::kInstructionSize);
static_assert(smashableJmpLenInline() == 2 * vixl::kInstructionSize);

InlineLoad readInlineLoad(TCA inst, uint32_t branchMask, uint32_t branchOp) {
  using namespace vixl;
  InlineLoad r;

  auto const w1 = Word{inst};
  if (isNopWord(w1)) return r;

  // The LDR, wherever it turned out to be; its Rt has to be what the branch
  // indirects through.
  uint32_t ldrReg = 0;

  if (isNearLdrWord(w1)) {
    r.far = false;
    r.start = inst;
    ldrReg = w1->GetRt();
    r.literal = inst + w1->GetImmLLiteral() * kInstructionSize;
  } else if (w1->IsAdrp()) {
    auto const w2 = Word{inst + kInstructionSize};
    if (!isUnsignedLdrWord(w2)) return r;
    if (w1->GetRd() != w2->GetRn() || w1->GetRd() != w2->GetRt()) return r;
    r.far = true;
    r.start = inst;
    ldrReg = w2->GetRt();
    auto const page = reinterpret_cast<uintptr_t>(
      w1->GetImmPCOffsetTarget(Instruction::CastConst(inst)));
    r.literal = reinterpret_cast<TCA>(
      page + (w2->GetImmLSUnsigned() << w2->GetSizeLS()));
  } else if (isUnsignedLdrWord(w1)) {
    // A far site named by its LDR, which is what subtracting a fixed length
    // from a return address gives -- see smashableCallFromRet().  The ADRP is
    // identified by the register the LDR indexes, not by assuming a length.
    auto const adrpAddr = inst - kInstructionSize;
    auto const w0 = Word{adrpAddr};
    if (!w0->IsAdrp()) return r;
    if (w0->GetRd() != w1->GetRn() || w0->GetRd() != w1->GetRt()) return r;
    r.far = true;
    r.start = adrpAddr;
    ldrReg = w1->GetRt();
    auto const page = reinterpret_cast<uintptr_t>(
      w0->GetImmPCOffsetTarget(Instruction::CastConst(adrpAddr)));
    r.literal = reinterpret_cast<TCA>(
      page + (w1->GetImmLSUnsigned() << w1->GetSizeLS()));
  } else {
    return r;
  }

  r.branch = r.start + (r.far ? 2 : 1) * kInstructionSize;
  auto const wb = Word{r.branch};
  if (wb->Mask(branchMask) != branchOp) return r;
  if (wb->Rn() != ldrReg) return r;

  r.branchWord = wb.raw;
  r.ok = true;
  return r;
}

void assertInlineLiteralOutsideSite(const InlineLoad& load,
                                    const char* what) {
  assert_flog(
    load.literal + sizeof(uint32_t) <= load.start ||
      load.literal >= load.branch + vixl::kInstructionSize,
    "{}: site {} has its literal at {}, inside the site itself\n",
    what, load.start, load.literal
  );
}

}

///////////////////////////////////////////////////////////////////////////////

static bool useSmashedCallInline() { return Cfg::Jit::ArmInlineSmashableCall; }
static bool useSmashedJmpInline() { return Cfg::Jit::ArmInlineSmashableJmp; }

size_t smashableCallLenActual() {
  return useSmashedCallInline() ? smashableCallLenInline()
                                : smashableCallLenVeneer();
}

TCA smashableCallStart(TCA inst) {
  if (!useSmashedCallInline()) return inst;
  auto const load = readInlineLoad(
    inst, vixl::UnconditionalBranchToRegisterMask, vixl::BLR);
  return load ? load.start : nullptr;
}

size_t smashableJmpLenActual() {
  return useSmashedJmpInline() ? smashableJmpLenInline()
                               : smashableJmpLenVeneer();
}

///////////////////////////////////////////////////////////////////////////////

/*
 * For smashable jmps and calls in ARM, we emit the target address straight
 * into the instruction stream, and then do a pc-relative load to read it.
 *
 * This neatly sidesteps the problem of concurrent modification and execution,
 * as well as the problem of 19- and 26-bit jump offsets (not big enough).  It
 * does, however, entail an indirect jump.
 */

void emitPooledLiteralLoad(vixl::MacroAssembler& a,
                           CodeBlock& cb,
                           CGMeta& meta,
                           uint64_t val,
                           vixl::Register dst,
                           uint8_t width,
                           bool smashable,
                           bool emitFarLiteral) {
  auto const loadStart = cb.frontier();

  if (emitFarLiteral) {
    auto const base = vixl::Register(dst.GetCode(), 64);
    a.adrp(base, int64_t{0});
    a.Ldr(dst, vixl::MemOperand(base, 0));
  } else {
    vixl::Label data;
    a.bind(&data);
    a.Ldr(dst, &data);
  }

  poolLiteral(
    cb,
    meta,
    val,
    width,
    smashable,
    loadStart,
    emitFarLiteral
  );
}

TCA emitSmashableMovq(CodeBlock& cb, CGMeta& meta, uint64_t imm,
                      PhysReg d, bool emitFarLiteral) {
  align(cb, &meta, Alignment::SmashMovq, AlignContext::Live);

  vixl::MacroAssembler a { cb };

  auto const sync_start = cb.frontier();
  auto const the_start = cb.frontier();
  meta.smashableLocations.insert(the_start);

  emitPooledLiteralLoad(a, cb, meta, imm, x2a(d), 64, true, emitFarLiteral);

  cb.sync(sync_start);
  return the_start;
}

///////////////////////////////////////////////////////////////////////////////
// emitSmashableCall

TCA emitSmashableCallInline(CodeBlock& cb, CGMeta& meta, TCA target,
                            bool emitFarLiteral) {
  align(cb, &meta, Alignment::SmashCall, AlignContext::Live);

  vixl::MacroAssembler a { cb };

  auto const the_start = cb.frontier();
  meta.smashableLocations.insert(the_start);
  // The literal holds an address, so relocation has to adjust it.  Only the
  // inline form pools its own literal, so only it records that here.
  meta.addressImmediates.insert(the_start);

  assertx((makeTarget32(target) & 3) == 0);
  // Inline: (ADRP+)LDR + BLR.  The 32-bit target lives in the literal pool and
  // is reached either by a near LDR-literal or, when far literals are enabled
  // (e.g. before relocation), by an ADRP+LDR pair so the load can be relocated.
  // Smashing the target is always a single store to the pooled literal.
  emitPooledLiteralLoad(a, cb, meta, (uint64_t)makeTarget32(target),
                        rAsm_w, 32, true /* smashable */, emitFarLiteral);
  a.Blr(rAsm);

  cb.sync(the_start);
  return the_start;
}

// No emitFarLiteral parameter: the literal lives in the veneer, which Vgen
// emits later and which picks near vs far itself.
TCA emitSmashableCallVeneer(CodeBlock& cb, CGMeta& meta, TCA target) {
  align(cb, &meta, Alignment::SmashCall, AlignContext::Live);

  vixl::MacroAssembler a { cb };

  auto const the_start = cb.frontier();
  meta.smashableLocations.insert(the_start);

  assertx((makeTarget32(target) & 3) == 0);
  addSmashableVeneer(meta, the_start, target);
  vixl::Label veneer_addr;
  a.bind(&veneer_addr);
  a.bl(&veneer_addr);

  cb.sync(the_start);
  return the_start;
}

TCA emitSmashableCall(CodeBlock& cb, CGMeta& meta, TCA target,
                      bool emitFarLiteral) {
  return useSmashedCallInline()
    ? emitSmashableCallInline(cb, meta, target, emitFarLiteral)
    : emitSmashableCallVeneer(cb, meta, target);
}

///////////////////////////////////////////////////////////////////////////////
// emitSmashableJmp

TCA emitSmashableJmpInline(CodeBlock& cb, CGMeta& meta, TCA target,
                           bool emitFarLiteral) {
  align(cb, &meta, Alignment::SmashJmp, AlignContext::Live);

  vixl::MacroAssembler a { cb };

  auto const the_start = cb.frontier();
  meta.smashableLocations.insert(the_start);
  // See emitSmashableCallInline(): the pooled literal is an address and only
  // this marks it for relocation.
  meta.addressImmediates.insert(the_start);

  assertx((makeTarget32(target) & 3) == 0);
  // Inline: (ADRP+)LDR + BR.  See emitSmashableCallInline() for the near/far
  // literal-load rationale.
  emitPooledLiteralLoad(a, cb, meta, (uint64_t)makeTarget32(target),
                        rAsm_w, 32, true /* smashable */, emitFarLiteral);
  a.Br(rAsm);

  cb.sync(the_start);
  return the_start;
}

TCA emitSmashableJmpVeneer(CodeBlock& cb, CGMeta& meta, TCA target) {
  align(cb, &meta, Alignment::SmashJmp, AlignContext::Live);

  vixl::MacroAssembler a { cb };

  auto const the_start = cb.frontier();
  meta.smashableLocations.insert(the_start);

  assertx((makeTarget32(target) & 3) == 0);
  addSmashableVeneer(meta, the_start, target);
  vixl::Label veneer_addr;
  a.bind(&veneer_addr);
  a.b(&veneer_addr);

  cb.sync(the_start);
  return the_start;
}

TCA emitSmashableJmp(CodeBlock& cb, CGMeta& meta, TCA target,
                     bool emitFarLiteral) {
  return useSmashedJmpInline()
    ? emitSmashableJmpInline(cb, meta, target, emitFarLiteral)
    : emitSmashableJmpVeneer(cb, meta, target);
}

///////////////////////////////////////////////////////////////////////////////
// emitSmashableJcc

TCA emitSmashableJcc(CodeBlock& cb, CGMeta& meta, TCA target,
                     ConditionCode cc) {
  align(cb, &meta, Alignment::SmashJcc, AlignContext::Live);

  vixl::MacroAssembler a { cb };

  auto const the_start = cb.frontier();
  meta.smashableLocations.insert(the_start);

  assertx((makeTarget32(target) & 3) == 0);
  addSmashableVeneer(meta, the_start, target);
  vixl::Label veneer_addr;
  a.bind(&veneer_addr);
  a.b(&veneer_addr, arm::convertCC(cc));

  cb.sync(the_start);
  return the_start;
}

///////////////////////////////////////////////////////////////////////////////

namespace {
// The vasm instruction after a smashable may have had nops inserted before it.
// In that case the branch jumping over its immediate will point after the nop
// sequence rather than immediately after the smashable.  This helper is used
// to check the branch is pointing to an appropriate address.
//
// Returns true if target points to inst or a chain of Nops leading to inst.
// Otherwise it returns false.
bool targetsInst(const vixl::Instruction* target,
                 const vixl::Instruction* inst) {
  while (target != inst && inst->IsNop()) {
    inst = inst->GetNextInstruction();
  }
  return target == inst;
}

arm::LoadLiteral smashableMovqLoad(const vixl::Instruction* start) {
  auto const load =
    arm::LoadLiteral::at(const_cast<vixl::Instruction*>(start));
  if (!load || load.width() != 64) return {};
  return load;
}

/*
 * A literal load we are able to patch: parsed, and holding a 32-bit target.
 * Everything that rebinds a site writes the literal with a single aligned
 * 32-bit store, so a load of any other width is not ours to touch.
 */
bool isPatchableLiteralLoad(const arm::LoadLiteral& load) {
  return load && load.width() == 32;
}

arm::LoadLiteral smashableVeneerLoad(const vixl::Instruction* start) {
  using namespace vixl;

  auto const load =
    arm::LoadLiteral::at(const_cast<vixl::Instruction*>(start));
  if (!isPatchableLiteralLoad(load)) return {};

  auto const br = load.ldr()->GetNextInstruction();
  if (br->Mask(UnconditionalBranchToRegisterMask) != BR ||
      br->Rn() != load.destReg()) {
    return {};
  }

  return load;
}

}

bool possiblySmashableMovq(TCA inst) {
  using namespace vixl;
  auto const start = Instruction::CastConst(inst);
  return bool(smashableMovqLoad(start));
}

bool isSmashableVeneer(const vixl::Instruction* start) {
  return bool(smashableVeneerLoad(start));
}

namespace {

bool canOptimizeSmashedBranch(TCA target) {
  // Direct branches cannot be resmashed or guarded. Stubs are temporary, and
  // a smashable veneer may itself be retargeted concurrently.
  return !Cfg::Jit::ArmSmashLiteralOnly &&
         Cfg::Repo::Authoritative &&
         !svcreq::isStub(target) &&
         !isSmashableVeneer(vixl::Instruction::CastConst(target));
}

}

///////////////////////////////////////////////////////////////////////////////
// possiblySmashable* — Inline variants

bool possiblySmashableCallInline(TCA inst) {
  using namespace vixl;
  return bool(readInlineLoad(inst, UnconditionalBranchToRegisterMask, BLR));
}

bool possiblySmashableJmpInline(TCA inst) {
  using namespace vixl;
  return bool(readInlineLoad(inst, UnconditionalBranchToRegisterMask, BR));
}

///////////////////////////////////////////////////////////////////////////////
// possiblySmashable* — Veneer variants

namespace {

bool matchesBranch(const Word& branch, uint32_t op) {
  using namespace vixl;
  return op == B_cond ? branch->Mask(ConditionalBranchMask) == op
                      : branch->Mask(UnconditionalBranchMask) == op;
}

// A concurrent bind can bypass the veneer or turn a jump into a NOP.
// Decode both the opcode and displacement from the same snapshot.
TCA veneerLiteral(TCA inst, const Word& branch, uint32_t op) {
  if (!matchesBranch(branch, op)) return nullptr;
  auto const veneer =
    branch->GetImmPCOffsetTarget(vixl::Instruction::CastConst(inst));
  auto const load = smashableVeneerLoad(veneer);
  return load ? load.literalAddress(veneer) : nullptr;
}

}

bool possiblySmashableCallVeneer(TCA inst) {
  return veneerLiteral(inst, Word{inst}, vixl::BL);
}

bool possiblySmashableJmpVeneer(TCA inst) {
  return veneerLiteral(inst, Word{inst}, vixl::B);
}

bool possiblySmashableJcc(TCA inst) {
  return veneerLiteral(inst, Word{inst}, vixl::B_cond);
}

///////////////////////////////////////////////////////////////////////////////
// possiblySmashable* — Dispatchers

bool possiblySmashableCall(TCA inst) {
  return useSmashedCallInline()
    ? possiblySmashableCallInline(inst)
    : possiblySmashableCallVeneer(inst);
}

bool possiblySmashableJmp(TCA inst) {
  return useSmashedJmpInline()
    ? possiblySmashableJmpInline(inst)
    : possiblySmashableJmpVeneer(inst);
}

///////////////////////////////////////////////////////////////////////////////
// smash* — Inline variants

void smashMovq(TCA inst, uint64_t target) {
  using namespace vixl;
  assert_flog(possiblySmashableMovq(inst),
    "smashMovq: {} is not a smashable movq site\n", inst);

  auto const load = smashableMovqLoad(Instruction::Cast(inst));
  assert_flog(load, "smashMovq: no literal load at {}\n", inst);
  patchTarget64(
    reinterpret_cast<TCA>(load.literalAddress()),
    reinterpret_cast<TCA>(target)
  );
}

void smashCmpq(TCA /*inst*/, uint32_t /*target*/) {
  not_implemented();
}

///////////////////////////////////////////////////////////////////////////////
// Smash-site validation.
//
// Every smash stores into live code.  Before each one, check the destination
// is a patchable TC word and holds the instruction we parsed -- getting either
// wrong surfaces much later as an illegal instruction somewhere unrelated.

namespace {

void checkSmashDestination(TCA site, TCA addr, const char* what) {
  assert_flog(
    (reinterpret_cast<uintptr_t>(addr) & 3) == 0,
    "smash {}: destination {} is not 4-byte aligned\n", what, addr);
  // Key off the site, not the destination: unit tests smash their own buffers,
  // where a wild destination would look just like a test buffer.
  if (!tc::isValidCodeAddress(site)) return;
  assert_flog(
    tc::isValidCodeAddress(addr),
    "smash {}: site {} is TC code but destination {} is not\n",
    what, site, addr);
}

bool isDirectBranch(TCA addr) {
  using namespace vixl;
  auto const op = Word{addr}->Mask(UnconditionalBranchMask);
  return op == B || op == BL;
}

/*
 * The one legitimate reason a smash finds no live site: it was already
 * collapsed, which only happens under repo authoritative mode.  A silent
 * no-op here is indistinguishable from a successful bind.
 */

void assertCollapsed(bool collapsed, TCA inst, const char* what) {
  assert_flog(
    Cfg::Repo::Authoritative,
    "smash {}: no live site at {}, and sites are only collapsed under repo "
    "authoritative mode\n", what, inst);
  assert_flog(
    collapsed,
    "smash {}: {} is neither a live site nor an already-collapsed one\n",
    what, inst);
}

/*
 * Inline: the branch is last -- inst + 4 when the site is named by its load,
 * inst + 8 when a far site is named by its ADRP.  Retirement may NOP the
 * prefix, so only the branch tells us anything.
 */
void assertAlreadyCollapsedInline(TCA inst, const char* what) {
  using namespace vixl;
  assertCollapsed(isDirectBranch(inst + kInstructionSize) ||
                  isDirectBranch(inst + 2 * kInstructionSize),
                  inst, what);
}

void verifyLiteralWrite(TCA inst, TCA literal, TCA target,
                        const char* what) {
  DEBUG_ONLY auto const got = readTarget32(literal);
  assert_flog(
    got == makeTarget32(target),
    "smash {}: literal for site {} holds {:#x} after writing {:#x}\n",
    what, inst, got, makeTarget32(target));
}

void verifyCollapsedBranch(TCA inst, TCA branchAddr, TCA target,
                           const char* what) {
  DEBUG_ONLY auto const branch = vixl::Instruction::Cast(branchAddr);
  assert_flog(
    branch->ImmPCOffsetTarget() == vixl::Instruction::Cast(target),
    "smash {}: site {} collapsed to a branch to {}, expected {}\n",
    what, inst, reinterpret_cast<const void*>(branch->ImmPCOffsetTarget()), target);
}

// A profiling target can still be replaced, even if the caller is live
// or other functions have already been optimized. Treat unknown PGO
// targets the same way until the binder can identify the destination.
bool keepSmashable(TransKind kind) {
  return !canCollapseOnBind() ||
         (Cfg::Jit::PGO && !isLive(kind) && !isOptimized(kind));
}

// Patch the literal first for threads still using the indirect path.
// Only one binder can replace the branch we decoded, even if several
// binders resolved the same permanent target.
bool replaceBranch(TCA site, TCA addr, uint32_t expected, uint32_t replacement,
                   TCA target, const char* what) {
  checkSmashDestination(site, addr, what);
  if (!__atomic_compare_exchange_n(reinterpret_cast<uint32_t*>(addr),
                                   &expected, replacement, false,
                                   __ATOMIC_RELEASE, __ATOMIC_RELAXED)) {
    return false;
  }
  DataBlock::syncDirect(addr, addr + vixl::kInstructionSize);
  if (target) verifyCollapsedBranch(site, addr, target, what);
  return true;
}

bool patchInline(TCA inst, TCA target, uint32_t op, const char* what,
                 bool keepSmashable) {
  using namespace vixl;
  auto const load = readInlineLoad(inst, UnconditionalBranchToRegisterMask, op);
  if (!load) {
    assertAlreadyCollapsedInline(inst, what);
    return false;
  }
  assertInlineLiteralOutsideSite(load, what);
  // A jump into the middle of its own sequence means fallthrough.
  auto const end = load.branch + kInstructionSize;
  if (op == BR && target > load.start && target < end) target = end;

  checkSmashDestination(load.start, load.literal, "inline literal");
  patchTarget32(load.literal, target);
  verifyLiteralWrite(load.start, load.literal, target, what);

  auto const offset = target - load.branch;
  if (keepSmashable || !is_int28(offset) || !canOptimizeSmashedBranch(target)) {
    return false;
  }

  // As with the original inline encoding, live BR/BLR replacement relies
  // on behavior beyond Arm's concurrent instruction modification guarantee.
  // Leave the (ADRP+)LDR intact for cores that still execute the old branch.
  CodeBlock cb;
  uint32_t replacement;
  cb.init(reinterpret_cast<TCA>(&replacement), kInstructionSize, what);
  MacroAssembler a{cb};
  if (op == BLR) {
    a.bl(offset >> kInstructionSizeLog2);
  } else {
    a.b(offset >> kInstructionSizeLog2);
  }
  return replaceBranch(load.start, load.branch, load.branchWord, replacement,
                       target, what);
}

// Only the branch word can change on a live path. Rewriting the veneer for
// an out-of-range B.cond is reserved for pre-publication optimization.
bool optimizeVeneerBranch(TCA inst, TCA target, Word branch) {
  using namespace vixl;
  if (!target) return false;
  auto const offset = target - inst;
  if (branch->IsCondBranchImm() ? !is_int21(offset) : !is_int28(offset)) {
    return false;
  }
  if (!canOptimizeSmashedBranch(target)) return false;

  auto const fallthrough =
    offset == kInstructionSize && matchesBranch(branch, B);
  auto replacement = branch.raw;
  if (fallthrough) {
    CodeBlock cb;
    cb.init(reinterpret_cast<TCA>(&replacement), kInstructionSize,
            "optimizeSmashedJmp");
    MacroAssembler a{cb};
    a.nop();
  } else {
    // Retain the opcode, link bit and condition.
    auto const patch = Instruction::Cast(reinterpret_cast<TCA>(&replacement));
    patch->SetImmPCOffsetTarget(Instruction::Cast(target),
                                Instruction::Cast(inst));
  }

  return replaceBranch(inst, inst, branch.raw, replacement,
                       fallthrough ? nullptr : target, "optimize veneer branch");
}

bool patchVeneer(TCA inst, TCA target, uint32_t op, const char* what,
                 bool keepSmashable) {
  auto const branch = Word{inst};
  auto const literal = veneerLiteral(inst, branch, op);
  if (!literal) {
    assertCollapsed(matchesBranch(branch, op) ||
                    (op == vixl::B && isNopWord(branch)), inst, what);
    return false;
  }

  // Threads may still take the old branch after we redirect it.
  checkSmashDestination(inst, literal, what);
  patchTarget32(literal, target);
  verifyLiteralWrite(inst, literal, target, what);

  return !keepSmashable && optimizeVeneerBranch(inst, target, branch);
}

}

bool smashCallInline(TCA inst, TCA target, TransKind kind) {
  return patchInline(inst, target, vixl::BLR, "call inline", keepSmashable(kind));
}

bool smashJmpInline(TCA inst, TCA target, TransKind kind) {
  return patchInline(inst, target, vixl::BR, "jmp inline", keepSmashable(kind));
}

bool smashCallVeneer(TCA inst, TCA target, TransKind kind) {
  return patchVeneer(inst, target, vixl::BL, "call veneer", keepSmashable(kind));
}

bool smashJmpVeneer(TCA inst, TCA target, TransKind kind) {
  // Redirect a jump into the middle of the site to its end.
  if (target > inst && target - inst < smashableJmpLenVeneer()) {
    target = inst + smashableJmpLenVeneer();
  }
  return patchVeneer(inst, target, vixl::B, "jmp veneer", keepSmashable(kind));
}

bool smashJcc(TCA inst, TCA target, TransKind kind) {
  return patchVeneer(inst, target, vixl::B_cond, "jcc", keepSmashable(kind));
}

///////////////////////////////////////////////////////////////////////////////
// smash* — Dispatchers

bool smashCall(TCA inst, TCA target, TransKind kind) {
  return useSmashedCallInline()
    ? smashCallInline(inst, target, kind)
    : smashCallVeneer(inst, target, kind);
}

bool smashJmp(TCA inst, TCA target, TransKind kind) {
  return useSmashedJmpInline()
    ? smashJmpInline(inst, target, kind)
    : smashJmpVeneer(inst, target, kind);
}

void smashInterceptJcc(TCA /*inst*/) {
  not_implemented();
}

void smashInterceptJmp(TCA /*inst*/) {
  not_implemented();
}

///////////////////////////////////////////////////////////////////////////////

uint64_t smashableMovqImm(TCA inst) {
  using namespace vixl;

  assertx(possiblySmashableMovq(inst));
  auto const load = smashableMovqLoad(Instruction::Cast(inst));
  assertx(load);
  return *reinterpret_cast<uint64_t*>(load.literalAddress());
}

uint32_t smashableCmpqImm(TCA /*inst*/) {
  not_implemented();
}

///////////////////////////////////////////////////////////////////////////////
// smashable*Target — Inline variants

TCA smashableCallTargetInline(TCA inst) {
  using namespace vixl;
  auto const load =
    readInlineLoad(inst, UnconditionalBranchToRegisterMask, BLR);
  if (!load) return nullptr;
  auto const target32 = readTarget32(load.literal);
  assertx((target32 & 3) == 0);
  return reinterpret_cast<TCA>(target32);
}

TCA smashableJmpTargetInline(TCA inst) {
  using namespace vixl;
  auto const load =
    readInlineLoad(inst, UnconditionalBranchToRegisterMask, BR);
  if (!load) return nullptr;
  auto const target32 = readTarget32(load.literal);
  assertx((target32 & 3) == 0);
  return reinterpret_cast<TCA>(target32);
}

///////////////////////////////////////////////////////////////////////////////
// smashable*Target — Veneer variants

namespace {

TCA veneerTarget(TCA inst, uint32_t op) {
  auto const literal = veneerLiteral(inst, Word{inst}, op);
  if (!literal) return nullptr;
  auto const target32 = readTarget32(literal);
  assertx((target32 & 3) == 0);
  return reinterpret_cast<TCA>(target32);
}

}

TCA smashableCallTargetVeneer(TCA inst) {
  return veneerTarget(inst, vixl::BL);
}

TCA smashableJmpTargetVeneer(TCA inst) {
  return veneerTarget(inst, vixl::B);
}

TCA smashableJccTarget(TCA inst) {
  return veneerTarget(inst, vixl::B_cond);
}

///////////////////////////////////////////////////////////////////////////////
// smashable*Target — Dispatchers

TCA smashableCallTarget(TCA inst) {
  return useSmashedCallInline()
    ? smashableCallTargetInline(inst)
    : smashableCallTargetVeneer(inst);
}

TCA smashableCallLiteral(TCA inst) {
  using namespace vixl;
  if (useSmashedCallInline()) {
    auto const load =
      readInlineLoad(inst, UnconditionalBranchToRegisterMask, BLR);
    return load ? load.literal : nullptr;
  }
  return veneerLiteral(inst, Word{inst}, BL);
}

TCA smashableJmpTarget(TCA inst) {
  return useSmashedJmpInline()
    ? smashableJmpTargetInline(inst)
    : smashableJmpTargetVeneer(inst);
}

///////////////////////////////////////////////////////////////////////////////
// smashableJccCond

ConditionCode smashableJccCond(TCA inst) {
  using namespace vixl;
  Instruction* b = Instruction::Cast(inst);
  assertx(possiblySmashableJcc(inst));
  return arm::convertCC(static_cast<Condition>(b->Bits(3, 0)));
}

///////////////////////////////////////////////////////////////////////////////
// optimizeSmashed* — Inline variants

bool optimizeSmashedCallInline(TCA inst) {
  using namespace vixl;
  auto const load =
    readInlineLoad(inst, UnconditionalBranchToRegisterMask, BLR);
  if (!load) return false;
  assertInlineLiteralOutsideSite(load, "optimize call inline");
  auto const target32 = readTarget32(load.literal);
  if (!target32) return false;
  assertx((target32 & 3) == 0);
  auto const target = reinterpret_cast<TCA>(target32);
  if (!canOptimizeSmashedBranch(target)) return false;
  auto const start = load.start;
  // NOP(s) + BL, with the BL in the slot the BLR occupied. The branch
  // has to stay last: fixups,
  // catch traces and FuncOrder are keyed on the return address.  Range-check
  // the displacement actually encoded, which is measured from that slot and
  // not from the site start.
  auto const total = load.far ? size_t{3} : size_t{2};
  auto const branchAddr = load.branch;
  int64_t const offset = target - branchAddr;
  if (is_int28(offset)) {
    CodeBlock cb;
    uint32_t insts[3];
    cb.init((TCA)insts, total * kInstructionSize, "optimizeSmashedCall");
    MacroAssembler a{cb};
    for (auto i = size_t{1}; i < total; ++i) a.nop();
    a.bl(offset >> kInstructionSizeLog2);
    for (auto i = size_t{0}; i < total; ++i) {
      // A multi-instruction rewrite, before publish and without core
      // serialization: a wrong address corrupts the whole sequence, so
      // validate every slot.
      checkSmashDestination(start, start + i * kInstructionSize,
                            "optimize call inline");
      smashInst(start + i * kInstructionSize, insts[i]);
    }
    verifyCollapsedBranch(start, branchAddr, target, "optimize call inline");
    return true;
  }
  return false;
}

bool optimizeSmashedJmpInline(TCA inst) {
  using namespace vixl;
  auto const load =
    readInlineLoad(inst, UnconditionalBranchToRegisterMask, BR);
  if (!load) return false;
  assertInlineLiteralOutsideSite(load, "optimize jmp inline");
  auto const target32 = readTarget32(load.literal);
  if (!target32) return false;
  assertx((target32 & 3) == 0);
  auto const target = reinterpret_cast<TCA>(target32);
  if (!canOptimizeSmashedBranch(target)) return false;
  auto const start = load.start;
  // Replace the whole sequence ((ADRP+)LDR + BR) with NOP(s) + B, keeping the
  // branch in the slot the B{L}R occupied -- see optimizeSmashedCallInline()
  // for why the branch stays last and why the range check uses the branch's
  // own displacement.
  auto const total = load.far ? size_t{3} : size_t{2};
  auto const branchAddr = load.branch;
  int64_t const offset = target - branchAddr;
  if (is_int28(offset)) {
    CodeBlock cb;
    uint32_t insts[3];
    cb.init((TCA)insts, total * kInstructionSize, "optimizeSmashedJmp");
    MacroAssembler a{cb};
    for (auto i = size_t{1}; i < total; ++i) a.nop();
    a.b(offset >> kInstructionSizeLog2);
    for (auto i = size_t{0}; i < total; ++i) {
      // See optimizeSmashedCallInline(): a multi-instruction rewrite.
      checkSmashDestination(start, start + i * kInstructionSize,
                            "optimize jmp inline");
      smashInst(start + i * kInstructionSize, insts[i]);
    }
    verifyCollapsedBranch(start, branchAddr, target, "optimize jmp inline");
    return true;
  }
  return false;
}

///////////////////////////////////////////////////////////////////////////////
// optimizeSmashed* — Veneer variants

bool optimizeSmashedJcc(TCA inst) {
  using namespace vixl;

  auto const target = smashableJccTarget(inst);
  if (!target) return false;
  if (is_int21(target - inst)) {
    return optimizeVeneerBranch(inst, target, Word{inst});
  }
  if (!canOptimizeSmashedBranch(target)) return false;

  // Out of conditional-branch range. The veneer can still use a direct B.
  auto const b = Instruction::Cast(inst);
  auto const veneer = b->ImmPCOffsetTarget();
  auto const load = smashableVeneerLoad(veneer);
  assertx(load);

  auto const offset = (intptr_t)target - (intptr_t)veneer;

  if (is_int28(offset)) {
    auto const veneerInstrs = load.instrCount() + 1; // load + BR
    CodeBlock tmpBlock;
    tmpBlock.init(
      (TCA)veneer,
      veneerInstrs * kInstructionSize,
      "optimizeSmashedJcc"
    );
    MacroAssembler a{tmpBlock};
    a.b(offset >> kInstructionSizeLog2);
    for (auto i = size_t{1}; i < veneerInstrs; ++i) {
      a.nop();
    }
    tmpBlock.sync();
    return true;
  }

  return false;
}

///////////////////////////////////////////////////////////////////////////////
// optimizeSmashed* — Dispatchers

bool optimizeSmashedCall(TCA inst) {
  if (useSmashedCallInline()) return optimizeSmashedCallInline(inst);
  auto const target = smashableCallTargetVeneer(inst);
  return optimizeVeneerBranch(inst, target, Word{inst});
}

bool optimizeSmashedJmp(TCA inst) {
  if (useSmashedJmpInline()) return optimizeSmashedJmpInline(inst);
  auto const target = smashableJmpTargetVeneer(inst);
  return optimizeVeneerBranch(inst, target, Word{inst});
}

///////////////////////////////////////////////////////////////////////////////

}
