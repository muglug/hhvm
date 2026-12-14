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

#pragma once

#include "hphp/runtime/vm/jit/align-arm.h"
#include "hphp/runtime/vm/jit/types.h"
#include "hphp/runtime/vm/jit/phys-reg.h"

#include "hphp/util/asm-x64.h"
#include "hphp/util/data-block.h"

#include "hphp/vixl/hphp-compat.h"

namespace HPHP::jit {

struct CGMeta;

namespace arm {

///////////////////////////////////////////////////////////////////////////////

/*
 * Mirrors the API of smashable-instr.h.
 */

/*
 * Maximum number of bytes in the instruction sequence. Smashable movq emits a
 * direct LDR normally and ADRP+LDR when far literals are enabled.
 */
constexpr size_t smashableMovqLen() { return 8; } // ADRP + LDR for far literals
constexpr size_t smashableCmpqLen() { return 0; }
constexpr size_t smashableCallLen() { return 4; } // not including veneer
constexpr size_t smashableJmpLen()  { return 4; } // not including veneer
constexpr size_t smashableJccLen()  { return 4; } // not including veneer
constexpr size_t smashableInterceptLen() { return 4; } // not including veneer

void emitPooledLiteralLoad(vixl::MacroAssembler& a,
                           CodeBlock& cb,
                           CGMeta& meta,
                           uint64_t val,
                           vixl::Register dst,
                           uint8_t width,
                           bool smashable,
                           bool emitFarLiteral);

/*
 * Inline lengths exclude the optional ADRP prefix: the LDR + BLR/BR pair is
 * always 8 bytes, while the full sequence with a far literal is 12 bytes.
 * This lets smashableCallFromRet() subtract a fixed length and recover the
 * LDR slot in either form. Literal decoding finds the preceding ADRP when
 * needed.
 */
constexpr size_t smashableCallLenInline() { return 8; }
constexpr size_t smashableCallLenVeneer() { return 4; }
size_t smashableCallLenActual(); // runtime-dispatched

constexpr size_t smashableJmpLenInline() { return 8; }
constexpr size_t smashableJmpLenVeneer() { return 4; }
size_t smashableJmpLenActual();

TCA emitSmashableMovq(CodeBlock& cb, CGMeta& meta, uint64_t imm,
                      PhysReg d, bool emitFarLiteral = false);
TCA emitSmashableCall(CodeBlock& cb, CGMeta& meta, TCA target,
                      bool emitFarLiteral);
TCA emitSmashableCallInline(CodeBlock& cb, CGMeta& meta, TCA target,
                            bool emitFarLiteral);
TCA emitSmashableCallVeneer(CodeBlock& cb, CGMeta& meta, TCA target);
TCA emitSmashableJmp(CodeBlock& cb, CGMeta& meta, TCA target,
                     bool emitFarLiteral);
TCA emitSmashableJmpInline(CodeBlock& cb, CGMeta& meta, TCA target,
                           bool emitFarLiteral);
TCA emitSmashableJmpVeneer(CodeBlock& cb, CGMeta& meta, TCA target);
TCA emitSmashableJcc(CodeBlock& cb, CGMeta& meta, TCA target,
                     ConditionCode cc);
void smashMovq(TCA inst, uint64_t imm);
void smashCmpq(TCA inst, uint32_t imm);
bool smashCall(TCA inst, TCA target,
               TransKind targetKind = TransKind::Invalid);
bool smashCallInline(TCA inst, TCA target,
                     TransKind targetKind = TransKind::Invalid);
bool smashCallVeneer(TCA inst, TCA target,
                     TransKind targetKind = TransKind::Invalid);
bool smashJmp(TCA inst, TCA target,
              TransKind targetKind = TransKind::Invalid);
bool smashJmpInline(TCA inst, TCA target,
                    TransKind targetKind = TransKind::Invalid);
bool smashJmpVeneer(TCA inst, TCA target,
                    TransKind targetKind = TransKind::Invalid);
bool smashJcc(TCA inst, TCA target,
              TransKind targetKind = TransKind::Invalid);
void smashInterceptJcc(TCA inst);
void smashInterceptJmp(TCA inst);

bool possiblySmashableMovq(TCA inst);
bool possiblySmashableCall(TCA inst);
bool possiblySmashableCallInline(TCA inst);
bool possiblySmashableCallVeneer(TCA inst);
bool possiblySmashableJmp(TCA inst);
bool possiblySmashableJmpInline(TCA inst);
bool possiblySmashableJmpVeneer(TCA inst);
bool possiblySmashableJcc(TCA inst);

uint64_t smashableMovqImm(TCA inst);
uint32_t smashableCmpqImm(TCA inst);
TCA smashableCallTarget(TCA inst);
TCA smashableCallTargetInline(TCA inst);
TCA smashableCallTargetVeneer(TCA inst);
TCA smashableCallLiteral(TCA inst);
TCA smashableCallStart(TCA inst);
TCA smashableJmpTarget(TCA inst);
TCA smashableJmpTargetInline(TCA inst);
TCA smashableJmpTargetVeneer(TCA inst);
TCA smashableJccTarget(TCA inst);
ConditionCode smashableJccCond(TCA inst);

bool optimizeSmashedCall(TCA inst);
bool optimizeSmashedCallInline(TCA inst);
bool optimizeSmashedJmp(TCA inst);
bool optimizeSmashedJmpInline(TCA inst);
bool optimizeSmashedJcc(TCA inst);

constexpr size_t kSmashMovqImmOff = 0;
constexpr size_t kSmashCmpqImmOff = 0;
constexpr size_t kSmashCallTargetOff = 0;
constexpr size_t kSmashJmpTargetOff = 0;
constexpr size_t kSmashJccTargetOff = 0;

///////////////////////////////////////////////////////////////////////////////

template <class T>
inline uint32_t makeTarget32(T target) {
  assertx(!(reinterpret_cast<intptr_t>(target) >> 32));
  return static_cast<uint32_t>(reinterpret_cast<intptr_t>(target));
}

inline void patchTarget32(TCA inst, TCA target) {
  assertx((reinterpret_cast<uintptr_t>(inst) & 3) == 0);
  __atomic_store_n(reinterpret_cast<uint32_t*>(inst), makeTarget32(target),
                   __ATOMIC_RELAXED);
  auto const begin = inst;
  auto const end = begin + 4;
  DataBlock::syncDirect(begin, end);
}

inline void patchTarget64(TCA inst, TCA target) {
  assertx(is_aligned(inst - kSmashMovqImmOff, Alignment::SmashMovq));
  *reinterpret_cast<uint64_t*>(inst) = reinterpret_cast<uint64_t>(target);
  auto const begin = inst;
  auto const end = begin + 8;
  DataBlock::syncDirect(begin, end);
}

inline uint32_t readTarget32(TCA inst) {
  assertx((reinterpret_cast<uintptr_t>(inst) & 3) == 0);
  return __atomic_load_n(reinterpret_cast<uint32_t*>(inst), __ATOMIC_RELAXED);
}

inline void smashInst(TCA addr, uint32_t newInst) {
  assertx(((uint64_t)addr & 3) == 0);
  *reinterpret_cast<uint32_t*>(addr) = newInst;
  auto const begin = addr;
  auto const end = begin + 4;
  DataBlock::syncDirect(begin, end);
}

}}
