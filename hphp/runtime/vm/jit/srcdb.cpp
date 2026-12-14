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

#include <fmt/format.h>

#include "hphp/runtime/vm/jit/srcdb.h"

#include "hphp/runtime/vm/func-cleanup.h"
#include "hphp/runtime/vm/jit/smashable-instr.h"
#include "hphp/runtime/vm/jit/tc.h"

#include "hphp/util/configs/jit.h"
#include "hphp/util/trace.h"

#include <cstdint>
#include <string>

namespace HPHP { namespace jit {

TRACE_SET_MOD(trans)

bool IncomingBranch::patch(TCA dest, TransKind targetKind) {
  switch (type()) {
    case Tag::CALL:
      return smashCall(toSmash(), dest, targetKind);

    case Tag::JMP:
      return smashJmp(toSmash(), dest, targetKind);

    case Tag::JCC:
      return smashJcc(toSmash(), dest, targetKind);

    case Tag::ADDR: {
      // Note that this effectively ignores a
      TCA* addr = reinterpret_cast<TCA*>(toSmash());
      assert_address_is_atomically_accessible(addr);
      *addr = dest;
      break;
    }
    case Tag::LDADDR: {
      smashMovq(toSmash(), (uint64_t)dest);
      break;
    }
  }
  return false;
}

bool IncomingBranch::optimize() {
  switch (type()) {
    case Tag::CALL: return optimizeSmashedCall(toSmash());
    case Tag::JMP: return optimizeSmashedJmp(toSmash());
    case Tag::JCC: return optimizeSmashedJcc(toSmash());
    case Tag::ADDR: return false;
    case Tag::LDADDR: return false;
  }
  always_assert(false);
}

TCA IncomingBranch::target() const {
  switch (type()) {
    case Tag::CALL:
      return smashableCallTarget(toSmash());

    case Tag::JMP:
      return smashableJmpTarget(toSmash());

    case Tag::JCC:
      return smashableJccTarget(toSmash());

    case Tag::ADDR:
      return *reinterpret_cast<TCA*>(toSmash());

    case Tag::LDADDR:
      return reinterpret_cast<TCA>(smashableMovqImm(toSmash()));
  }
  always_assert(false);
}

std::string IncomingBranch::show() const {
  auto const typeStr = [&] {
    switch (type()) {
      case Tag::CALL: return "call";
      case Tag::JMP: return "jmp";
      case Tag::JCC: return "jcc";
      case Tag::ADDR: return "addr";
      case Tag::LDADDR: return "ldaddr";
    }
    always_assert(false);
  }();
  return fmt::format("{}@{}", typeStr, fmt::ptr(toSmash()));
}

TCA TransLoc::entry() const {
  if (m_mainLen)        return mainStart();
  if (coldCodeSize())   return coldCodeStart();
  if (frozenCodeSize()) return frozenCodeStart();
  always_assert(false);
}

TcaRange TransLoc::entryRange() const {
  if (auto const size = m_mainLen)        return {mainStart(), size};
  if (auto const size = coldCodeSize())   return {coldCodeStart(), size};
  if (auto const size = frozenCodeSize()) return {frozenCodeStart(), size};
  always_assert(false);
}

TCA TransLoc::mainStart()   const { return tc::offsetToAddr(m_mainOff); }
TCA TransLoc::coldStart()   const { return tc::offsetToAddr(m_coldOff); }
TCA TransLoc::frozenStart() const { return tc::offsetToAddr(m_frozenOff); }

void TransLoc::setMainStart(TCA newStart) {
  assertx(tc::isValidCodeAddress(newStart));
  m_mainOff = tc::addrToOffset(newStart);
}

void TransLoc::setColdStart(TCA newStart) {
  assertx(tc::isValidCodeAddress(newStart));
  m_coldOff = tc::addrToOffset(newStart);
}

void TransLoc::setFrozenStart(TCA newStart) {
  assertx(tc::isValidCodeAddress(newStart));
  m_frozenOff = tc::addrToOffset(newStart);
}

void SrcRec::chainFrom(IncomingBranch br, TCA stub) {
  assertx(br.type() == IncomingBranch::Tag::ADDR ||
          tc::isValidCodeAddress(br.toSmash()));
  TCA destAddr = getTopTranslation() ? getTopTranslation() : stub;
  assertx(destAddr);
  if (br.patch(destAddr, m_topKind)) return;
  m_incomingBranches.push_back(br);
  TRACE(1, "SrcRec(%p)::chainFrom %p -> %p (type %d); %zd incoming branches\n",
        this,
        br.toSmash(), destAddr, static_cast<int>(br.type()),
        m_incomingBranches.size());

  if (Cfg::Eval::EnableReusableTC) {
    tc::recordJump(br.toSmash(), this);
  }
}

void SrcRec::newTranslation(TransLoc loc, TransKind kind,
                            GrowableVector<IncomingBranch>& tailBranches) {
  auto srLock = writelock();
  // When translation punts due to hitting limit, will generate one
  // more translation that will call the interpreter.
  assertx(m_translations.size() <=
          std::max(Cfg::Jit::MaxProfileTranslations,
                   Cfg::Jit::MaxTranslations));

  // Direct branches bypass invalidation. A permanent chain must never
  // lead into profiling code, whose counters can be freed after RTA.
  // Optimized and live translations can share a chain, and either kind
  // of chain can end in an interpreter fallback.
  assert_flog(
    !canCollapseOnBind() || !getTopTranslation() || kind == TransKind::Interp ||
    isProfiling(m_topKind) == isProfiling(kind),
    "Cannot append {} to a chain headed by {}", show(kind), show(m_topKind)
  );

  TRACE(1, "SrcRec(%p)::newTranslation @%p, ", this, loc.entry());

  m_translations.push_back(loc);
  if (!m_topTranslation.get()) {
    m_topKind = kind;
    m_topTranslation = loc.entry();
    patchIncomingBranches(loc.entry(), kind);
  }

  /*
   * Link all the jumps from the current tail translation to this new
   * guy.
   *
   * It's (mostly) ok if someone is running in this code while we do
   * this: we hold the write lease, they'll instead jump to the anchor
   * and do handleRetranslate() and failing to get the write lease they'll
   * interp.  FIXME: Unfortunately, right now, in an unlikely race
   * another thread could create another translation with the same
   * type specialization that we just created in this case.  (If we
   * happen to release the write lease after they jump but before they
   * get into handleRetranslate(), they'll acquire it and generate a
   * translation possibly for this same situation.)
   */
  for (auto& br : m_tailFallbackJumps) {
    br.patch(loc.entry(), kind);
  }

  // This is the new tail translation, so store the fallback jump list
  // in case we translate this again.
  m_tailFallbackJumps.swap(tailBranches);
}

/*
 * Smash the fallbacks to a particular stub (not a translation). Used
 * to smash all of the fallback jumps to interpHelperNoTranslateFromTC
 * when we stop translating.
 */
void SrcRec::smashFallbacksToStub(TCA stub) {
  assertx(stub);
  auto srLock = writelock();
  TRACE(1, "SrcRec(%p)::smashFallbacksToStub @%p, ", this, stub);
  for (auto& br : m_tailFallbackJumps) br.patch(stub);
  m_tailFallbackJumps.clear();
}

void SrcRec::patchIncomingBranches(TCA newStart, TransKind kind) {
  TRACE(1, "%zd incoming branches to rechain\n", m_incomingBranches.size());

  auto const end = std::remove_if(
    m_incomingBranches.begin(), m_incomingBranches.end(),
    [&] (IncomingBranch br) { return br.patch(newStart, kind); }
  );
  m_incomingBranches.setEnd(end);
}

void SrcRec::removeIncomingBranch(TCA toSmash) {
  auto srLock = writelock();

  auto end = std::remove_if(
    m_incomingBranches.begin(),
    m_incomingBranches.end(),
    [toSmash] (const IncomingBranch& ib) { return ib.toSmash() == toSmash; }
  );
  assertx(end != m_incomingBranches.end());
  m_incomingBranches.setEnd(end);
}

void SrcRec::removeIncomingBranchesInRange(TCA start, TCA frontier) {
  auto srLock = writelock();

  auto end = std::remove_if(
    m_incomingBranches.begin(),
    m_incomingBranches.end(),
    [&] (const IncomingBranch& ib) {
      auto addr = ib.toSmash();
      return start <= addr && addr < frontier;
    }
  );

  m_incomingBranches.setEnd(end);
}

void SrcRec::finalizeIncomingBranches(TCA entry,
                                      const jit::fast_set<TCA>& sites) {
  tc::assertOwnsCodeLock();
  tc::assertOwnsMetadataLock();
  assertx(Cfg::Repo::Authoritative && !Cfg::Eval::EnableReusableTC);
  auto srLock = writelock();
  // An existing chain keeps its current head when newTranslation appends
  // another translation. Only an empty chain will start at entry.
  if (getTopTranslation()) return;

  // Invalidation may have pointed these sites back at a translation stub.
  // Compact once per destination, keeping every site we couldn't optimize
  // on the list for normal publication and any subsequent patches.
  auto const end = std::remove_if(
    m_incomingBranches.begin(), m_incomingBranches.end(),
    [&] (IncomingBranch br) {
      if (!sites.contains(br.toSmash())) return false;
      br.patch(entry);
      return br.optimize();
    }
  );
  m_incomingBranches.setEnd(end);
}

void SrcRec::replaceOldTranslations(TCA transStub) {
  auto srLock = writelock();

  // A live or optimized head may already have callers that were removed
  // from m_incomingBranches. Repeated invalidation of an empty chain is OK.
  assert_flog(
    !canCollapseOnBind() || (!isLive(m_topKind) && !isOptimized(m_topKind)),
    "Cannot invalidate a permanent {} entry", show(m_topKind)
  );

  // Everyone needs to give up on old translations; send them to the provided
  // translate stub.
  auto translations = std::move(m_translations);
  m_tailFallbackJumps.clear();
  m_topTranslation = nullptr;
  m_topKind = TransKind::Invalid;
  assertx(!Cfg::Repo::Authoritative || Cfg::Jit::PGO);
  patchIncomingBranches(transStub, TransKind::Anchor);

  // Now that we've smashed all the IBs for these translations they should be
  // unreachable-- to prevent a race we treadmill here and then reclaim their
  // associated TC space
  if (Cfg::Eval::EnableReusableTC) {
    tc::reclaimTranslations(std::move(translations));
    return;
  }

  translations.clear();
}

SrcRec* SrcDB::insert(SrcKey sk) {
  FuncCleanup::addSrcDBKey(sk);
  auto const srcRec = new SrcRec();
  DEBUG_ONLY auto prev = m_map.insertOrUpdate(sk.toAtomicInt(), srcRec);
  assertx(prev == nullptr); // We should not have called this in case it already existed
  return srcRec;
}

} } // HPHP::jit
