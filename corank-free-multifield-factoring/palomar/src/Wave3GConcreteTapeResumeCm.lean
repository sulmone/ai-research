/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GStage4MixedResumeBridgeCm
public import Wave3GStage5FibreBridgeCm
public import Wave3GEndToEndTraceCm
public import CofinalNativeMixedReachedCm
public import Batteries.Tactic.OpenPrivate
public import CofinalWinningMixedDriverCm

@[expose] public section

/-! Concrete tape-resume glue: build a `MemberWitness` from a candidate run
and expose `resume_compact` as an existential over the paid work. -/

noncomputable section
namespace Wave3GConcreteTapeResumeCm

open BitTape BitXCode BitYBackend KalaiCompositeHalving
open CofinalWinningMixedDriverCm (resume)
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalPrivateHistoryPlanCm (empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalOversampledWideFirstCoreCm (candidate)
open CofinalOversampleProductionObservedCm (checked source privateOut)
open KalaiCompositeRow (Classes classEquiv canonical)
open ReachedCRTAdaptiveReblockCm (Draws)
open ReachedNarrowCRTFibreCm (wins)
open ReachedNarrowCRTSelectionCm (Aligned)
open ReachedNarrowCRTPublicCm (Common publicResult)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GCRTEndpointCertificate (Fibre)
open PrivateChronological (canonPair)
open RamifiedTranslation
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 180000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]

/-- Assemble a `MemberWitness` directly from the candidate run, the guard
bill bound, and the shared CRT certificate data. -/
def memberWitness_of_candidate
    {column privateRates : Parameters} {margin : ℚ} {k kFam : ℕ} {pos : 0 < u * v}
    {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {start : Classes u v}
    {ends : Draws u v (raw (u * v) (B privateRates) (ζ privateRates))}
    {a : List Bool} {t : Fibre start ends}
    {address : ℕ → ℕ}
    {reference : PrivateMixedDriverTailCm.Ledger (u * v)}
    {F : NativeMixedLedger.Family (u * v) kFam}
    {body : T} {caps : PrivateMixedRationalTailCm.Caps}
    {budget q : ℕ} {positive : 0 < q}
    {slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F body)}
    {commonFair : Stream} {commonCursor : ℕ}
    {h : CofinalPrivateHistoryPlanCm.History}
    {after privateCoins suffixBits tail : List Bool}
    {privateWork candidateWork : ℕ}
    {ledger : PrivateMixedDriverTailCm.Ledger (u * v)}
    {fair : Stream} {cursor : ℕ} {answer : Option ℕ}
    (hcomp : (screens rh grh (classEquiv.symm start)
      (fun i => classEquiv.symm (t i).val) empty).read a = some (.complete h, after))
    (hcut : after = suffixBits ++ tail)
    (hsrc_x : (source privateRates k pos) .x = Compact.bin (u * v))
    (privateRun : ScheduledPrivateOversampleEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank (source privateRates k pos))
      (privateOut column privateRates margin k pos (classEquiv.symm start) h)
      privateCoins privateWork)
    (candRun : (candidate CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block).Exec
      (source privateRates k pos) (Compact.output (u * v) answer)
      (privateCoins ++ suffixBits) candidateWork)
    (safe : ∀ d, answer = some d → BitXHeap.Safe (u * v) d)
    (fits : CompactCandidateGuardBillCm.bill (u * v) (Compact.output (u * v) answer) candidateWork ≤
      publicBudget k (u * v))
    (original : Aligned start t address ledger)
    (common : Common reference ledger)
    (publicCoins : Draw.Covers fair cursor
      (DescendantExpandedSparseCm.sparseCoins reference.records reference.count commonFair commonCursor))
    (answerEq : answer =
      (PrivateMixedDriverTailCm.chosen ledger caps budget q positive
        ((canonPair start).a : A u v) slots fair cursor).answer) :
    Wave3GStage5FibreBridgeCm.MemberWitness column privateRates margin k kFam pos rh grh
      start ends a t address reference F body caps budget q positive slots commonFair commonCursor :=
  { h := h
    after := after
    privateCoins := privateCoins
    suffixBits := suffixBits
    tail := tail
    privateWork := privateWork
    candidateWork := candidateWork
    ledger := ledger
    fair := fair
    cursor := cursor
    answer := answer
    hcomp := hcomp
    hcut := hcut
    hsrc_x := hsrc_x
    privateRun := privateRun
    candRun := candRun
    safe := safe
    fits := fits
    original := original
    common := common
    publicCoins := publicCoins
    answerEq := answerEq }

/-- Wrapper around `resume_compact` exposing the paid work existentially. -/
theorem resume_compact_output {N : ℕ} {m : Store CofinalWinningDriverCm.Tape Cell}
    {answer : Option ℕ}
    {b : Store NarrowWideFactorMountCm.Base Cell} {scratch : Store _ Cell}
    {out : Store ReachedBandPrivateDriverCm.Tape Cell} {used : List Bool} {work : ℕ}
    (before : CofinalNativeResumeCm.view m = NarrowWideFactorMountCm.bank b scratch)
    (firstLog : b NarrowErasureInputsCm.firstLog = [])
    (laterLog : b NarrowErasureInputsCm.laterLog = [])
    (firstMiss : b NarrowErasureInputsCm.firstLatch = [])
    (laterMiss : b NarrowErasureInputsCm.laterLatch = [])
    (wideLog : b NarrowErasureInputsCm.wideLog = [])
    (ran : ReachedNarrowDriverCm.fixedBlock.Exec
      (CofinalNativeResumeCm.tailView
        (NarrowErasureInputsCm.installed b WideReachedMainErasureCm.certPort))
      out used work)
    (compact : ∀ p, out (ReachedBandPrivateDriverCm.compactAt p) = Compact.output N answer p) :
    ∃ mEnd wRes, resume.Exec m mEnd used wRes ∧
      ∀ p, mEnd (.inl p) = Compact.output N answer p := by
  obtain ⟨paid, hpaid, hout⟩ :=
    Wave3GStage4MixedResumeBridgeCm.resume_compact before firstLog laterLog firstMiss
      laterMiss wideLog ran compact
  exact ⟨_, paid, hpaid, hout⟩

end Wave3GConcreteTapeResumeCm

#print axioms Wave3GConcreteTapeResumeCm.memberWitness_of_candidate
#print axioms Wave3GConcreteTapeResumeCm.resume_compact_output
