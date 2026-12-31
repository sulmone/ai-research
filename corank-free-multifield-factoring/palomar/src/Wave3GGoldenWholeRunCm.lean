/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactCandidateGuardBillCm
public import Wave3GOpeningExecCm
public import Wave3GActualStoreCm
public import Batteries.Tactic.OpenPrivate
import all CompactCandidateGuardCm
import all CofinalOversampleMainTrimCm
import all CofinalMainSuccessTallyCm
import all CofinalPrepareReceiptsCm
import all CofinalWideFirstMainFactorMountCm
import all CofinalWinningMixedCm
import all CofinalOddNarrowRunCm
import all CompactCandidateBitsCm
import all CompactFactorReturnCm
import all CompactFinalCheckCm
import all CompactCheckedEpilogueCm
import all CofinalPostNarrowMultiRulesCm
import all CofinalClockedGuardCm

@[expose] public section

/-! End-to-end checked-core execution from `candidate.Exec` outputting
`Compact.output N answer` (for any safe `answer : Option ℕ`) to a bounded
`Draw.Runs` from `CofinalOversampledWideFirstCoreCm.landing` and exact
agreement with `Wave3GActualStoreCm.actualStore`. -/
noncomputable section
namespace Wave3GGoldenWholeRunCm

open BitTape
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalOversampleProductionObservedCm (checked source privateOut)
open KalaiCompositeRow (Classes classEquiv)
open ReachedCRTAdaptiveReblockCm (Draws)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GOpeningExecCm (checked_runs_from_landing)
open Wave3GActualStoreCm (actualStore actualStore_of_runs)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 178000

private theorem answer_none (N : ℕ) :
    CompactFinalCheckCm.answer N ((Compact.output N none .d).map CompactCandidateBitsCm.digit) = none := by
  have h1 : (Compact.output N none .d).map CompactCandidateBitsCm.digit = [] := rfl
  rw [h1]
  cases h : CompactFinalCheckCm.answer N [] with
  | none => rfl
  | some d =>
    have hsafe := CompactFinalCheckCm.safe N [] h
    simp [CompactFinalCheckCm.answer, Verify.finishValue, BitXHeap.Output.blank,
      BitXHeap.Output.finish] at h
    obtain ⟨_, rfl⟩ := h
    have hval : ∀ k, BitXHeap.value (List.replicate k false) = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, BitXHeap.value, ih]
    have h0 : BitXHeap.value (List.replicate N.size false) = 0 := hval N.size
    have hlt := hsafe.1
    omega

/-- `CompactCandidateGuardCm.block` preserves `Compact.output N answer` for
every safe `answer : Option ℕ` (both `none` and `some d` with `BitXHeap.Safe N d`). -/
theorem guard_preserves_output {P : Draw.Block Compact.Stack}
    {initial : Store Compact.Stack Cell} {coins : List Bool} {work N : ℕ}
    {answer : Option ℕ}
    (original : initial .x = Compact.bin N)
    (ran : P.Exec initial (Compact.output N answer) coins work)
    (safe : ∀ d, answer = some d → BitXHeap.Safe N d) :
    (CompactCandidateGuardCm.block P).Exec initial (Compact.output N answer) coins
      (CompactCandidateGuardBillCm.bill N (Compact.output N answer) work) := by
  cases answer with
  | none =>
    simpa only [answer_none N] using CompactCandidateGuardBillCm.reached N original ran
  | some d =>
    exact CompactCandidateGuardBillCm.winner original ran rfl (safe d rfl)

/-- From a private oversample run and a full `candidate.Exec` outputting a safe
`Compact.output (u * v) answer` whose guard bill fits `publicBudget k (u * v)`,
extract the bounded `Draw.Runs` from `landing` and prove `actualStore` equals
`Compact.output (u * v) answer`. -/
theorem landing_to_actualStore {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (start : Classes u v)
    (draws : Draws u v (raw (u * v) (B privateRates) (ζ privateRates)))
    (a : List Bool) (h : History) (after privateCoins suffixBits tail : List Bool)
    (privateWork candidateWork : ℕ) (answer : Option ℕ)
    (hcomp : (screens rh grh (classEquiv.symm start)
      (fun i => classEquiv.symm (draws i)) empty).read a = some (.complete h, after))
    (hcut : after = suffixBits ++ tail)
    (hsrc_x : (source privateRates k pos) .x = Compact.bin (u * v))
    (privateRun : ScheduledPrivateOversampleEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank (source privateRates k pos))
      (privateOut column privateRates margin k pos (classEquiv.symm start) h)
      privateCoins privateWork)
    (candRun : (CofinalOversampledWideFirstCoreCm.candidate
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block).Exec
      (source privateRates k pos) (Compact.output (u * v) answer)
      (privateCoins ++ suffixBits) candidateWork)
    (safe : ∀ d, answer = some d → BitXHeap.Safe (u * v) d)
    (fits : CompactCandidateGuardBillCm.bill (u * v) (Compact.output (u * v) answer) candidateWork ≤
      publicBudget k (u * v)) :
    let land := CofinalOversampledWideFirstCoreCm.landing
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
      (source privateRates k pos)
      (privateOut column privateRates margin k pos (classEquiv.symm start) h)
    ∃ suffixWork, suffixWork ≤ publicBudget k (u * v) ∧
      Draw.Runs checked.raw.rule land.pc land.store checked.raw.done
        (Block.fill checked.raw.Aux (Compact.output (u * v) answer)) suffixBits suffixWork ∧
      actualStore column privateRates margin k pos rh grh start draws a =
        Compact.output (u * v) answer := by
  intro land
  have hwhole : checked.raw.Exec (source privateRates k pos) (Compact.output (u * v) answer)
      (privateCoins ++ suffixBits)
      (CompactCandidateGuardBillCm.bill (u * v) (Compact.output (u * v) answer) candidateWork) :=
    guard_preserves_output hsrc_x candRun safe
  obtain ⟨sw, hsw, hran⟩ := checked_runs_from_landing
    CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block privateRun hwhole
  have hsw_fits : sw ≤ publicBudget k (u * v) := hsw.trans fits
  have hact := actualStore_of_runs column privateRates margin k pos rh grh start draws a
    h after suffixBits tail (Block.fill checked.raw.Aux (Compact.output (u * v) answer)) sw
    hcomp hcut hsw_fits hran
  exact ⟨sw, hsw_fits, hran, hact⟩

end Wave3GGoldenWholeRunCm

#print axioms Wave3GGoldenWholeRunCm.guard_preserves_output
#print axioms Wave3GGoldenWholeRunCm.landing_to_actualStore
