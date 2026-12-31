/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOversampledWideFirstCoreCm
public import CofinalOversampleProductionObservedCm
public import CofinalWideFirstMixedCm
public import CofinalPublicCutCancellationCm
public import CofinalPublicForwardClockCm
public import CofinalOversampleMainTrimCm
public import Batteries.Tactic.OpenPrivate
import all ReachedPublicBlockReaderCm

@[expose] public section

/-! Deterministic prefix cancellation for `Draw.Runs` on stopped blocks,
plus explicit execution composition for `CofinalOversampledWideFirstCoreCm.afterMain`
and `checked_from_whole` landing-to-done runs. -/
noncomputable section
namespace Wave3GOpeningExecCm

open BitTape
open CofinalWinningDriverCm (Tape Aux receipt canContinue)
open CofinalPublicWinningTailCm (Checked Landing Full)
open CofinalOversampledWideFirstCoreCm (afterMain continued raw_reached)
open CofinalOversampleProductionObservedCm (checked)
open private follow terminal_read from ReachedPublicBlockReaderCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 178000

/-- If `before` runs from `(start, initial)` to `(mid, midStore)` consuming `prefixBits`,
and `whole` runs from `(start, initial)` to `(done, finalStore)` consuming `prefixBits ++ suffixBits`
on a stopped `Draw.Block`, then `suffixBits` drives `(mid, midStore)` to `(done, finalStore)`
in at most `wholeWork` steps. -/
theorem runs_cancel {I : Type} (P : Draw.Block I) [DecidableEq P.PC]
    {start mid : P.PC} {initial midStore finalStore : Store (I ⊕ P.Aux) Cell}
    {prefixBits suffixBits : List Bool} {prefixWork wholeWork : ℕ}
    (before : Draw.Runs P.rule start initial mid midStore prefixBits prefixWork)
    (whole : Draw.Runs P.rule start initial P.done finalStore (prefixBits ++ suffixBits) wholeWork) :
    ∃ suffixWork, suffixWork ≤ wholeWork ∧
      Draw.Runs P.rule mid midStore P.done finalStore suffixBits suffixWork := by
  obtain ⟨u₁, _, hpre⟩ := follow P.rule P.done P.stopped before
  obtain ⟨u₂, hu₂, hwh⟩ := follow P.rule P.done P.stopped whole
  have heq : (FairStoppedSuffix.Reader.bounded (ReachedPublicBlockReaderCm.instruction P.rule P.done)
      wholeWork (mid, midStore)).read suffixBits = some (some finalStore, []) := by
    have h1 := hpre wholeWork suffixBits
    have h2 := hwh (u₁ + wholeWork - u₂) []
    rw [List.append_nil, Nat.add_sub_of_le (by omega : u₂ ≤ u₁ + wholeWork), terminal_read] at h2
    exact h1.symm.trans h2
  obtain ⟨used, sw, hcut, hsw, hran⟩ :=
    ReachedPublicBlockReadbackCm.bounded_runs P.rule P.done wholeWork heq
  rw [List.append_nil] at hcut
  exact ⟨sw, hsw, hcut ▸ hran⟩

/-- Compose `CofinalOversampledWideFirstCoreCm.afterMain` from its 4 stages:
Main receipt mount, Main factor mount (no-early-factor pass-through), trim + prepare, and `body`. -/
theorem afterMain_exec (narrow trim : Draw.Block Tape)
    {a b c d e : Store Tape Cell} {trimBits bodyBits : List Bool}
    {w₁ w₂ w₃ w₄ : ℕ}
    (mountReceipt : (receipt.subcall CofinalMainReceiptMountCm.block).Exec a b w₁)
    (noEarlyMain :
      (CofinalWideFirstMainFactorMountCm.block
        ((trim.seq CofinalPrepareReceiptsCm.block.draw).seq (CofinalWideFirstMixedCm.body narrow))).Exec
        b e (trimBits ++ bodyBits) (w₂ + w₃ + w₄)) :
    (afterMain narrow trim).Exec a e (trimBits ++ bodyBits) (w₁ + 1 + (w₂ + w₃ + w₄)) := by
  simpa only [afterMain, List.nil_append] using mountReceipt.draw.seq noEarlyMain

/-- Given a private entry run and a full checked `raw.Exec` consuming `privateCoins ++ suffixBits`
within `wholeWork` steps, cancel the private prefix to obtain a direct `Draw.Runs` from
`CofinalOversampledWideFirstCoreCm.landing` to `checked.raw.done`. -/
theorem checked_runs_from_landing (narrow trim : Draw.Block Tape)
    {start endState : Store Compact.Stack Cell}
    {privateOut : Store PlannedPrivateEntryCm.Tape Cell}
    {privateCoins suffixBits : List Bool} {privateWork wholeWork : ℕ}
    (privateRun : ScheduledPrivateOversampleEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank start) privateOut privateCoins privateWork)
    (whole : (CofinalOversampledWideFirstCoreCm.checked narrow trim).raw.Exec
      start endState (privateCoins ++ suffixBits) wholeWork) :
    let C := CofinalOversampledWideFirstCoreCm.checked narrow trim
    let land := CofinalOversampledWideFirstCoreCm.landing narrow trim start privateOut
    ∃ suffixWork, suffixWork ≤ wholeWork ∧
      Draw.Runs C.raw.rule land.pc land.store C.raw.done
        (Block.fill C.raw.Aux endState) suffixBits suffixWork := by
  intro C land
  letI : DecidableEq C.raw.PC := Classical.decEq _
  have hpre : Draw.Runs C.raw.rule C.raw.start (Block.fill C.raw.Aux start)
      land.pc land.store privateCoins (CofinalNativePrivateLandingCm.prefixFee start privateWork) :=
    raw_reached narrow trim privateRun
  exact runs_cancel C.raw hpre whole

end Wave3GOpeningExecCm

#print axioms Wave3GOpeningExecCm.runs_cancel
#print axioms Wave3GOpeningExecCm.afterMain_exec
#print axioms Wave3GOpeningExecCm.checked_runs_from_landing
