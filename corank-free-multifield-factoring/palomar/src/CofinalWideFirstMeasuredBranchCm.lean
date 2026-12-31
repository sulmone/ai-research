/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideFirstErasureLawCm
public import ReachedCRTAdaptiveCompactCm

@[expose] public section

/-! The native short tag and the earlier Wide-first loss use the same
executed erasure mask and chronological retained count. -/
noncomputable section
namespace CofinalWideFirstMeasuredBranchCm

open BitTape BitXCode
open NativeMixedLedger (Family)
open PrivateMixedDriverTailCm (Ledger Exit chosen)
open CofinalWideFirstErasureCm (admittedFailure wideCerts)
open CappedPrivateDescendantDemandCm (Record requests)
open PrivateCompletionMaskCm (Certificate covered)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open WideReachedQueueBookCm (foundFactor)
open DescendantExpandedSparseCm (sparseAnswer)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 34500
set_option maxHeartbeats 5950000

theorem same_measure {N : ℕ} (l : Ledger N) {before model : Store WideQualifiedMaskCm.Port Cell}
    {liveWork modelWork : ℕ}
    (live : WideErasureUseCm.block.Exec before l.resident.erasure liveWork)
    (modelRun : WideErasureUseCm.block.Exec before model modelWork) :
    l.resident.erasure WideQualifiedMaskCm.maskPort = model WideQualifiedMaskCm.maskPort ∧
      l.resident.erasure WideQualifiedMaskCm.countPort = model WideQualifiedMaskCm.countPort := by
  let emptyCoin : Stream := fun _ => false
  have empty : Draw.Covers emptyCoin 0 [] := trivial
  have same := (ReachedCRTAdaptiveCompactCm.at_cursors WideErasureUseCm.block.draw
    live.draw modelRun.draw empty empty rfl
    (fun m => (m WideQualifiedMaskCm.maskPort, m WideQualifiedMaskCm.countPort))).1
  exact Prod.mk.inj same

theorem short_count {N k : ℕ} [NeZero N] (F : Family N k) (f : T)
    (l : Ledger N) (caps : PrivateMixedRationalTailCm.Caps) (budget q : ℕ)
    (positive : 0<q) (seed : ZMod N) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (fair : Stream) (cursor : ℕ)
    (tag : (chosen l caps budget q positive seed slots fair cursor).tag = Exit.short.tag) :
    l.count < q := by
  by_contra enough
  have quota : q ≤ l.count := Nat.le_of_not_gt enough
  by_cases accepted : (sparseAnswer l.records
    (Nat.lt_of_lt_of_le positive quota) l.countFits fair cursor).isSome <;>
    simp [chosen, quota, accepted, Exit.tag] at tag

/-- A short tag from the reached solver, with the completed first
gate and lower band coverage, is the exact Wide-first charged event. -/
theorem native {N k : ℕ} [NeZero N] (F : Family N k) (f : T)
    (l : Ledger N) (caps : PrivateMixedRationalTailCm.Caps) (budget q : ℕ)
    (positive : 0<q) (seed : ZMod N) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (fair : Stream) (cursor : ℕ)
    (main : List (Record N)) (ps : List ℕ) (occurrence ordinal lower top hi want : ℕ)
    (outs : List (Outcome N Word)) (narrow : List Certificate) (report : List Bool)
    (out : Store PrivateMixedDriverTailCm.Tape Cell)
    (tag : out PrivateMixedDriverTailCm.tagAt =
      [(chosen l caps budget q positive seed slots fair cursor).tag])
    (short : out PrivateMixedDriverTailCm.tagAt = [Exit.short.tag])
    (price : q ≤ want)
    (clear : ¬LaterBandTargetLatchCm.missed report)
    (complete : ∀ p∈(requests lower hi main).flatten, p≤top → covered narrow p=true)
    (noFactor : ¬foundFactor outs)
    {before model : Store WideQualifiedMaskCm.Port Cell} {liveWork modelWork : ℕ}
    (erased : WideErasureUseCm.block.Exec before l.resident.erasure liveWork)
    (measured : WideErasureUseCm.block.Exec before model modelWork)
    (mask : model WideQualifiedMaskCm.maskPort = BitTape.bits
      (SuccessfulDescendantMaskCm.mask main
        (WideCompletionGateCm.qualified report (wideCerts ps occurrence ordinal outs) narrow) lower hi)) :
    admittedFailure main ps occurrence ordinal lower top hi want outs ⟨narrow,report,l.count⟩ := by
  have small := short_count F f l caps budget q positive seed slots fair cursor
    (List.cons.inj (tag.symm.trans short)).1
  exact CofinalWideFirstErasureLawCm.reached_leaf l main ps occurrence ordinal lower top hi want outs narrow report
    clear complete ((same_measure l erased measured).1.trans mask) (small.trans_le price) noFactor

end CofinalWideFirstMeasuredBranchCm

#print axioms CofinalWideFirstMeasuredBranchCm.same_measure
#print axioms CofinalWideFirstMeasuredBranchCm.short_count
#print axioms CofinalWideFirstMeasuredBranchCm.native
