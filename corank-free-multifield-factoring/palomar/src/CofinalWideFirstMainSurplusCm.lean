/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainJoinedSignedDriverCm
public import MainFactorPickCm
public import MainOutcomeBitsCm

@[expose] public section

/-! The literal Main receipt failure test and a clear Main factor scan
give the success count on the same original numbered rows. -/
noncomputable section
namespace CofinalWideFirstMainSurplusCm

open BitXCode
open CappedPrivateDescendantDemandCm (Record frame)
open MainJoinedSignedDriverCm (failedReceipt failures)
open MainInternalChildLoop (Outcome)
open MainFactorPickCm (first pick)
open MainOutcomeBitsCm (flags successful)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4100000

private theorem each {N lo hi : ℕ} (row : Record N) :
    failedReceipt (frame lo hi row) = if row.2.failedFlag then 1 else 0 := by
  obtain ⟨i,o⟩ := row
  cases o <;> simp [failedReceipt,frame,PrivateDescendantTagsCm.output,
    CappedPrivateDescendantSlotCm.output,BitTape.Private.FactorScan.tree,Outcome.failedFlag,T.left,T.right,T.tag]

private theorem failures_nonneg (xs : List T) : 0 ≤ failures xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    change 0 ≤ failedReceipt x + failures xs
    exact add_nonneg (by unfold failedReceipt; split <;> norm_num) ih

theorem flags_count {N : ℕ} (lo hi : ℕ) (main : List (Record N))
    (noMiss : ¬ 0<failures (main.map (frame lo hi))) (noFactor : first main = none) :
    (flags main).count true = main.length := by
  induction main with
  | nil => rfl
  | cons head tail ih =>
    have no : failures ((head::tail).map (frame lo hi)) ≤ 0 := le_of_not_gt noMiss
    change failedReceipt (frame lo hi head)+failures (tail.map (frame lo hi)) ≤ 0 at no
    have good : 0 ≤ failedReceipt (frame lo hi head) := by unfold failedReceipt; split <;> norm_num
    have tailNo : ¬ 0<failures (tail.map (frame lo hi)) := by linarith only [good,no]
    obtain ⟨i,out⟩ := head
    cases out with
    | failed =>
      rw [each] at no
      simp only [Outcome.failedFlag,ite_true] at no
      exact False.elim (by linarith only [no,failures_nonneg (tail.map (frame lo hi))])
    | factor d proper =>
      simp [first, pick] at noFactor
    | row rs =>
      have tailClear : first tail=none := by simpa [first,pick] using noFactor
      have count := ih tailNo tailClear
      change (true::flags tail).count true=(⟨i,.row rs⟩::tail).length
      simp [count]

theorem surplus {N : ℕ} (lo hi columns : ℕ) (main : List (Record N))
    (captured : main.length=64*columns)
    (noMiss : ¬ 0<failures (main.map (frame lo hi))) (noFactor : first main = none) :
    48*columns≤(flags main).count true := by
  rw [flags_count lo hi main noMiss noFactor,captured]
  omega

end CofinalWideFirstMainSurplusCm

#print axioms CofinalWideFirstMainSurplusCm.flags_count
#print axioms CofinalWideFirstMainSurplusCm.surplus
