/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainJoinedSignedDriverCm
public import RetainedPivotBudget
import all RetainedPivotBudget

@[expose] public section

/-! Charge the live signed Main batch on the actual chronological
rows, with a finite public suffix left for later stages. -/
noncomputable section
namespace CofinalMainCascadeDebitCm

open BitTape
open Filter Real IntegerInputScales
open BitTape.Private.Entry (Setting)
open RetimedMainCallbackCm (Plan)
open CappedPrivateDescendantSlotCm (Row)
open MainHybridFairReaderCm (root)
open MainStreamedDebitCm (SoundSource)
open MainJoinedSignedDriverCm (readRows incomplete)
open MainInternalDepthFirst (budgetScale)
open FifthOwnRationalPopulation (rationalCutoff)
open FairStoppedSuffix FairStoppedSuffix.Reader

set_option maxRecDepth 29000
set_option maxHeartbeats 5500000

private theorem rootPrice (N : ℕ) :
    (N.size:ℝ)*(1/(budgetScale N:ℝ))≤1/(2:ℝ)^N.size := by
  have b : 0<(2:ℝ)^N.size := by positivity
  have m : (0:ℝ)≤N.size := Nat.cast_nonneg _
  have scale : (N.size:ℝ)≤16*((N.size:ℝ)+1) := by linarith only [m]
  calc
    _ = (N.size:ℝ)/(budgetScale N:ℝ) := by rw [one_div,div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by unfold budgetScale; positivity) b).mpr
      have priced := mul_le_mul_of_nonneg_right scale b.le
      push_cast [budgetScale]
      nlinarith only [priced]

theorem capacity :
    ∀ᶠ N : ℕ in atTop,∀ m≤rationalCutoff N,
      (m:ℝ)*((N.size:ℝ)*(1/(budgetScale N:ℝ)))≤exp (-H N) := by
  filter_upwards [RetainedPivotBudget.capacity] with N room
  intro m cap
  calc
    _ ≤ (m:ℝ)*(1/(2:ℝ)^N.size) :=
      mul_le_mul_of_nonneg_left (rootPrice N) (Nat.cast_nonneg m)
    _ = (m:ℝ)/(2:ℝ)^N.size := by rw [one_div,div_eq_mul_inv]
    _ ≤ 1/exp (H N) := (div_le_div_iff₀ (by positivity) (exp_pos _)).mpr
      (((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) (exp_pos (H N)).le).trans room).trans_eq (one_mul _).symm)
    _ = _ := by rw [one_div,Real.exp_neg]

theorem reached :
    ∀ᶠ N : ℕ in atTop,∀ {k : ℕ} (c : Plan N) (a : Setting k N) (lo hi i : ℕ) (rows : List (Row N)),
      rows.length≤rationalCutoff N →
      (∀ row∈rows,row.original.endpoint.a≤N) →
      (∀ row∈rows,SoundSource a.s.Q a.s.r (MainHybridReaderCm.source c a) row.factors) →
      (∀ row∈rows,∀ pe∈row.factors,(root c a pe.1).mean MainStreamedDebitCm.failed≤1/(budgetScale N:ℝ)) →
      ∀ drawBound suffix : ℕ,(readRows c a lo hi i rows).depth≤drawBound →
      ∀ pay : List Bool→ℝ,(∀ xs,pay xs≤1) →
      uniform (drawBound+suffix) (fun bits=>match (readRows c a lo hi i rows).read bits with
        | none=>0
        | some (receipts,rest)=>incomplete receipts*pay (rest.take suffix))≤exp (-H N) := by
  filter_upwards [capacity] with N room
  intro k c a lo hi i rows card fit sound good drawBound suffix depth pay cap
  exact (MainJoinedSignedDriverCm.finite_prefix c a lo hi i rows fit sound (by positivity)
    good drawBound suffix depth pay cap).trans (room rows.length card)

end CofinalMainCascadeDebitCm

#print axioms CofinalMainCascadeDebitCm.reached
