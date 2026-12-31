/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedQuotaGeometryCm

@[expose] public section

/-! A failed reached row pays its direct failure or a quantitative
loss of clean ordinary hits on that same resident field. -/
noncomputable section
namespace WideReachedLocalFailureCm

open Finset Real FifthIncoming
open AuxiliaryExecutedFrame (Mode)
open AuxiliaryExecutedArguments (rational algebraic)
open BitAuxiliaryNumberSchedule (Frame)
open RelaxedDispatchCm (Mount)
open WideReachedGateCm (ordinaryPoints rationalPoints admissibleMode)
open WideReachedTreeDebitCm (Good)
open WideReachedCleanDebitCm (loss)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 16500
set_option maxHeartbeats 5500000

variable {N : ℕ}

def nextBad (c : Mount N) (rows : List Frame) : WideReachedCleanDebitCm.ChildTest :=
  fun q s => ¬Good c (.internal q s) (BitTape.Public.lookup q rows)

structure Numeric (c : Mount N) (R : Frame) (m : Mode) (μ volume : ℝ) : Prop where
  prime : m.prime.Prime
  admissible : admissibleMode c.field.Q c.field.r m
  Q : c.field.Q∈fieldPrimes c.field.S.height
  r : c.field.r∈offsets c.field.S.height
  bigQ : m.prime<c.field.Q
  box : 16≤c.field.S.height*R.width
  algebraicBudget : AuxiliaryExecutedFrameGate.Numeric N R.child
  denominator : R.child≤R.width/2
  cut : R.child≤c.field.S.first.child
  arguments : ∀ v∈ordinaryPoints c R m,
    rational m.tag c.field.Q c.field.r v≤N^3 ∧ algebraic m.parent c.field.F v≤N^3
  inverse : 0<c.field.S.inverse
  meanPositive : 0<μ
  ordinaryLow : μ/2≤((ordinaryPoints c R m).card:ℝ)
  ordinaryHigh : ((ordinaryPoints c R m).card:ℝ)≤3*μ/2
  rationalCost : ((rationalPoints c R m).card:ℝ)≤(c.field.S.inverse:ℝ)*μ
  volumeExact : volume=(R.width:ℝ)^2/((m.tag:ℝ)*m.parent)
  volumeCost : 4*volume≤(c.field.S.inverse:ℝ)*μ

theorem good (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (c : Mount N) (R : Frame) (m : Mode) (rows : List Frame) {μ volume : ℝ}
    (data : Numeric c R m μ volume) (erasure : loss c R m (nextBad c rows)≤μ/4) :
    Good c m (R::rows) := by
  have rsub := WideReachedQuotaGeometryCm.rational_subset c R m data.prime data.Q data.r data.bigQ
  have osub := WideReachedQuotaGeometryCm.ordinary_subset c R m data.prime data.admissible
  have occupied : (rationalPoints c R m).Nonempty :=
    (card_pos.mp (Nat.cast_pos.mp ((half_pos data.meanPositive).trans_le data.ordinaryLow))).mono osub
  have padded := WideReachedQuotaGeometryCm.padded c R m data.prime data.Q data.r data.bigQ occupied
  rw [←data.volumeExact] at padded
  have localData := WideReachedCleanDebitCm.localPrices c R m (nextBad c rows)
    data.prime data.admissible data.box data.algebraicBudget rsub osub data.arguments
    data.inverse data.meanPositive data.ordinaryLow data.ordinaryHigh data.rationalCost
    padded data.volumeCost erasure
  exact WideReachedCleanDebitCm.frame rh grh c R m rows localData
    (WideReachedQuotaGeometryCm.denominator c R m data.prime data.admissible data.denominator) data.cut

theorem debit (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (c : Mount N) (R : Frame) (m : Mode) (rows : List Frame) (direct : Prop)
    {μ volume τ w : ℝ} (τp : 0<τ) (w0 : 0≤w)
    (data : ¬direct → Numeric c R m μ volume ∧ τ≤μ) :
    (if ¬Good c m (R::rows) then w else 0)≤
      (if direct then w else 0)+(4*w/τ)*loss c R m (nextBad c rows) := by
  have loss0 : 0≤loss c R m (nextBad c rows) := by
    unfold loss
    exact sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>by split <;> positivity))
  have debt0 := mul_nonneg (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) w0) τp.le) loss0
  by_cases d : direct
  · rw [ite_eq_left d]
    split
    · exact le_add_of_nonneg_right debt0
    · exact add_nonneg w0 debt0
  · rw [ite_eq_right d,zero_add]
    by_cases fail : ¬Good c m (R::rows)
    · rw [ite_eq_left fail]
      obtain ⟨h,τμ⟩ := data d
      have debt : μ/4≤loss c R m (nextBad c rows) :=
        le_of_not_gt (fun small => fail (good rh grh c R m rows h small.le))
      have low := (div_le_div_of_nonneg_right τμ (by norm_num : (0:ℝ)≤4)).trans debt
      have cost := mul_le_mul_of_nonneg_left low (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) w0) τp.le)
      exact (show w=(4*w/τ)*(τ/4) by field_simp [τp.ne']).le.trans cost
    · rw [ite_eq_right fail]
      exact debt0

end WideReachedLocalFailureCm

#print axioms WideReachedLocalFailureCm.good
#print axioms WideReachedLocalFailureCm.debit
