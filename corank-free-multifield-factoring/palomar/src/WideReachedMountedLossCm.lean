/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedLocalFailureCm
public import RetimedWideChildExchangeCm

@[expose] public section

/-! Identify the mounted clean loss with the incidence charge on
the same decoded physical word. -/
noncomputable section
namespace WideReachedMountedLossCm

open Finset FifthIncoming
open AuxiliaryExecutedFrame (Mode)
open BitAuxiliaryNumberSchedule (Frame)
open RelaxedDispatchCm (Mount)
open WideReachedTreeDebitCm (Good)
open WideReachedCleanDebitCm (carrier keys)
open WideReachedLocalFailureCm (Numeric nextBad)
open MainParentChildIncidences (tapeForm)
open LateAuxiliaryExecutionCounts (phase)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 5000000

variable {N : ℕ}

private theorem incidence_cast {m n : ℕ} (eq : m=n) (f : FieldIncidences.Form n)
    (S : Finset FieldIncidences.Point) (Y l a q b : ℕ) :
    FieldIncidences.X (eq.symm ▸ f) S Y l a q b=FieldIncidences.X f S Y l a q b := by
  cases eq
  rfl

theorem loss {n : ℕ} (c : Mount N) (R : Frame) (m : Mode)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (degree : c.field.d=n+2)
    (formed : c.field.F=(degree.symm ▸ tapeForm c.field.Q c.field.r f xs))
    (bad : WideReachedCleanDebitCm.ChildTest) :
    WideReachedCleanDebitCm.loss c R m bad=
      RetimedWideChildExchangeCm.loss (Q:=c.field.Q) (r:=c.field.r) f xs (carrier c R m)
        R.child m.parent (phase m).val (keys c R) bad := by
  unfold WideReachedCleanDebitCm.loss RetimedWideChildExchangeCm.loss RetimedWideChildExchangeCm.incidence
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro b _
  rw [formed,incidence_cast degree]

theorem internal {n l : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (c : Mount N) (R : Frame) (rows : List Frame) (s : ZMod l)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (degree : c.field.d=n+2)
    (formed : c.field.F=(degree.symm ▸ tapeForm c.field.Q c.field.r f xs))
    (direct : Prop) (_lp : 0<l) {μ volume τ : ℝ} (τp : 0<τ)
    (numeric : ¬direct → Numeric c R (.internal l s) μ volume ∧ τ≤μ) :
    (if ¬Good c (.internal l s) (R::rows) then 1/(l:ℝ) else 0)≤
      (if direct then 1/(l:ℝ) else 0)+4/((l:ℝ)*τ)*
        RetimedWideChildExchangeCm.loss (Q:=c.field.Q) (r:=c.field.r) f xs
          (carrier c R (.internal l s)) R.child l s.val (keys c R) (nextBad c rows) := by
  have debit := WideReachedLocalFailureCm.debit rh grh c R (.internal l s) rows direct τp
    (one_div_nonneg.mpr (Nat.cast_nonneg l)) numeric
  rw [loss c R (.internal l s) f xs degree formed] at debit
  simp only [Mode.parent,phase] at debit
  have same : 4*(1/(l:ℝ))/τ=4/((l:ℝ)*τ) := by ring
  rwa [same] at debit

theorem source {n : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (c : Mount N) (R : Frame) (rows : List Frame) (p : ℕ)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (degree : c.field.d=n+2)
    (formed : c.field.F=(degree.symm ▸ tapeForm c.field.Q c.field.r f xs))
    (direct : Prop) {μ volume τ : ℝ} (τp : 0<τ)
    (numeric : ¬direct → Numeric c R (.source p) μ volume ∧ τ≤μ) :
    (if ¬Good c (.source p) (R::rows) then (1:ℝ) else 0)≤
      (if direct then 1 else 0)+4/τ*
        RetimedWideChildExchangeCm.loss (Q:=c.field.Q) (r:=c.field.r) f xs
          (carrier c R (.source p)) R.child 1 0 (keys c R) (nextBad c rows) := by
  have debit := WideReachedLocalFailureCm.debit rh grh c R (.source p) rows direct τp
    zero_le_one numeric
  rw [loss c R (.source p) f xs degree formed] at debit
  have phaseZero : (phase (.source p)).val=0 := by
    change (0:ZMod 1).val=0
    simp
  rw [phaseZero] at debit
  simpa only [mul_one,Mode.parent] using debit

end WideReachedMountedLossCm

#print axioms WideReachedMountedLossCm.internal
#print axioms WideReachedMountedLossCm.source
