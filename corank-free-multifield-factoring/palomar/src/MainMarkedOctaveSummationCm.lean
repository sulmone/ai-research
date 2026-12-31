/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedWeightedChildChargeCm

@[expose] public section

/-! Sum literal complete-band loads under the same original mark.
Only sums over reached coefficient witnesses are used. -/
noncomputable section
namespace MainMarkedOctaveSummationCm

open Finset OriginalFieldLaw FiniteExpectation
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 6800000

variable {q : ℕ} [NeZero q]

theorem sum {ι : Type} (P : Law PhysicalRootedLaw.Tape) (mark : PhysicalRootedLaw.Tape→ZMod q→Prop)
    (J : Finset ι) (F : ι→PhysicalRootedLaw.Tape×ZMod q→ℝ) :
    PhysicalRootedLaw.count P mark (fun z=>∑ k∈J,F k z) = ∑k∈J,PhysicalRootedLaw.count P mark (F k) := by
  unfold PhysicalRootedLaw.count
  rw [←P.mean_sum J (fun k z=>∑s : ZMod q,if mark z s then F k (z,s) else 0)]
  apply P.congr
  intro z _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  split
  · rfl
  · exact sum_const_zero.symm

theorem excess {ι : Type} (P : Law PhysicalRootedLaw.Tape) (mark : PhysicalRootedLaw.Tape→ZMod q→Prop)
    (J : Finset ι) (F : ι→PhysicalRootedLaw.Tape×ZMod q→ℝ) (cap err : ℝ)
    (control : ∀ k∈J, PhysicalRootedLaw.count P mark (fun z=>(max (F k z-cap) 0)^2) ≤ err) :
    PhysicalRootedLaw.count P mark (fun z=>(max ((∑k∈J,F k z)-(J.card:ℝ)*cap) 0)^2) ≤ 
      (J.card:ℝ)^2*err := by
  let G := fun k z=>(max (F k z-cap) 0)^2
  have point (z : PhysicalRootedLaw.Tape×ZMod q) :
      (max ((∑k∈J,F k z)-(J.card:ℝ)*cap) 0)^2 ≤ (J.card:ℝ)*∑k∈J,G k z := by
    have forward : max ((∑ k∈J,F k z)-(J.card:ℝ)*cap) 0 ≤ ∑k∈J,max (F k z-cap) 0 := by
      apply max_le
      · rw [←nsmul_eq_mul,←sum_const,←sum_sub_distrib]
        exact sum_le_sum fun _ _=>le_max_left _ _
      · exact sum_nonneg fun _ _=>le_max_right _ _
    exact (pow_le_pow_left₀ (le_max_right _ _) forward 2).trans (sq_sum_le_card_mul_sum_sq
      (s:=J) (f:=fun k=>max (F k z-cap) 0))
  have cmp := P.mono (f:= fun z=>∑ s : ZMod q,if mark z s then (max ((∑k∈J,F k (z,s))-(J.card:ℝ)*cap) 0)^2 else 0)
    (g:=fun z=>(J.card:ℝ)*∑s : ZMod q,if mark z s then ∑k∈J,G k (z,s) else 0)
    (fun z _ => by
      rw [mul_sum]
      apply sum_le_sum
      intro s _
      split
      · exact point (z,s)
      · rw [mul_zero])
  rw [P.mean_scale] at cmp
  have scaled :
      PhysicalRootedLaw.count P mark (fun z=>(max ((∑k∈J,F k z)-(J.card:ℝ)*cap) 0)^2) ≤
        (J.card:ℝ)*PhysicalRootedLaw.count P mark (fun z=>∑k∈J,G k z) := by
    exact cmp
  rw [sum P mark J G] at scaled
  refine scaled.trans ((mul_le_mul_of_nonneg_left (sum_le_sum control) (Nat.cast_nonneg _)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,pow_two]
  ring

end MainMarkedOctaveSummationCm

#print axioms MainMarkedOctaveSummationCm.sum
#print axioms MainMarkedOctaveSummationCm.excess
