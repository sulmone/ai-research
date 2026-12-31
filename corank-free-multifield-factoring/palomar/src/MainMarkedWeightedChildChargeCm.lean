/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedLoadDebit

@[expose] public section

/-! Charge the exact retained Main child mask after summing the
measured complete-band excesses and the failed-address debit. -/
noncomputable section
namespace MainMarkedWeightedChildChargeCm

open Finset FiniteExpectation OriginalFieldLaw Real
open FifthIncoming (envSize)
open Wave3GPrivateTenMainInputs (law degree fieldHeight)
open PhysicalRootedLaw (count mark)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 6600000

variable {N n q : ℕ} [NeZero q]

theorem excess {ι : Type} {A : Type} (P : Law A) (J : Finset ι)
    (L : ι→A→ℝ) (cap err : ι→ℝ)
    (control : ∀ k∈J,P.mean (fun a => (max (L k a-cap k) 0)^2) ≤ (err k)^2) :
    P.mean (fun a => (max ((∑k∈J,L k a)-(∑k∈J,cap k)) 0)^2)  ≤ 
      (J.card:ℝ)*∑k∈J,(err k)^2 := by
  let g := fun a => ∑ k∈J,(max (L k a-cap k) 0)^2
  have cmp := P.mono (f:=fun a => (max ((∑k∈J,L k a)-(∑k∈J,cap k)) 0)^2)
    (g:=fun a => (J.card:ℝ)*g a) (by
      intro a _
      have h : max ((∑k∈J,L k a)-(∑k∈J,cap k)) 0 ≤ ∑k∈J,max (L k a-cap k) 0 := by
        apply max_le
        · rw [←sum_sub_distrib]
          exact sum_le_sum (fun _ _=>le_max_left _ _)
        · exact sum_nonneg (fun _ _=>le_max_right _ _)
      exact (pow_le_pow_left₀ (le_max_right _ _) h 2).trans (sq_sum_le_card_mul_sum_sq (s:=J)
        (f:=fun k=>max (L k a-cap k) 0)))
  rw [P.mean_scale] at cmp
  unfold g at cmp
  rw [P.mean_sum] at cmp
  exact cmp.trans (mul_le_mul_of_nonneg_left (sum_le_sum control) (Nat.cast_nonneg _))

theorem charged {B : ℚ} (big : 64 ≤ N.size) (env : 0<envSize (fieldHeight N)) (degreeEq : degree N=n)
    (f : ℕ→ℕ→FieldIncidences.Form n)
    (I typical rare : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ)
    (badChild : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop) (cap err errAddr : ℝ) (positive : 0<err) :
    let P := law N B big env
    let m := mark (q:=q) f
    let mean := fun g : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ => count P m (fun z => g z.1.1.1 z.1.1.2 z.2 z.1.2)
    mean (fun _ _ _ _=>1) ≤ 3 →
    (∀ Q r s xs, I Q r s xs ≤ typical Q r s xs+rare Q r s xs) →
    (∀ Q r s xs,0 ≤ rare Q r s xs) →
    mean (fun Q r s xs=>(max (typical Q r s xs-cap) 0)^2) ≤ err^2 → mean rare ≤ errAddr →
    mean (fun Q r s xs => if badChild Q r s xs then I Q r s xs else 0) ≤ 
      cap*mean (fun Q r s xs => if badChild Q r s xs then 1 else 0)+2*err+errAddr := by
  intro P m mean mass split rarePos excess addr
  have usual := Wave3GMainRetimedLoadDebit.debit_of_excess (B:=B) big env degreeEq f typical badChild cap err positive
    mass excess
  let f₀ := fun z : PhysicalRootedLaw.Tape × ZMod q =>
    if badChild z.1.1.1 z.1.1.2 z.2 z.1.2 then I z.1.1.1 z.1.1.2 z.2 z.1.2 else 0
  let f₁ := fun z : PhysicalRootedLaw.Tape × ZMod q =>
    if badChild z.1.1.1 z.1.1.2 z.2 z.1.2 then typical z.1.1.1 z.1.1.2 z.2 z.1.2 else 0
  let f₂ := fun z : PhysicalRootedLaw.Tape × ZMod q => rare z.1.1.1 z.1.1.2 z.2 z.1.2
  have point (z : PhysicalRootedLaw.Tape × ZMod q) : f₀ z ≤ f₁ z+f₂ z := by
    unfold f₀ f₁ f₂
    by_cases yes : badChild z.1.1.1 z.1.1.2 z.2 z.1.2
    · rw [ite_eq_left yes,ite_eq_left yes]
      exact split _ _ _ _
    · rw [ite_eq_right yes,ite_eq_right yes,zero_add]
      exact rarePos _ _ _ _
  unfold mean at usual addr ⊢
  change count P m f₀ ≤ _
  have bound := P.mono (f:=fun z => ∑s : ZMod q,if m z s then f₀ (z,s) else 0)
    (g:=fun z => ∑s : ZMod q,if m z s then f₁ (z,s)+f₂ (z,s) else 0) (fun z _ => sum_le_sum (fun s _=>by
      split
      · exact point (z,s)
      · exact le_rfl))
  have eq : P.mean (fun z => ∑s : ZMod q,if m z s then f₁ (z,s)+f₂ (z,s) else 0) =
      count P m f₁+count P m f₂ := by
    unfold count
    rw [←P.mean_add]
    apply P.congr
    intro z _
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro s _
    by_cases a : m z s <;> simp [a]
  change count P m f₀ ≤ _ at bound
  rw [eq] at bound
  exact bound.trans (add_le_add usual addr)

end MainMarkedWeightedChildChargeCm

#print axioms MainMarkedWeightedChildChargeCm.charged
