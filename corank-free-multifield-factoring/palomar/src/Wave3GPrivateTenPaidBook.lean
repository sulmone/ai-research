/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenPaidCapture

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenPaidBook

open Filter Finset
open scoped Classical Topology
open Wave3GPrivateTenPaidScan
open Wave3GPrivateTenPaidCapture
open Wave3GPrivateTenMask (Mask represented)
open MainPrivateScreenReports (initial)
open FastEllipticTargetOnly (TargetTriples)
open KalaiClassLaw

set_option maxHeartbeats 3900000
set_option maxRecDepth 15500

abbrev Book (N : ℕ) (B : ℚ) (n : ℕ) := Fin n→Tape N B order

def unsafeOn {N : ℕ} {B : ℚ} {n : ℕ} (mask : Mask N) (data : Fin n→Reduced N)
    (g : Book N B n) (i : Fin n) : Prop :=
  data i∈represented mask ∧ ¬safeAlong order (initial (data i).a (data i).positive) (g i)

private theorem margin {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] (i : I) (P : T→Prop) :
    ((univ : Finset (I→T)).filter (fun u=>P (u i))).card =
      ((univ : Finset T).filter P).card * Fintype.card ({j : I // j≠i}→T) := by
  let E := Equiv.funSplitAt i T
  let A := (univ : Finset (I→T)).filter (fun u=>P (u i))
  let B := (univ : Finset T).filter P
  have h : A.map E.toEmbedding=B×ˢ(univ : Finset ({j : I // j≠i}→T)) := by
    ext t
    constructor
    · intro hp
      obtain ⟨u,hu,e⟩ := mem_map.mp hp
      have good := (mem_filter.mp hu).2
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
      rw [←e]
      exact good
    · intro hp
      have ht := (mem_filter.mp (mem_product.mp hp).1).2
      refine mem_map.mpr ⟨E.symm t,mem_filter.mpr ⟨mem_univ _,?_⟩,E.apply_symm_apply t⟩
      change P (E (E.symm t)).1
      rw [E.apply_symm_apply]
      exact ht
  change A.card=B.card*Fintype.card ({j : I // j≠i}→T)
  rw [←card_univ,←card_product,←h,card_map]

private theorem union_card {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] (P : I→T→Prop)
    (scale charge : ℕ) (D : DecidablePred (fun u : I→T => ∃ i,P i (u i))) (localBound : ∀ i,
      scale*((univ : Finset T).filter (P i)).card≤charge*Fintype.card T) :
    scale*(@Finset.filter _ _ D (univ : Finset (I→T))).card
      ≤Fintype.card I*charge*Fintype.card (I→T) := by
  let C (i : I) := (univ : Finset (I→T)).filter (fun u=>P i (u i))
  have eq : @Finset.filter _ _ D (univ : Finset (I→T))=univ.biUnion C := by
    ext t
    simp [C]
  rw [eq]
  apply (Nat.mul_le_mul_left scale card_biUnion_le).trans
  rw [mul_sum]
  have each (i : I) : scale*(C i).card≤charge*Fintype.card (I→T) := by
    have eq := Fintype.card_congr (Equiv.funSplitAt i T)
    rw [Fintype.card_prod] at eq
    unfold C
    rw [margin,←Nat.mul_assoc,eq,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (localBound i)
  exact (sum_le_sum fun i _=>each i).trans_eq (by simp [Nat.mul_assoc])

/-- For an arbitrary fixed raw class array, one independent actual
numerical book prices every represented-slot report failure together. -/
theorem book_price (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {c : ℝ} (cp : 0<c) (models : TargetTriples c) {B : ℚ} (bp : (0:ℝ)<B) :
    ∀ᶠ N : ℕ in atTop,∀ (mask : Mask N) {n : ℕ} (data : Fin n→Reduced N),
      2^(128*N.size)*((univ : Finset (Book N B n)).filter
        (fun g=>∃ i,unsafeOn mask data g i)).card
      ≤ (n*(40*N.size))*Fintype.card (Book N B n) := by
  filter_upwards [Wave3GPrivateTenPaidTape.joint_price rh grh cp models bp] with N fine
  intro mask n data
  let P := fun (i : Fin n) (g : Tape N B order) =>
    data i∈represented mask ∧ ¬safeAlong order (initial (data i).a (data i).positive) g
  have b (i : Fin n) : 2^(128*N.size)*((univ : Finset (Tape N B order)).filter (P i)).card
        ≤ (40*N.size)*Fintype.card (Tape N B order) := by
    by_cases h : data i∈represented mask
    · simpa only [P,h,true_and] using fine mask (data i) h (initial (data i).a (data i).positive)
    · simp [P,h]
  have step := union_card P (2^(128*N.size)) (40*N.size) (fun u => (inferInstance : Decidable (∃ i,P i (u i)))) (fun i => by
    rw [Finset.filter_congr_decidable]
    exact b i)
  rw [Fintype.card_fin] at step
  have q :
      ((univ : Finset (Book N B n)).filter (fun g=>∃ i,unsafeOn mask data g i)) =
        ((univ : Finset (Book N B n)).filter (fun g=>∃ i,P i (g i))) := by
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  rw [q]
  exact step

end Wave3GPrivateTenPaidBook

#print axioms Wave3GPrivateTenPaidBook.book_price
