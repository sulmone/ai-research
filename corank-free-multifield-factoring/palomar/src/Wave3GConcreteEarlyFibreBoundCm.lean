module

public import PrivateVirtualUniform
public import CofinalIdealWinningFloorCm
public import KalaiCompositeRow
import all PrivateVirtualUniform
import all KalaiCompositeRow

@[expose] public section

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

open Finset
open PrivateVirtualUniform (prob)

namespace Wave3GConcreteEarlyFibreBoundCm

/-- Union bound over a finite index set, by induction on the finset. -/
private theorem prob_exists_finset_le {X ι : Type*} [Fintype X] [Nonempty X]
    [DecidableEq ι] (s : Finset ι) (P : ι → X → Prop) (c : ι → ℝ)
    (h : ∀ i, prob (P i) ≤ c i) :
    prob (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : prob (fun x : X => ∃ i ∈ (∅ : Finset ι), P i x) = 0 := by
      have : (fun x : X => ∃ i ∈ (∅ : Finset ι), P i x) = fun _ => False := by
        funext x; simp
      rw [this]
      exact PrivateVirtualUniform.prob_false X
    rw [h0]; simp
  | insert a s ha ih =>
    have hsub : (fun x : X => ∃ i ∈ insert a s, P i x) =
        fun x => P a x ∨ ∃ i ∈ s, P i x := by
      funext x
      apply propext
      simp only [Finset.mem_insert]
      constructor
      · rintro ⟨i, rfl | hi, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨i, hi, hx⟩
      · rintro (hx | ⟨i, hi, hx⟩)
        · exact ⟨a, Or.inl rfl, hx⟩
        · exact ⟨i, Or.inr hi, hx⟩
    rw [hsub]
    have hor := PrivateVirtualUniform.prob_or (fun x => P a x)
      (fun x => ∃ i ∈ s, P i x)
    calc prob (fun x => P a x ∨ ∃ i ∈ s, P i x)
        ≤ prob (fun x => P a x) + prob (fun x => ∃ i ∈ s, P i x) := hor
      _ ≤ c a + ∑ i ∈ s, c i := add_le_add (h a) ih
      _ = ∑ i ∈ insert a s, c i := by rw [Finset.sum_insert ha]

/-- Double counting: the number of `y` with `y^2 = T^2` is at most `K`. -/
private theorem card_sq_fibre_le {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (K : ℕ) (hK : ∀ a : G, ((univ : Finset G).filter (fun T => T ^ 2 = a ^ 2)).card ≤ K)
    (T : G) :
    ((univ : Finset G).filter (fun y => y ^ 2 = T ^ 2)).card ≤ K := by
  have h := hK T
  simpa using h

/-- Counting bound: `prob (∃ T, T^2 = y^2 ∧ bad T) ≤ K * prob bad`. -/
private theorem prob_exists_sq_fibre_le {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (K : ℕ) (hK : ∀ a : G, ((univ : Finset G).filter (fun T => T ^ 2 = a ^ 2)).card ≤ K)
    (bad : G → Prop) [DecidablePred bad] :
    prob (fun y : G => ∃ T : G, T ^ 2 = y ^ 2 ∧ bad T) ≤ (K : ℝ) * prob bad := by
  classical
  let S : Finset G := (univ : Finset G).filter bad
  let A : Finset G := (univ : Finset G).filter (fun y => ∃ T : G, T ^ 2 = y ^ 2 ∧ bad T)
  have hcard : A.card ≤ K * S.card := by
    have hsub : A ⊆ S.biUnion (fun T => (univ : Finset G).filter (fun y => y ^ 2 = T ^ 2)) := by
      intro y hy
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨T, hT, hbadT⟩ := hy
      simp only [Finset.mem_biUnion, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨T, hbadT, by simp [hT]⟩
    calc A.card
        ≤ (S.biUnion (fun T => (univ : Finset G).filter (fun y => y ^ 2 = T ^ 2))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ T ∈ S, ((univ : Finset G).filter (fun y => y ^ 2 = T ^ 2)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ T ∈ S, K := Finset.sum_le_sum (fun T _ => card_sq_fibre_le K hK T)
      _ = S.card * K := by rw [Finset.sum_const, smul_eq_mul]
      _ = K * S.card := Nat.mul_comm _ _
  have hprobA : prob (fun y : G => ∃ T : G, T ^ 2 = y ^ 2 ∧ bad T)
      = (A.card : ℝ) / (Fintype.card G : ℝ) := by
    convert PrivateVirtualUniform.prob_card (fun y : G => ∃ T : G, T ^ 2 = y ^ 2 ∧ bad T)
  have hprobS : prob bad = (S.card : ℝ) / (Fintype.card G : ℝ) := by
    convert PrivateVirtualUniform.prob_card bad
  rw [hprobA, hprobS]
  have hcardR : (A.card : ℝ) ≤ (K : ℝ) * (S.card : ℝ) := by exact_mod_cast hcard
  have hpos : (0 : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_nonneg _
  calc (A.card : ℝ) / (Fintype.card G : ℝ)
      ≤ ((K : ℝ) * (S.card : ℝ)) / (Fintype.card G : ℝ) := by
        exact div_le_div_of_nonneg_right hcardR hpos
    _ = (K : ℝ) * ((S.card : ℝ) / (Fintype.card G : ℝ)) := by ring

private theorem prob_const_eq {X : Type*} [Fintype X] [Nonempty X] (p : Prop) :
    PrivateVirtualUniform.prob (fun _ : X => p) = PrivateVirtualUniform.indicator p := by
  unfold PrivateVirtualUniform.prob
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

private theorem prob_seeded_draw {G : Type} [Fintype G] [Nonempty G]
    (rawCount fuel : ℕ) (i : Fin rawCount) (Q : G → Prop) :
    PrivateVirtualUniform.prob
      (fun x : CofinalIdealWinningFloorCm.Seeded G rawCount fuel => Q (x.2.1 i)) =
      PrivateVirtualUniform.prob Q := by
  have h1 : PrivateVirtualUniform.prob
      (fun x : G × ((Fin rawCount → G) × CofinalIdealWinningFloorCm.Word fuel) => Q (x.2.1 i)) =
      PrivateVirtualUniform.prob
      (fun y : (Fin rawCount → G) × CofinalIdealWinningFloorCm.Word fuel => Q (y.1 i)) := by
    rw [PrivateVirtualUniform.prob_prod (fun (_ : G)
      (y : (Fin rawCount → G) × CofinalIdealWinningFloorCm.Word fuel) => Q (y.1 i))]
    unfold PrivateVirtualUniform.prob
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have h2 : PrivateVirtualUniform.prob
      (fun y : (Fin rawCount → G) × CofinalIdealWinningFloorCm.Word fuel => Q (y.1 i)) =
      PrivateVirtualUniform.prob (fun f : Fin rawCount → G => Q (f i)) := by
    rw [PrivateVirtualUniform.prob_prod (fun (f : Fin rawCount → G)
      (_ : CofinalIdealWinningFloorCm.Word fuel) => Q (f i))]
    unfold PrivateVirtualUniform.prob
    congr 1
    exact Finset.sum_congr rfl (fun f _ => prob_const_eq (Q (f i)))
  have h3 : PrivateVirtualUniform.prob (fun f : Fin rawCount → G => Q (f i)) =
      PrivateVirtualUniform.prob Q := by
    let e := Equiv.piSplitAt i (fun _ : Fin rawCount => G)
    rw [← PrivateVirtualUniform.prob_equiv e.symm (fun f : Fin rawCount → G => Q (f i))]
    have hfun : (fun p : G × (∀ j : {j : Fin rawCount // j ≠ i}, G) => Q (e.symm p i)) =
        fun p => Q p.1 := by
      funext p
      have heq : e.symm p i = p.1 := by simp [e, Equiv.piSplitAt]
      rw [heq]
    rw [hfun, PrivateVirtualUniform.prob_prod (fun (a : G) (_ : ∀ j : {j : Fin rawCount // j ≠ i}, G) => Q a)]
    unfold PrivateVirtualUniform.prob
    congr 1
    exact Finset.sum_congr rfl (fun a _ => prob_const_eq (Q a))
  exact h1.trans (h2.trans h3)

/-- Main theorem: early fibre union bound (abstract over any finite `CommGroup G`). -/
theorem early_fibre_union_bound_group {G : Type} [CommGroup G] [Fintype G] [Nonempty G]
    (rawCount fuel : ℕ) (bad : G → Prop) (c_bad : ℝ)
    (hbad : PrivateVirtualUniform.prob bad ≤ c_bad)
    (K : ℕ)
    (hsq : ∀ a : G, ((Finset.univ : Finset G).filter (fun T => T ^ 2 = a ^ 2)).card ≤ K) :
    PrivateVirtualUniform.prob
      (fun x : CofinalIdealWinningFloorCm.Seeded G rawCount fuel =>
        ∃ i : Fin rawCount, ∃ T : G, x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 ∧ bad T)
      ≤ (rawCount : ℝ) * (K : ℝ) * c_bad := by
  let X := CofinalIdealWinningFloorCm.Seeded G rawCount fuel
  let P : Fin rawCount → X → Prop := fun i x =>
    ∃ T : G, x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 ∧ bad T
  have hstep1 : PrivateVirtualUniform.prob (fun x : X => ∃ i : Fin rawCount, P i x)
      ≤ ∑ i : Fin rawCount, PrivateVirtualUniform.prob (P i) := by
    have := prob_exists_finset_le (Finset.univ : Finset (Fin rawCount)) P
      (fun i => PrivateVirtualUniform.prob (P i)) (fun i => le_refl _)
    simpa using this
  have hstep2 : ∀ i : Fin rawCount, PrivateVirtualUniform.prob (P i)
      ≤ (K : ℝ) * c_bad := by
    intro i
    have hrew' : ∀ x : X, P i x ↔ ∃ T : G, T ^ 2 = (x.2.1 i) ^ 2 ∧ bad T := by
      intro x
      constructor
      · rintro ⟨T, hT, hb⟩; exact ⟨T, mul_left_cancel hT, hb⟩
      · rintro ⟨T, hT, hb⟩; exact ⟨T, by rw [hT], hb⟩
    have hfun : P i = fun x : X => ∃ T : G, T ^ 2 = (x.2.1 i) ^ 2 ∧ bad T := by
      funext x; exact propext (hrew' x)
    rw [hfun, prob_seeded_draw rawCount fuel i (fun y : G => ∃ T : G, T ^ 2 = y ^ 2 ∧ bad T)]
    calc PrivateVirtualUniform.prob (fun y : G => ∃ T : G, T ^ 2 = y ^ 2 ∧ bad T)
        ≤ (K : ℝ) * PrivateVirtualUniform.prob bad := prob_exists_sq_fibre_le K hsq bad
      _ ≤ (K : ℝ) * c_bad := mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg K)
  calc PrivateVirtualUniform.prob (fun x : X => ∃ i : Fin rawCount, P i x)
      ≤ ∑ i : Fin rawCount, PrivateVirtualUniform.prob (P i) := hstep1
    _ ≤ ∑ _i : Fin rawCount, ((K : ℝ) * c_bad) :=
        Finset.sum_le_sum (fun i _ => hstep2 i)
    _ = (rawCount : ℝ) * ((K : ℝ) * c_bad) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (rawCount : ℝ) * (K : ℝ) * c_bad := by ring

/-- Specialization to `KalaiCompositeRow.Classes u v`. -/
theorem early_fibre_union_bound {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (rawCount fuel : ℕ) (bad : KalaiCompositeRow.Classes u v → Prop)
    (c_bad : ℝ)
    (hbad : PrivateVirtualUniform.prob bad ≤ c_bad)
    (K : ℕ)
    (hsq : ∀ a : KalaiCompositeRow.Classes u v,
      ((Finset.univ : Finset (KalaiCompositeRow.Classes u v)).filter
        (fun T => T ^ 2 = a ^ 2)).card ≤ K) :
    PrivateVirtualUniform.prob
      (fun x : CofinalIdealWinningFloorCm.Seeded
          (KalaiCompositeRow.Classes u v) rawCount fuel =>
        ∃ i : Fin rawCount, ∃ T : KalaiCompositeRow.Classes u v,
          x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 ∧ bad T)
      ≤ (rawCount : ℝ) * (K : ℝ) * c_bad :=
  early_fibre_union_bound_group rawCount fuel bad c_bad hbad K hsq

end Wave3GConcreteEarlyFibreBoundCm

#print axioms Wave3GConcreteEarlyFibreBoundCm.early_fibre_union_bound
