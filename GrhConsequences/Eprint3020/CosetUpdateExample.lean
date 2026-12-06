module

public import GrhConsequences.Eprint3020.CosetUpdate

@[expose] public section

/-!
# The mod-12 example for Lemma 4.4 as an executable check

From the review of 2026/3020, Lemma 4.4: modulo 12, `4x ≡ 4` leaves
`{1, 4, 7, 10}`; adding `3x ≡ 3` leaves `{1}`.  The representative `1` already satisfies the new
equation (`r0 = 0`), yet the lattice must shrink (`g* = 3 < 12`).

Every `decide` below is checked by the kernel (no `native_decide`).
-/

open Finset Eprint3020.CosetUpdate

namespace Eprint3020.CosetUpdateExample

/-! ### Brute force, directly in `ZMod 12` -/

example : (univ.filter fun x : ZMod 12 => 4 * x = 4) = {1, 4, 7, 10} := by decide
example : (univ.filter fun x : ZMod 12 => 4 * x = 4 ∧ 3 * x = 3) = {1} := by decide
-- the representative 1 already satisfies the new congruence
example : (3 : ZMod 12) * 1 = 3 := by decide

/-! ### The same example through the definitions of `CosetUpdate`, with `N = 1` -/

/-- In dimension one, the coset `x0 + ⟨h⟩` is the range of `k ↦ x0 + k h`. -/
lemma coset_one (M : ℕ) [NeZero M] (x0 h : ℤ) :
    coset M ![x0] ![![h]] = Set.range (fun k : ZMod M => ![(x0 : ZMod M) + k * h]) := by
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    have hl' : l ∈ AddSubgroup.zmultiples ![h] := by
      rw [AddSubgroup.zmultiples_eq_closure]
      simpa [lat, Set.range_unique] using hl
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hl'
    refine ⟨(j : ZMod M), ?_⟩
    funext i
    fin_cases i
    simp
  · rintro ⟨k, rfl⟩
    refine ⟨((k.val : ℤ)) • ![h], ?_, ?_⟩
    · exact AddSubgroup.zsmul_mem (lat ![![h]])
        (AddSubgroup.subset_closure (Set.mem_range_self (0 : Fin 1))) _
    · funext i
      fin_cases i
      simp

/-- Step 2 of the example: `A = 1 + ⟨3⟩ = {1,4,7,10}` (mod 12), new congruence `3x ≡ 3`. -/
lemma coset_step2 :
    coset 12 ![1] ![![3]] = ↑({![1], ![4], ![7], ![10]} : Finset (Fin 1 → ZMod 12)) := by
  rw [coset_one]
  ext x
  simp only [Set.mem_range, coe_insert, coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  revert x
  decide

lemma card_coset_step2 : Nat.card (coset 12 ![1] ![![3]]) = 4 := by
  rw [coset_step2, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

lemma gstar_step2 : gstar 12 ![![3]] ![3] = 3 := by
  simp [gstar, dotZ_apply]
  decide

lemma update_step2_nonempty : (update 12 ![1] ![![3]] ![3] 3).Nonempty := by
  refine ⟨![1], ?_, ?_⟩
  · rw [coset_step2]; decide
  · simp

/-- The general theorem predicts `|A'| = 4 · 3 / 12 = 1`. -/
theorem card_update_step2_by_theorem : Nat.card (update 12 ![1] ![![3]] ![3] 3) = 1 := by
  have h := lemma_4_4_a ![1] ![![3]] ![3] (3 : ZMod 12) update_step2_nonempty
  rw [card_coset_step2, gstar_step2] at h
  omega

/-- Brute force agrees: `A' = {1}`. -/
theorem update_step2_brute :
    update 12 ![1] ![![3]] ![3] 3 = ↑({![1]} : Finset (Fin 1 → ZMod 12)) := by
  ext x
  simp only [update, coset_step2, Set.mem_ofPred_eq, Finset.mem_coe, phi_apply]
  revert x
  decide

/-- The representative `x0 = 1` satisfies `3x ≡ 3` (so (b) does not apply), yet `g* = 3 < 12`,
so the lattice shrinks strictly: the generator `3` of `Λ` is not in the kernel lattice `Λ'`. -/
theorem step2_lattice_shrinks :
    phi 12 ![3] (red 12 1 ![1]) = 3 ∧ gstar 12 ![![3]] ![3] < 12 ∧
      ![3] ∈ lat ![![3]] ∧ ![3] ∉ kerLat 12 ![![3]] ![3] := by
  refine ⟨by simp, by rw [gstar_step2]; norm_num, AddSubgroup.subset_closure ⟨0, rfl⟩, ?_⟩
  intro h
  have := (AddSubgroup.mem_inf.mp h).2
  rw [AddMonoidHom.mem_ker] at this
  revert this
  simp
  decide

/-- Step 1: from the full space `0 + ⟨1⟩`, the congruence `4x ≡ 4` (violated by `x0 = 0`). -/
lemma card_coset_step1 : Nat.card (coset 12 ![0] ![![1]]) = 12 := by
  rw [coset_one]
  have : Set.range (fun k : ZMod 12 => ![((0 : ℤ) : ZMod 12) + k * ((1 : ℤ) : ZMod 12)]) =
      Set.univ := by
    ext x; simp only [Set.mem_range, Set.mem_univ, iff_true]
    refine ⟨x 0, ?_⟩
    funext i; fin_cases i; simp
  rw [this, Nat.card_univ, Nat.card_eq_fintype_card]
  simp

lemma gstar_step1 : gstar 12 ![![1]] ![4] = 4 := by
  simp [gstar, dotZ_apply]
  decide

lemma update_step1_nonempty : (update 12 ![0] ![![1]] ![4] 4).Nonempty := by
  refine ⟨![1], ⟨![1], AddSubgroup.subset_closure ⟨0, rfl⟩, ?_⟩, ?_⟩
  · funext i; fin_cases i; simp
  · simp

theorem card_update_step1_by_theorem : Nat.card (update 12 ![0] ![![1]] ![4] 4) = 4 := by
  have h := lemma_4_4_a ![0] ![![1]] ![4] (4 : ZMod 12) update_step1_nonempty
  rw [card_coset_step1, gstar_step1] at h
  omega

/-- (b) applies at step 1: `x0 = 0` violates `4x ≡ 4`, and the coset at least halves. -/
theorem step1_halving : 2 * Nat.card (update 12 ![0] ![![1]] ![4] 4) ≤ 12 := by
  have h := (lemma_4_4_b ![0] ![![1]] ![4] (4 : ZMod 12) update_step1_nonempty
    (by simp; decide)).2
  rwa [card_coset_step1] at h

end Eprint3020.CosetUpdateExample

