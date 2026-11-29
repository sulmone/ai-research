import Mathlib.Tactic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Squarefree

/-! Multiplicity of a distinct prime product in the ordered-tuple sum. -/

noncomputable section
open scoped BigOperators Classical

namespace Six

/-- Each ordering of a given support is a bijection onto that support. -/
private def supportOrderEquiv {α : Type*} [Fintype α] {k : ℕ} (P : Finset α) :
    {f : Fin k → α // Function.Injective f ∧ Finset.univ.image f = P} ≃ (Fin k ≃ P) where
  toFun f := Equiv.ofBijective
    (fun i => ⟨f.1 i, f.2.2.le (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
    ⟨fun _ _ h => f.2.1 (congrArg Subtype.val h), by
      intro p
      have hp := f.2.2.symm.le p.property
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp
      exact ⟨i, Subtype.ext hi⟩⟩
  invFun e := ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, by
    ext p
    constructor
    · intro hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact (e i).property
    · intro hp
      obtain ⟨i, hi⟩ := e.surjective ⟨p, hp⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, congrArg Subtype.val hi⟩⟩
  left_inv _ := rfl
  right_inv _ := Equiv.ext (fun _ => rfl)

/-- There are k! injective tuples with a prescribed k-element support. -/
theorem card_ordered_support {α : Type*} [Fintype α] {k : ℕ} (P : Finset α)
    (hP : P.card = k) :
    (Finset.univ.filter (fun f : Fin k → α =>
      Function.Injective f ∧ Finset.univ.image f = P)).card = k.factorial := by
  classical
  rw [← Fintype.card_subtype]
  calc
    _ = Fintype.card (Fin k ≃ P) := Fintype.card_congr (supportOrderEquiv P)
    _ = _ := by simpa using Fintype.card_equiv (Finset.equivFinOfCardEq hP).symm

/-- The leading factor two cancels, and the prime factors recover the support. -/
theorem twice_prime_prod_eq_iff {P Q : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime) :
    2 * (∏ p ∈ P, p) = 2 * (∏ q ∈ Q, q) ↔ P = Q := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have he : (∏ p ∈ P, p) = ∏ q ∈ Q, q := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  simpa only [Nat.primeFactors_prod hP, Nat.primeFactors_prod hQ] using congrArg Nat.primeFactors he

/-- For a finite prime alphabet, each integer produced by a prescribed k-prime
support has exactly k! preimages among ordered injective tuples. -/
theorem primeProductMultiplicity (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {k : ℕ} (P : Finset ↥S) (hP : P.card = k) :
    (Finset.univ.filter (fun f : Fin k → ↥S =>
      Function.Injective f ∧ 2 * (∏ i, (f i : ℕ)) = 2 * ∏ p ∈ P, (p : ℕ))).card =
      k.factorial := by
  classical
  have key (U V : Finset ↥S) :
      2 * (∏ p ∈ U, (p : ℕ)) = 2 * (∏ p ∈ V, (p : ℕ)) ↔ U = V := by
    let incl : ↥S ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    have hprime (W : Finset ↥S) : ∀ p ∈ W.map incl, Nat.Prime p := by
      intro p hp
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
      exact hS q q.property
    have eq := twice_prime_prod_eq_iff (hprime U) (hprime V)
    simpa only [Finset.prod_map, Function.Embedding.coeFn_mk, Finset.map_inj, incl] using eq
  rw [← card_ordered_support P hP]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply and_congr_right
  intro h
  rw [← key]
  apply Iff.of_eq
  apply congrArg (fun n : ℕ => 2 * n = 2 * ∏ p ∈ P, (p : ℕ))
  let inst : DecidableEq ↥S := fun a b => Classical.propDecidable (a = b)
  exact (Finset.prod_image (f := fun p : ↥S => (p : ℕ)) (s := Finset.univ) h.injOn).symm

/-- A target integer with no tuple has empty fiber. Every nonempty fiber of the
distinct-product map has k! elements. -/
theorem primeProductFiber_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (k m : ℕ) :
    (Finset.univ.filter (fun f : Fin k → ↥S =>
      Function.Injective f ∧ 2 * (∏ i, (f i : ℕ)) = m)).card ≤ k.factorial := by
  classical
  let T := Finset.univ.filter (fun f : Fin k → ↥S =>
    Function.Injective f ∧ 2 * (∏ i, (f i : ℕ)) = m)
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with ht | ⟨f, hf⟩
  · simp [ht]
  · obtain ⟨hinj, hnum⟩ := (Finset.mem_filter.mp hf).2
    let P := Finset.univ.image f
    have hP : P.card = k := by simp [P, Finset.card_image_of_injective _ hinj]
    have hm : 2 * (∏ p ∈ P, (p : ℕ)) = m := by
      rw [← hnum]
      exact congrArg (2 * ·) (Finset.prod_image (f := fun p : ↥S => (p : ℕ)) hinj.injOn)
    simpa [T, ← hm] using (primeProductMultiplicity S hS P hP).le

/-- Sum weights over the actual tuple type. Every nonzero contribution must
come from a distinct tuple producing a member of H. -/
theorem primeProductWeight_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (k : ℕ) (H : Finset ℕ) (weight : (Fin k → ↥S) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hweight : ∀ f, weight f ≠ 0 → weight f ≤ M)
    (hsupp : ∀ f, weight f ≠ 0 →
      Function.Injective f ∧ 2 * (∏ i, (f i : ℕ)) ∈ H) :
    ∑ f, weight f ≤ M * (k.factorial : ℝ) * H.card := by
  classical
  let T := Finset.univ.filter (fun f : Fin k → ↥S => weight f ≠ 0)
  let emit (f : Fin k → ↥S) := 2 * ∏ i, (f i : ℕ)
  have supp {f} (hf : f ∈ T) := hsupp f (Finset.mem_filter.mp hf).2
  have bound (m : ℕ) : (T.filter (fun f => emit f = m)).card ≤ k.factorial := by
    apply le_trans (Finset.card_le_card ?_) (primeProductFiber_le S hS k m)
    intro f hf
    obtain ⟨hfT, hfm⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (supp hfT).1, hfm⟩
  have hcard : T.card ≤ H.card * k.factorial := by
    calc
      T.card = ∑ m ∈ H, (T.filter (fun f => emit f = m)).card :=
        Finset.card_eq_sum_card_fiberwise (fun f hf => (supp hf).2)
      _ ≤ ∑ _m ∈ H, k.factorial := Finset.sum_le_sum (fun m _ => bound m)
      _ = _ := by simp
  calc
    ∑ f, weight f = ∑ f ∈ T, weight f := (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ _f ∈ T, M := Finset.sum_le_sum fun f hf => hweight f (Finset.mem_filter.mp hf).2
    _ = M * (T.card : ℝ) := by simp [mul_comm]
    _ ≤ M * ((H.card * k.factorial : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) hM
    _ = _ := by push_cast; ring

end Six
