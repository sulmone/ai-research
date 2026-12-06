module

public import DLP.Space.DifferenceMachine

@[expose] public section

namespace DLP.Space

open Groundwork Groundwork.Prog Finset

/-- For the standard representations used by the evaluator, the encoded
length also bounds the counted-state size. -/
class SizeLeLen (α : Type) [HasSize α] [Enc α] : Prop where
  le : ∀ a : α, size a ≤ len a

instance : SizeLeLen Unit := ⟨fun a => by simp [len_unit]⟩
instance : SizeLeLen Bool := ⟨fun a => by simp [len_bool]⟩
instance : SizeLeLen ℕ := ⟨fun a => by rw [size_nat, len_nat]; omega⟩
instance : SizeLeLen ℤ := ⟨fun a => by rw [size_int, len_int]; omega⟩
instance {α β : Type} [HasSize α] [Enc α] [SizeLeLen α]
    [HasSize β] [Enc β] [SizeLeLen β] : SizeLeLen (α × β) :=
  ⟨fun a => by rw [size_prod, len_pair]; have := SizeLeLen.le a.1; have := SizeLeLen.le a.2; omega⟩
instance {α β : Type} [HasSize α] [Enc α] [SizeLeLen α]
    [HasSize β] [Enc β] [SizeLeLen β] : SizeLeLen (α ⊕ β) :=
  ⟨fun a => by cases a with
    | inl x => rw [size_inl, len_inl]; have := SizeLeLen.le x; omega
    | inr x => rw [size_inr, len_inr]; have := SizeLeLen.le x; omega⟩
instance {α : Type} [HasSize α] [Enc α] [SizeLeLen α] : SizeLeLen (Option α) :=
  ⟨fun a => by cases a with
    | none => rw [size_none, len_none]; omega
    | some x => rw [size_some, len_some]; have := SizeLeLen.le x; omega⟩
instance {α : Type} [HasSize α] [Enc α] [SizeLeLen α] : SizeLeLen (List α) :=
  ⟨fun l => by
    induction l with
    | nil => simp [len_nil]
    | cons x l ih =>
      rw [size_list, len_cons, List.map_cons, List.sum_cons]
      rw [size_list] at ih
      have := SizeLeLen.le x
      omega⟩

theorem poly_size_bound {α β : Type} [Enc α] [HasSize α] [Carried α]
    [Enc β] [HasSize β] [SizeLeLen β] {f : α → β} (hf : PolyT f) :
    ∃ p, PB p ∧ Monotone p ∧ ∀ x, size (f x) ≤ p (size x) := by
  obtain ⟨p, hp, hm, hle⟩ := hf.len_bound
  refine ⟨fun n => p (7 * n), hp.comp ((PB.const 7).mul PB.id'), fun _ _ h =>
    hm (Nat.mul_le_mul_left 7 h), ?_⟩
  intro x
  have h := Carried.le x
  exact (SizeLeLen.le (f x)).trans ((hle x).trans (hm (by omega)))

theorem pb_le_width_power {R : ℕ → ℕ} (hR : PB R) :
    ∃ p, ∀ lam, 1 ≤ lam → R lam ≤ (2 * lam) ^ p := by
  obtain ⟨c, hc⟩ := hR
  refine ⟨2 * c, fun lam hlam => (hc lam).trans ?_⟩
  have hc' : c ≤ (2 * lam) ^ c :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  calc
    c * (lam + 1) ^ c ≤ (2 * lam) ^ c * (2 * lam) ^ c :=
      Nat.mul_le_mul hc' (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [← pow_add, two_mul c]

/-- A halting integer output of a certified machine has polynomial bit
length in the space bound of that run. -/
theorem output_size_bound {α β : Type} [Enc α] [Enc β] [HasSize β] [SizeLeLen β]
    {M : Stepped α β} [IsPolyT M] :
    ∃ f, PB f ∧ Monotone f ∧ ∀ a t S z, M.Runs a t S z → size z ≤ f S := by
  obtain ⟨p, hp, hm, hle⟩ := (IsPolyT.out (M := M)).len_bound
  refine ⟨fun n => p (7 * n), hp.comp ((PB.const 7).mul PB.id'), fun _ _ h =>
    hm (Nat.mul_le_mul_left 7 h), ?_⟩
  intro a t S z hr
  have hs : len (M.run a t) ≤ 7 * S := by
    have h := (Carried.le (M.run a t)).trans
      (Nat.mul_le_mul_left _ ((Stepped.Reaches.iterate hr).2 t))
    omega
  have h := (hle (M.run a t)).trans (hm hs)
  rw [hr.out_run le_rfl, len_some] at h
  have := SizeLeLen.le z
  change size z ≤ p (7 * S)
  omega

theorem integer_output_size {α : Type} [Enc α] {M : Stepped α ℤ} [IsPolyT M] :
    ∃ f, PB f ∧ Monotone f ∧ ∀ a t S z, M.Runs a t S z → size z ≤ f S :=
  output_size_bound (M := M)

/-- Sum a range of integer-producing subroutines with a binary counter and
a single accumulator. The room uses the subroutine's room and bit length
bounds, plus the bit length of the loop limit. -/
theorem sumRange_runs_bounded {α : Type} [HasSize α] {N : α → ℕ}
    {M : Stepped (α × ℕ) ℤ} (a : α) (v : ℕ → ℤ) (T S B : ℕ)
    (hr : ∀ j < N a, M.Runs (a, j) T S (v j))
    (hb : ∀ j < N a, size (v j) ≤ B) :
    (Stepped.sumRange N M).Runs a (N a * (T + 1))
      (size a + 2 * size (N a) + S + B + 1) (∑ j ∈ range (N a), v j) := by
  have hterm (j : ℕ) (hj : j < N a) : (v j).natAbs ≤ 2 ^ B := by
    have h := hb j hj
    rw [size_int] at h
    exact (Nat.size_le.mp (by omega : (v j).natAbs.size ≤ B)).le
  have h := Stepped.sumRange_runs (fun _ => T) v (2 ^ B) S hr hterm
  refine h.mono (by simp) ?_
  have hn : (N a * 2 ^ B).size ≤ (N a).size + B := by
    apply Nat.size_le.mpr
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.two_pow_pos _)
  simp only [size_nat]
  omega

end DLP.Space
