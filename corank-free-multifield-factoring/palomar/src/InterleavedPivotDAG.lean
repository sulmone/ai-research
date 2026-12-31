module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

@[expose] public section

namespace InterleavedPivotDAG

/-- Strict lexicographic order on `(tier, kind)` keys. -/
def LexKey (k1 k2 : ℕ × Fin 3) : Prop :=
  k1.1 < k2.1 ∨ (k1.1 = k2.1 ∧ k1.2 < k2.2)

lemma lexKey_irrefl (k : ℕ × Fin 3) : ¬ LexKey k k := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

lemma lexKey_trans {a b c : ℕ × Fin 3} (hab : LexKey a b) (hbc : LexKey b c) : LexKey a c := by
  rcases hab with h1 | ⟨h1, h1'⟩
  · rcases hbc with h2 | ⟨h2, _⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (h2 ▸ h1)
  · rcases hbc with h2 | ⟨h2, h2'⟩
    · exact Or.inl (h1.symm ▸ h2)
    · exact Or.inr ⟨h1.trans h2, lt_trans h1' h2'⟩

/-- An anchor row at `(j0, 0)` whose off-diagonal support consists only of
Stage-3B rational primes in bands `j' < j0` has every off-diagonal column
strictly to the left of `(j0, 0)`. -/
lemma anchor_row_strictly_left
    (j0 : ℕ) (_hj0 : 1 ≤ j0)
    (col : ℕ × Fin 3)
    (hcol : col.2 = 1 ∧ col.1 < j0) :
    LexKey col (j0, (0 : Fin 3)) := by
  exact Or.inl hcol.2

/-- A Stage-3B rational pivot at `(j, 1)` whose off-diagonal support consists
only of lower-band rational primes `(j', 1)` with `j' < j` and active anchors
`(j0, 0)` with `j0 ≤ j` has every off-diagonal column strictly to the left of
`(j, 1)`. -/
lemma rational_pivot_strictly_left
    (j : ℕ) (col : ℕ × Fin 3)
    (hcol : (col.2 = 1 ∧ col.1 < j) ∨ (col.2 = 0 ∧ col.1 ≤ j)) :
    LexKey col (j, (1 : Fin 3)) := by
  rcases hcol with ⟨h2, h1⟩ | ⟨h2, h1⟩
  · exact Or.inl h1
  · rcases lt_or_eq_of_le h1 with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      rw [h2]
      exact (by decide : (0 : Fin 3) < (1 : Fin 3))

/-- If the pivot keys are strictly increasing in `LexKey` and each row's
off-diagonal nonzero entries point to strictly smaller keys, then the matrix
is strictly upper triangular. -/
theorem sorted_pivots_upper_triangular
    {H : ℕ}
    (key : Fin H → ℕ × Fin 3)
    (hkey : ∀ r q : Fin H, r < q → LexKey (key r) (key q))
    (P : Fin H → Fin H → ZMod 2)
    (hdiag : ∀ r : Fin H, P r r = 1)
    (hrow : ∀ r c : Fin H, c ≠ r → P r c ≠ 0 → LexKey (key c) (key r)) :
    (∀ r : Fin H, P r r = 1) ∧ (∀ r q : Fin H, r < q → P r q = 0) := by
  refine ⟨hdiag, ?_⟩
  intro r q hrq
  by_contra hne
  have hlex : LexKey (key q) (key r) := hrow r q (ne_of_gt hrq) hne
  have hlex' : LexKey (key r) (key q) := hkey r q hrq
  have : LexKey (key r) (key r) := lexKey_trans hlex' hlex
  exact lexKey_irrefl _ this

/-- Unramified linear slope identification modulo a prime `q'`. -/
theorem slope_unique_mod_prime
    (q' : ℕ) [Fact q'.Prime]
    (a b : ZMod q') (hb : b ≠ 0) (s : ZMod q') :
    a - b * s = 0 ↔ s = a * b⁻¹ := by
  constructor
  · intro h
    have h1 : b * s = a := (sub_eq_zero.mp h).symm
    calc s = 1 * s := by ring
      _ = (b⁻¹ * b) * s := by rw [inv_mul_cancel₀ hb]
      _ = b⁻¹ * (b * s) := by ring
      _ = b⁻¹ * a := by rw [h1]
      _ = a * b⁻¹ := by ring
  · intro hs
    rw [hs]
    have h2 : b * (a * b⁻¹) = a := by
      calc b * (a * b⁻¹) = a * (b * b⁻¹) := by ring
        _ = a * 1 := by rw [mul_inv_cancel₀ hb]
        _ = a := by ring
    rw [h2, sub_self]

/-- Inductive `L`-band cascade pivot count. -/
def bandCascade (B_mult : ℕ) (init : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => init + (1 + B_mult) * bandCascade B_mult init L

lemma bandCascade_add_init_le (B_mult init : ℕ) (hB : 1 ≤ B_mult) :
    ∀ L : ℕ, bandCascade B_mult init L + init ≤ init * (1 + B_mult) ^ L := by
  intro L
  induction L with
  | zero =>
    simp [bandCascade]
  | succ L ih =>
    have hr : 2 ≤ 1 + B_mult := by omega
    have h1 : (1 + B_mult) * (bandCascade B_mult init L + init) ≤
        (1 + B_mult) * (init * (1 + B_mult) ^ L) :=
      Nat.mul_le_mul_left _ ih
    have h3 : 2 * init ≤ (1 + B_mult) * init := Nat.mul_le_mul_right init hr
    have h4 : bandCascade B_mult init (L + 1) + init =
        (1 + B_mult) * bandCascade B_mult init L + 2 * init := by
      simp [bandCascade]
      ring
    calc bandCascade B_mult init (L + 1) + init
        = (1 + B_mult) * bandCascade B_mult init L + 2 * init := h4
      _ ≤ (1 + B_mult) * bandCascade B_mult init L + (1 + B_mult) * init :=
          Nat.add_le_add_left h3 _
      _ = (1 + B_mult) * (bandCascade B_mult init L + init) := by ring
      _ ≤ (1 + B_mult) * (init * (1 + B_mult) ^ L) := h1
      _ = init * (1 + B_mult) ^ (L + 1) := by
          rw [pow_succ]
          ring

/-- The `L`-band cascade pivot count is bounded by `init * (1 + B_mult)^L`. -/
theorem bandCascade_le (B_mult init L : ℕ) (hB : 1 ≤ B_mult) :
    bandCascade B_mult init L ≤ init * (1 + B_mult) ^ L := by
  have h := bandCascade_add_init_le B_mult init hB L
  omega

#print axioms InterleavedPivotDAG.lexKey_irrefl
#print axioms InterleavedPivotDAG.lexKey_trans
#print axioms InterleavedPivotDAG.anchor_row_strictly_left
#print axioms InterleavedPivotDAG.rational_pivot_strictly_left
#print axioms InterleavedPivotDAG.sorted_pivots_upper_triangular
#print axioms InterleavedPivotDAG.slope_unique_mod_prime
#print axioms InterleavedPivotDAG.bandCascade_add_init_le
#print axioms InterleavedPivotDAG.bandCascade_le

end InterleavedPivotDAG
