module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic

@[expose] public section

namespace BezoutSublatticeEquidist

/-- Planar determinant of two integer vectors. -/
def det2 (P Q : ℤ × ℤ) : ℤ := P.1 * Q.2 - Q.1 * P.2

theorem det2_self (P : ℤ × ℤ) : det2 P P = 0 := by
  unfold det2
  ring

theorem det2_skew (P Q : ℤ × ℤ) : det2 P Q = -det2 Q P := by
  unfold det2
  ring

/-- Homogeneous evaluation of the first Bézout binary form. -/
def A1_eval (d : ℕ) (Pstar _P1 P2 : ℤ × ℤ) (u1 w1 : ℤ) (Q : ℤ × ℤ) : ℤ :=
  det2 Pstar Q * det2 P2 Q * (u1 * Q.1 + w1 * Q.2) ^ (d - 3)

/-- Homogeneous evaluation of the second Bézout binary form. -/
def A2_eval (d : ℕ) (Pstar P1 _P2 : ℤ × ℤ) (u2 w2 : ℤ) (Q : ℤ × ℤ) : ℤ :=
  det2 Pstar Q * det2 P1 Q * (u2 * Q.1 + w2 * Q.2) ^ (d - 3)

theorem A1_vanishes_at_star (d : ℕ) (Pstar P1 P2 : ℤ × ℤ) (u1 w1 : ℤ) :
    A1_eval d Pstar P1 P2 u1 w1 Pstar = 0 := by
  unfold A1_eval
  rw [det2_self]
  ring

theorem A2_vanishes_at_star (d : ℕ) (Pstar P1 P2 : ℤ × ℤ) (u2 w2 : ℤ) :
    A2_eval d Pstar P1 P2 u2 w2 Pstar = 0 := by
  unfold A2_eval
  rw [det2_self]
  ring

theorem A1_diag_evals (d : ℕ) (_h : 3 ≤ d) (Pstar P1 P2 : ℤ × ℤ)
    (u1 w1 : ℤ) (hu1 : u1 * P1.1 + w1 * P1.2 = 1) :
    A1_eval d Pstar P1 P2 u1 w1 P1 = det2 Pstar P1 * det2 P2 P1 ∧
    A1_eval d Pstar P1 P2 u1 w1 P2 = 0 := by
  constructor
  · unfold A1_eval
    rw [hu1, one_pow]
    ring
  · unfold A1_eval
    rw [det2_self]
    ring

theorem A2_diag_evals (d : ℕ) (_h : 3 ≤ d) (Pstar P1 P2 : ℤ × ℤ)
    (u2 w2 : ℤ) (hu2 : u2 * P2.1 + w2 * P2.2 = 1) :
    A2_eval d Pstar P1 P2 u2 w2 P1 = 0 ∧
    A2_eval d Pstar P1 P2 u2 w2 P2 = det2 Pstar P2 * det2 P1 P2 := by
  constructor
  · unfold A2_eval
    rw [det2_self]
    ring
  · unfold A2_eval
    rw [hu2, one_pow]
    ring

/-- Rectangular sublattice containment: for every `(k1, k2)`, the combination
`c1 * A1 + c2 * A2` with `c1 = -k1`, `c2 = k2` vanishes at `Pstar` and has
evaluation pair `(k1 * (det2 Pstar P1 * det2 P1 P2), k2 * (det2 Pstar P2 * det2 P1 P2))`
at `(P1, P2)`. -/
theorem rect_sublattice_mem (d : ℕ) (h : 3 ≤ d) (Pstar P1 P2 : ℤ × ℤ)
    (u1 w1 u2 w2 : ℤ)
    (hu1 : u1 * P1.1 + w1 * P1.2 = 1)
    (hu2 : u2 * P2.1 + w2 * P2.2 = 1)
    (k1 k2 : ℤ) :
    let c1 : ℤ := -k1
    let c2 : ℤ := k2
    let F : ℤ × ℤ → ℤ := fun Q =>
      c1 * A1_eval d Pstar P1 P2 u1 w1 Q + c2 * A2_eval d Pstar P1 P2 u2 w2 Q
    F Pstar = 0 ∧
    F P1 = k1 * (det2 Pstar P1 * det2 P1 P2) ∧
    F P2 = k2 * (det2 Pstar P2 * det2 P1 P2) := by
  intro c1 c2 F
  have h1 := A1_diag_evals d h Pstar P1 P2 u1 w1 hu1
  have h2 := A2_diag_evals d h Pstar P1 P2 u2 w2 hu2
  have hs1 := A1_vanishes_at_star d Pstar P1 P2 u1 w1
  have hs2 := A2_vanishes_at_star d Pstar P1 P2 u2 w2
  have hskew : det2 P2 P1 = -det2 P1 P2 := det2_skew P2 P1
  refine ⟨?_, ?_, ?_⟩
  · simp only [F, hs1, hs2]
    ring
  · simp only [F, h1.1, h2.1, hskew, c1]
    ring
  · simp only [F, h1.2, h2.2, c2]
    ring

/-- Veronese vector coordinate. -/
def veronese (d : ℕ) (a b : ℤ) (j : Fin (d + 1)) : ℝ :=
  (a : ℝ) ^ (j : ℕ) * (b : ℝ) ^ (d - (j : ℕ))

theorem veronese_adj_relation (d : ℕ) (a b : ℤ) (j : Fin d) :
    (a : ℝ) * veronese d a b j.castSucc - (b : ℝ) * veronese d a b j.succ = 0 := by
  unfold veronese
  have _hj : (j : ℕ) < d := j.isLt
  have hcast : ((j.castSucc : Fin (d + 1)) : ℕ) = (j : ℕ) := rfl
  have hsucc : ((j.succ : Fin (d + 1)) : ℕ) = (j : ℕ) + 1 := rfl
  rw [hcast, hsucc]
  have hd : d - (j : ℕ) = (d - ((j : ℕ) + 1)) + 1 := by omega
  rw [hd, pow_succ, pow_succ]
  ring

theorem orth_proj_adj_int (a b m0 m1 : ℤ) (v0 v1 lam : ℝ)
    (horth : (b : ℝ) * v0 - (a : ℝ) * v1 = 0)
    (hne : b * m0 - a * m1 ≠ 0) :
    ∀ w0 w1 : ℝ, w0 = (m0 : ℝ) - lam * v0 → w1 = (m1 : ℝ) - lam * v1 →
      |(b : ℝ) * w0 - (a : ℝ) * w1| ≥ 1 := by
  intro w0 w1 hw0 hw1
  have hcalc : (b : ℝ) * w0 - (a : ℝ) * w1 = ((b * m0 - a * m1 : ℤ) : ℝ) := by
    rw [hw0, hw1]
    push_cast
    have : (b : ℝ) * ((m0 : ℝ) - lam * v0) - (a : ℝ) * ((m1 : ℝ) - lam * v1)
        = ((b : ℝ) * (m0 : ℝ) - (a : ℝ) * (m1 : ℝ)) - lam * ((b : ℝ) * v0 - (a : ℝ) * v1) := by
      ring
    rw [this, horth]
    ring
  rw [hcalc]
  have h1 : (1 : ℤ) ≤ |(b * m0 - a * m1 : ℤ)| := Int.one_le_abs hne
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|(b * m0 - a * m1 : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
  simpa [Int.cast_abs] using h2

theorem dual_lattice_pair_norm_lower (a b m0 m1 : ℤ) (v0 v1 lam : ℝ)
    (horth : (b : ℝ) * v0 - (a : ℝ) * v1 = 0)
    (_hnorm : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 > 0)
    (hne : b * m0 - a * m1 ≠ 0) :
    ∀ w0 w1 : ℝ, w0 = (m0 : ℝ) - lam * v0 → w1 = (m1 : ℝ) - lam * v1 →
      ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (w0 ^ 2 + w1 ^ 2) ≥ 1 := by
  intro w0 w1 hw0 hw1
  have horth_int : |(b : ℝ) * w0 - (a : ℝ) * w1| ≥ 1 :=
    orth_proj_adj_int a b m0 m1 v0 v1 lam horth hne w0 w1 hw0 hw1
  have hcs : ((b : ℝ) * w0 - (a : ℝ) * w1) ^ 2 ≤
      ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (w0 ^ 2 + w1 ^ 2) := by
    nlinarith [sq_nonneg ((a : ℝ) * w0 + (b : ℝ) * w1)]
  have hsq : (1 : ℝ) ≤ ((b : ℝ) * w0 - (a : ℝ) * w1) ^ 2 := by
    have habs_sq := sq_abs ((b : ℝ) * w0 - (a : ℝ) * w1)
    nlinarith [abs_nonneg ((b : ℝ) * w0 - (a : ℝ) * w1), horth_int, habs_sq]
  linarith

theorem dual_lattice_norm_bound_V (a b m0 m1 : ℤ) (v0 v1 lam V : ℝ)
    (horth : (b : ℝ) * v0 - (a : ℝ) * v1 = 0)
    (hne : b * m0 - a * m1 ≠ 0)
    (hV : V > 0)
    (ha : |(a : ℝ)| ≤ V) (hb : |(b : ℝ)| ≤ V) :
    ∀ w0 w1 : ℝ, w0 = (m0 : ℝ) - lam * v0 → w1 = (m1 : ℝ) - lam * v1 →
      w0 ^ 2 + w1 ^ 2 ≥ 1 / (2 * V ^ 2) := by
  intro w0 w1 hw0 hw1
  have hnorm : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 > 0 := by
    by_contra hnonpos
    have hnonpos' : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ 0 := le_of_not_gt hnonpos
    have hnn : 0 ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by positivity
    have hzero : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = 0 := le_antisymm hnonpos' hnn
    have ha0 : (a : ℝ) = 0 := by nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
    have hb0 : (b : ℝ) = 0 := by nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ)]
    have ha0' : a = 0 := by exact_mod_cast ha0
    have hb0' : b = 0 := by exact_mod_cast hb0
    apply hne
    rw [ha0', hb0']
    ring
  have hlow := dual_lattice_pair_norm_lower a b m0 m1 v0 v1 lam horth hnorm hne w0 w1 hw0 hw1
  have hle : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ 2 * V ^ 2 := by
    have ha2 : (a : ℝ) ^ 2 ≤ V ^ 2 := by
      have := sq_abs (a : ℝ)
      nlinarith [abs_nonneg (a : ℝ), ha]
    have hb2 : (b : ℝ) ^ 2 ≤ V ^ 2 := by
      have := sq_abs (b : ℝ)
      nlinarith [abs_nonneg (b : ℝ), hb]
    linarith
  have hpos2 : 0 < 2 * V ^ 2 := by positivity
  have hnn : 0 ≤ w0 ^ 2 + w1 ^ 2 := by positivity
  have hmul : ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * (w0 ^ 2 + w1 ^ 2) ≤ (2 * V ^ 2) * (w0 ^ 2 + w1 ^ 2) :=
    mul_le_mul_of_nonneg_right hle hnn
  have hfinal : 1 ≤ (2 * V ^ 2) * (w0 ^ 2 + w1 ^ 2) := le_trans hlow hmul
  rw [ge_iff_le, div_le_iff₀ hpos2]
  linarith

end BezoutSublatticeEquidist

#print axioms BezoutSublatticeEquidist.det2_self
#print axioms BezoutSublatticeEquidist.det2_skew
#print axioms BezoutSublatticeEquidist.A1_vanishes_at_star
#print axioms BezoutSublatticeEquidist.A2_vanishes_at_star
#print axioms BezoutSublatticeEquidist.A1_diag_evals
#print axioms BezoutSublatticeEquidist.A2_diag_evals
#print axioms BezoutSublatticeEquidist.rect_sublattice_mem
#print axioms BezoutSublatticeEquidist.veronese_adj_relation
#print axioms BezoutSublatticeEquidist.orth_proj_adj_int
#print axioms BezoutSublatticeEquidist.dual_lattice_pair_norm_lower
#print axioms BezoutSublatticeEquidist.dual_lattice_norm_bound_V
