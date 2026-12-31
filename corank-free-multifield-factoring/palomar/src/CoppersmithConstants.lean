module

public import Mathlib

@[expose] public section

/-!
# Exact Coppersmith Multi-Field Constants, Balance Equations, and Global Optimality

Formalizes the algebraic constants of Coppersmith's shared-root multi-field pool
(`bank.tex` / `exports.tex` / Coppersmith 1993):
* `x_c = (√13 - 1) / 3` (`3 x_c^2 + 2 x_c - 4 = 0`),
* `C_m = ((92 + 26 √13) / 27)^(1/3) ≈ 1.901883612`,
* `b_copp = C_m / 2`, `a_copp = x_c * b_copp`, `eta_copp = b_copp - a_copp`,
  `kappa_u = √((1 + x_c) / b_copp)`,
* 6-digit rational interval enclosures separating `C_m` strictly below `(64/9)^(1/3)`,
* exact rational/algebraic smoothness balance identities `R_loss = 2 * eta_copp` and
  `A_loss = a_copp`, and
* global variational optimality and uniqueness of `(kappa_u, a_copp)` over all
  `(kappa > 0, a > 0)`.
-/

noncomputable section
namespace Coppersmith

def x_c : ℝ := (Real.sqrt 13 - 1) / 3

def C_m : ℝ := ((92 + 26 * Real.sqrt 13) / 27) ^ ((1 : ℝ) / 3)

def b_copp : ℝ := C_m / 2

def a_copp : ℝ := x_c * b_copp

def eta_copp : ℝ := b_copp - a_copp

def kappa_u : ℝ := Real.sqrt ((1 + x_c) / b_copp)

theorem sqrt13_sq : Real.sqrt 13 ^ 2 = 13 :=
  Real.sq_sqrt (by norm_num)

theorem sqrt13_bounds :
    (3605551 : ℝ) / 1000000 < Real.sqrt 13 ∧ Real.sqrt 13 < 3605552 / 1000000 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3605551 / 1000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3605552 / 1000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem x_c_poly : 3 * x_c ^ 2 + 2 * x_c - 4 = 0 := by
  have h : 3 * x_c ^ 2 + 2 * x_c - 4 = (Real.sqrt 13 ^ 2 - 13) / 3 := by
    unfold x_c
    ring
  rw [h, sqrt13_sq]
  norm_num

theorem x_c_bounds :
    (868517 : ℝ) / 1000000 < x_c ∧ x_c < 868518 / 1000000 := by
  unfold x_c
  obtain ⟨h1, h2⟩ := sqrt13_bounds
  constructor <;> linarith

theorem x_c_pos : 0 < x_c := by
  linarith [x_c_bounds.1]

theorem x_c_lt_one : x_c < 1 := by
  linarith [x_c_bounds.2]

theorem C_m_pos : 0 < C_m := by
  unfold C_m
  apply Real.rpow_pos_of_pos
  positivity

theorem C_m_cubed : C_m ^ 3 = (92 + 26 * Real.sqrt 13) / 27 := by
  set r : ℝ := (92 + 26 * Real.sqrt 13) / 27
  have hr : 0 < r := by positivity
  have hmul : C_m ^ 3 = r ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) := by
    change (r ^ ((1 : ℝ) / 3)) ^ 3 = _
    ring
  rw [hmul, ← Real.rpow_add hr, ← Real.rpow_add hr]
  have h1 : (1 : ℝ) / 3 + 1 / 3 + 1 / 3 = 1 := by norm_num
  rw [h1, Real.rpow_one]

lemma lt_of_cubed_lt {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ^ 3 < v ^ 3) : u < v := by
  by_contra huv
  have hle : v ≤ u := le_of_not_gt huv
  have hdiff : 0 ≤ u ^ 3 - v ^ 3 := by
    have hfac : u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) := by ring
    rw [hfac]
    exact mul_nonneg (sub_nonneg.mpr hle) (by positivity)
  linarith

lemma nonneg_le_of_sq_le_sq {u v : ℝ} (hv : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) : u ≤ v := by
  by_contra huv
  have hlt : v < u := lt_of_not_ge huv
  have hu : 0 < u := lt_of_le_of_lt hv hlt
  have hdiff : 0 < u ^ 2 - v ^ 2 := by
    have hfac : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
    rw [hfac]
    exact mul_pos (sub_pos.mpr hlt) (by linarith)
  linarith

lemma pos_eq_of_sq_eq_sq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ^ 2 = v ^ 2) : u = v := by
  apply le_antisymm
  · exact nonneg_le_of_sq_le_sq hv (le_of_eq h)
  · exact nonneg_le_of_sq_le_sq hu (le_of_eq h.symm)

theorem C_m_bounds :
    (1901883 : ℝ) / 1000000 < C_m ∧ C_m < 1901884 / 1000000 := by
  obtain ⟨hs1, hs2⟩ := sqrt13_bounds
  have hc : C_m ^ 3 = (92 + 26 * Real.sqrt 13) / 27 := C_m_cubed
  have hpos : 0 ≤ C_m := le_of_lt C_m_pos
  constructor
  · apply lt_of_cubed_lt (by norm_num) hpos
    rw [hc]
    linarith
  · apply lt_of_cubed_lt hpos (by norm_num)
    rw [hc]
    linarith

theorem C_m_cubed_lt_gnfs : C_m ^ 3 < 64 / 9 := by
  obtain ⟨_, hs2⟩ := sqrt13_bounds
  rw [C_m_cubed]
  linarith

theorem C_m_lt_gnfs : C_m < ((64 : ℝ) / 9) ^ ((1 : ℝ) / 3) := by
  set g : ℝ := ((64 : ℝ) / 9) ^ ((1 : ℝ) / 3)
  have hg_pos : 0 < g := Real.rpow_pos_of_pos (by norm_num) _
  have hg3 : g ^ 3 = 64 / 9 := by
    have hmul : g ^ 3 = ((64 : ℝ) / 9) ^ ((1 : ℝ) / 3) *
        ((64 : ℝ) / 9) ^ ((1 : ℝ) / 3) * ((64 : ℝ) / 9) ^ ((1 : ℝ) / 3) := by
      change g ^ 3 = g * g * g
      ring
    rw [hmul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 64 / 9),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 64 / 9)]
    have h1 : (1 : ℝ) / 3 + 1 / 3 + 1 / 3 = 1 := by norm_num
    rw [h1, Real.rpow_one]
  apply lt_of_cubed_lt (le_of_lt C_m_pos) (le_of_lt hg_pos)
  rw [hg3]
  exact C_m_cubed_lt_gnfs

theorem b_copp_pos : 0 < b_copp := by
  unfold b_copp
  linarith [C_m_pos]

theorem b_copp_bounds :
    (1901883 : ℝ) / 2000000 < b_copp ∧ b_copp < 1901884 / 2000000 := by
  unfold b_copp
  obtain ⟨h1, h2⟩ := C_m_bounds
  constructor <;> linarith

theorem a_copp_pos : 0 < a_copp :=
  mul_pos x_c_pos b_copp_pos

theorem a_copp_bounds :
    (825908 : ℝ) / 1000000 < a_copp ∧ a_copp < 825911 / 1000000 := by
  unfold a_copp
  obtain ⟨hx1, hx2⟩ := x_c_bounds
  obtain ⟨hb1, hb2⟩ := b_copp_bounds
  constructor <;> nlinarith

theorem eta_copp_pos : 0 < eta_copp := by
  unfold eta_copp a_copp
  nlinarith [x_c_lt_one, b_copp_pos]

theorem eta_add_a : eta_copp + a_copp = b_copp := by
  unfold eta_copp
  ring

theorem kappa_u_pos : 0 < kappa_u := by
  unfold kappa_u
  apply Real.sqrt_pos.mpr
  exact div_pos (by linarith [x_c_pos]) b_copp_pos

theorem kappa_u_sq : kappa_u ^ 2 = (1 + x_c) / b_copp := by
  unfold kappa_u
  apply Real.sq_sqrt
  exact le_of_lt (div_pos (by linarith [x_c_pos]) b_copp_pos)

theorem kappa_u_bounds :
    (1401752 : ℝ) / 1000000 < kappa_u ∧ kappa_u < 1401755 / 1000000 := by
  obtain ⟨hx1, hx2⟩ := x_c_bounds
  obtain ⟨hb1, hb2⟩ := b_copp_bounds
  have hsq : kappa_u ^ 2 = (1 + x_c) / b_copp := kappa_u_sq
  have hkpos : 0 < kappa_u := kappa_u_pos
  constructor
  · have h1 : ((1401752 : ℝ) / 1000000) ^ 2 < kappa_u ^ 2 := by
      rw [hsq, lt_div_iff₀ b_copp_pos]
      nlinarith
    by_contra hge
    have hle : kappa_u ≤ 1401752 / 1000000 := le_of_not_gt hge
    have : kappa_u ^ 2 ≤ ((1401752 : ℝ) / 1000000) ^ 2 := by nlinarith
    linarith
  · have h2 : kappa_u ^ 2 < ((1401755 : ℝ) / 1000000) ^ 2 := by
      rw [hsq, div_lt_iff₀ b_copp_pos]
      nlinarith
    by_contra hge
    have hle : (1401755 : ℝ) / 1000000 ≤ kappa_u := le_of_not_gt hge
    have : ((1401755 : ℝ) / 1000000) ^ 2 ≤ kappa_u ^ 2 := by nlinarith
    linarith

theorem b_cubed_eq_linear : b_copp ^ 3 = (59 + 39 * x_c) / 108 := by
  have hb : b_copp ^ 3 = C_m ^ 3 / 8 := by
    unfold b_copp
    ring
  rw [hb, C_m_cubed]
  unfold x_c
  ring

theorem b_cubed_identity :
    9 * b_copp ^ 3 * x_c ^ 2 * (2 - x_c) ^ 2 = 4 * (1 + x_c) := by
  rw [b_cubed_eq_linear]
  have hpoly := x_c_poly
  have hfac :
      9 * ((59 + 39 * x_c) / 108) * x_c ^ 2 * (2 - x_c) ^ 2 - 4 * (1 + x_c) =
        ((13 * x_c ^ 3 - 41 * x_c ^ 2 + 18 * x_c + 12) / 12) *
          (3 * x_c ^ 2 + 2 * x_c - 4) := by
    ring
  linarith [show ((13 * x_c ^ 3 - 41 * x_c ^ 2 + 18 * x_c + 12) / 12) *
      (3 * x_c ^ 2 + 2 * x_c - 4) = 0 by rw [hpoly, mul_zero]]

theorem rational_loss_eq_two_eta :
    1 / (3 * kappa_u * b_copp) = 2 * eta_copp := by
  have hb := b_copp_pos
  have hk := kappa_u_pos
  have h1x : 0 < 1 - x_c := by linarith [x_c_lt_one]
  have hprod_pos : 0 < 6 * b_copp ^ 2 * (1 - x_c) * kappa_u :=
    mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hb)) h1x) hk
  have hprod_sq : (6 * b_copp ^ 2 * (1 - x_c) * kappa_u) ^ 2 = 1 ^ 2 := by
    have h1 : (6 * b_copp ^ 2 * (1 - x_c) * kappa_u) ^ 2 =
        4 * (9 * b_copp ^ 3) * (1 - x_c) ^ 2 * (b_copp * kappa_u ^ 2) := by ring
    have hbk : b_copp * kappa_u ^ 2 = 1 + x_c := by
      rw [kappa_u_sq]
      exact mul_div_cancel₀ _ (ne_of_gt hb)
    have hrel : 4 * (1 - x_c ^ 2) = x_c * (2 - x_c) := by
      linarith [x_c_poly]
    have h9 : (9 * b_copp ^ 3) * (x_c * (2 - x_c)) ^ 2 = 4 * (1 + x_c) := by
      linarith [show (9 * b_copp ^ 3) * (x_c * (2 - x_c)) ^ 2 =
        9 * b_copp ^ 3 * x_c ^ 2 * (2 - x_c) ^ 2 by ring, b_cubed_identity]
    have hne : 4 * (1 + x_c) ≠ 0 := by linarith [x_c_pos]
    rw [h1, hbk]
    apply mul_right_cancel₀ hne
    calc
      4 * (9 * b_copp ^ 3) * (1 - x_c) ^ 2 * (1 + x_c) * (4 * (1 + x_c))
          = (9 * b_copp ^ 3) * (4 * (1 - x_c ^ 2)) ^ 2 := by ring
      _ = (9 * b_copp ^ 3) * (x_c * (2 - x_c)) ^ 2 := by rw [hrel]
      _ = 1 ^ 2 * (4 * (1 + x_c)) := by linarith [h9]
  have hprod_eq_one : 6 * b_copp ^ 2 * (1 - x_c) * kappa_u = 1 :=
    pos_eq_of_sq_eq_sq (le_of_lt hprod_pos) (by norm_num) hprod_sq
  have hkb_ne : 3 * kappa_u * b_copp ≠ 0 := ne_of_gt (by positivity)
  rw [div_eq_iff hkb_ne]
  unfold eta_copp a_copp
  linarith [show 2 * (b_copp - x_c * b_copp) * (3 * kappa_u * b_copp) =
    6 * b_copp ^ 2 * (1 - x_c) * kappa_u by ring, hprod_eq_one]

theorem algebraic_loss_eq_a :
    (1 / kappa_u + kappa_u * b_copp) / (3 * a_copp) = a_copp := by
  have hk_ne : kappa_u ≠ 0 := ne_of_gt kappa_u_pos
  have hb_ne : b_copp ≠ 0 := ne_of_gt b_copp_pos
  have hx_ne : x_c ≠ 0 := ne_of_gt x_c_pos
  have hbk : kappa_u ^ 2 * b_copp = 1 + x_c := by
    rw [kappa_u_sq]
    exact div_mul_cancel₀ _ hb_ne
  have hnum : 1 / kappa_u + kappa_u * b_copp = (2 + x_c) / kappa_u := by
    field_simp [hk_ne]
    linarith [hbk]
  have hrl : 1 / (3 * kappa_u * b_copp) = 2 * b_copp * (1 - x_c) := by
    rw [rational_loss_eq_two_eta]
    unfold eta_copp a_copp
    ring
  have hrew : ((2 + x_c) / kappa_u) / (3 * a_copp) =
      ((2 + x_c) / x_c) * (1 / (3 * kappa_u * b_copp)) := by
    unfold a_copp
    field_simp [hk_ne, hx_ne, hb_ne]
  rw [hnum, hrew, hrl]
  unfold a_copp
  apply mul_right_cancel₀ hx_ne
  have hpoly_rel : 2 * (2 + x_c) * (1 - x_c) = x_c ^ 2 := by
    linarith [x_c_poly]
  calc
    (2 + x_c) / x_c * (2 * b_copp * (1 - x_c)) * x_c
        = b_copp * (2 * (2 + x_c) * (1 - x_c)) := by field_simp [hx_ne]
    _ = b_copp * x_c ^ 2 := by rw [hpoly_rel]
    _ = x_c * b_copp * x_c := by ring

/-- Excess smooth-relation exponent `2b - R_loss + (b - a) - A_loss - b`
for any positive degree/cutoff parameters `(kappa, a)` at rational half-width `b_copp`. -/
def bulk_margin (kappa a : ℝ) : ℝ :=
  2 * b_copp - a - 1 / (3 * kappa * b_copp) - (1 / kappa + kappa * b_copp) / (3 * a)

theorem bulk_margin_at_coppersmith : bulk_margin kappa_u a_copp = 0 := by
  unfold bulk_margin
  rw [rational_loss_eq_two_eta, algebraic_loss_eq_a]
  unfold eta_copp
  ring

lemma variational_poly_identity (y : ℝ) :
    x_c ^ 2 * (2 - x_c) ^ 2 * (y + 1) - (1 + x_c) * y ^ 2 * (2 - y) ^ 2 =
      (y - x_c) ^ 2 * ((2 - x_c) ^ 2 + (1 + x_c) * y * (4 - 2 * x_c - y)) := by
  have hfull :
      x_c ^ 2 * (2 - x_c) ^ 2 * (y + 1) - (1 + x_c) * y ^ 2 * (2 - y) ^ 2 =
        (y - x_c) ^ 2 * ((2 - x_c) ^ 2 + (1 + x_c) * y * (4 - 2 * x_c - y)) +
          y * (2 - x_c) * (y - x_c) * (3 * x_c ^ 2 + 2 * x_c - 4) := by
    ring
  rw [hfull, x_c_poly]
  ring

lemma variational_quotient_pos {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2) :
    0 < (2 - x_c) ^ 2 + (1 + x_c) * y * (4 - 2 * x_c - y) := by
  have h2x : 0 < (2 - x_c) ^ 2 := sq_pos_of_pos (by linarith [x_c_lt_one])
  have h1x : 0 < 1 + x_c := by linarith [x_c_pos]
  have h4 : 0 < 4 - 2 * x_c - y := by linarith [x_c_lt_one, hy2]
  exact add_pos h2x (mul_pos (mul_pos h1x hy0) h4)

lemma amgm_loss_step {kappa y : ℝ} (hk : 0 < kappa) (hy : 0 < y) :
    2 * Real.sqrt (y + 1) / (3 * Real.sqrt b_copp * y) ≤
      (y + 1 + kappa ^ 2 * b_copp) / (3 * kappa * b_copp * y) ∧
    (2 * Real.sqrt (y + 1) / (3 * Real.sqrt b_copp * y) =
      (y + 1 + kappa ^ 2 * b_copp) / (3 * kappa * b_copp * y) →
        kappa * Real.sqrt b_copp = Real.sqrt (y + 1)) := by
  have hb : 0 < b_copp := b_copp_pos
  have hsb : 0 < Real.sqrt b_copp := Real.sqrt_pos.mpr hb
  have hsb2 : Real.sqrt b_copp ^ 2 = b_copp := Real.sq_sqrt (le_of_lt hb)
  have hsy2 : Real.sqrt (y + 1) ^ 2 = y + 1 := Real.sq_sqrt (by linarith)
  have hdiff :
      (y + 1 + kappa ^ 2 * b_copp) - 2 * kappa * Real.sqrt b_copp * Real.sqrt (y + 1) =
        (kappa * Real.sqrt b_copp - Real.sqrt (y + 1)) ^ 2 := by
    calc
      (y + 1 + kappa ^ 2 * b_copp) - 2 * kappa * Real.sqrt b_copp * Real.sqrt (y + 1)
          = Real.sqrt (y + 1) ^ 2 + kappa ^ 2 * (Real.sqrt b_copp ^ 2) -
              2 * kappa * Real.sqrt b_copp * Real.sqrt (y + 1) := by rw [hsb2, hsy2]
      _ = (kappa * Real.sqrt b_copp - Real.sqrt (y + 1)) ^ 2 := by ring
  have hcross_id :
      (y + 1 + kappa ^ 2 * b_copp) * (3 * Real.sqrt b_copp * y) -
        2 * Real.sqrt (y + 1) * (3 * kappa * b_copp * y) =
        (3 * Real.sqrt b_copp * y) * (kappa * Real.sqrt b_copp - Real.sqrt (y + 1)) ^ 2 := by
    calc
      (y + 1 + kappa ^ 2 * b_copp) * (3 * Real.sqrt b_copp * y) -
          2 * Real.sqrt (y + 1) * (3 * kappa * b_copp * y)
          = (y + 1 + kappa ^ 2 * b_copp) * (3 * Real.sqrt b_copp * y) -
              2 * Real.sqrt (y + 1) * (3 * kappa * (Real.sqrt b_copp ^ 2) * y) := by rw [hsb2]
      _ = (3 * Real.sqrt b_copp * y) *
            ((y + 1 + kappa ^ 2 * b_copp) - 2 * kappa * Real.sqrt b_copp * Real.sqrt (y + 1)) := by
            ring
      _ = (3 * Real.sqrt b_copp * y) * (kappa * Real.sqrt b_copp - Real.sqrt (y + 1)) ^ 2 := by
            rw [hdiff]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnonneg : 0 ≤ (3 * Real.sqrt b_copp * y) *
        (kappa * Real.sqrt b_copp - Real.sqrt (y + 1)) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    linarith [hcross_id, hnonneg]
  · intro heq
    have hcross_eq := (div_eq_div_iff (by positivity) (by positivity)).mp heq
    have hzero :
        (3 * Real.sqrt b_copp * y) * (kappa * Real.sqrt b_copp - Real.sqrt (y + 1)) ^ 2 = 0 := by
      linarith [hcross_id, hcross_eq]
    have hfac_ne : (3 * Real.sqrt b_copp * y) ≠ 0 := ne_of_gt (by positivity)
    have hsq0 : (kappa * Real.sqrt b_copp - Real.sqrt (y + 1)) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hfac_ne
    have hsub0 : kappa * Real.sqrt b_copp - Real.sqrt (y + 1) = 0 := sq_eq_zero_iff.mp hsq0
    linarith

lemma poly_loss_step {y : ℝ} (hy0 : 0 < y) (hy2 : y < 2) :
    b_copp * (2 - y) ≤ 2 * Real.sqrt (y + 1) / (3 * Real.sqrt b_copp * y) ∧
    (b_copp * (2 - y) = 2 * Real.sqrt (y + 1) / (3 * Real.sqrt b_copp * y) → y = x_c) := by
  have hb : 0 < b_copp := b_copp_pos
  have hsb : 0 < Real.sqrt b_copp := Real.sqrt_pos.mpr hb
  have hsy : 0 < Real.sqrt (y + 1) := Real.sqrt_pos.mpr (by linarith)
  have hsb2 : Real.sqrt b_copp ^ 2 = b_copp := Real.sq_sqrt (le_of_lt hb)
  have hsy2 : Real.sqrt (y + 1) ^ 2 = y + 1 := Real.sq_sqrt (by linarith)
  have hq : 0 < (2 - x_c) ^ 2 + (1 + x_c) * y * (4 - 2 * x_c - y) :=
    variational_quotient_pos hy0 hy2
  have hxc_pos : 0 < x_c ^ 2 * (2 - x_c) ^ 2 :=
    mul_pos (sq_pos_of_pos x_c_pos) (sq_pos_of_pos (by linarith [x_c_lt_one]))
  have hsq_diff :
      ((2 * Real.sqrt (y + 1)) ^ 2 - (3 * b_copp * Real.sqrt b_copp * y * (2 - y)) ^ 2) *
        (x_c ^ 2 * (2 - x_c) ^ 2) =
        4 * (y - x_c) ^ 2 * ((2 - x_c) ^ 2 + (1 + x_c) * y * (4 - 2 * x_c - y)) := by
    have hlhs : (3 * b_copp * Real.sqrt b_copp * y * (2 - y)) ^ 2 =
        9 * b_copp ^ 3 * y ^ 2 * (2 - y) ^ 2 := by
      calc
        (3 * b_copp * Real.sqrt b_copp * y * (2 - y)) ^ 2
            = 9 * b_copp ^ 2 * (Real.sqrt b_copp ^ 2) * y ^ 2 * (2 - y) ^ 2 := by ring
        _ = 9 * b_copp ^ 3 * y ^ 2 * (2 - y) ^ 2 := by rw [hsb2]; ring
    have hrhs : (2 * Real.sqrt (y + 1)) ^ 2 = 4 * (y + 1) := by
      calc
        (2 * Real.sqrt (y + 1)) ^ 2 = 4 * (Real.sqrt (y + 1) ^ 2) := by ring
        _ = 4 * (y + 1) := by rw [hsy2]
    rw [hlhs, hrhs]
    calc
      (4 * (y + 1) - 9 * b_copp ^ 3 * y ^ 2 * (2 - y) ^ 2) * (x_c ^ 2 * (2 - x_c) ^ 2)
          = 4 * (x_c ^ 2 * (2 - x_c) ^ 2 * (y + 1)) -
              (9 * b_copp ^ 3 * x_c ^ 2 * (2 - x_c) ^ 2) * y ^ 2 * (2 - y) ^ 2 := by ring
      _ = 4 * (x_c ^ 2 * (2 - x_c) ^ 2 * (y + 1) - (1 + x_c) * y ^ 2 * (2 - y) ^ 2) := by
            rw [b_cubed_identity]; ring
      _ = 4 * (y - x_c) ^ 2 * ((2 - x_c) ^ 2 + (1 + x_c) * y * (4 - 2 * x_c - y)) := by
            rw [variational_poly_identity y]; ring
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have hnonneg_mul :
        0 ≤ ((2 * Real.sqrt (y + 1)) ^ 2 - (3 * b_copp * Real.sqrt b_copp * y * (2 - y)) ^ 2) *
          (x_c ^ 2 * (2 - x_c) ^ 2) := by
      rw [hsq_diff]
      exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_of_lt hq)
    have hsq_le :
        (3 * b_copp * Real.sqrt b_copp * y * (2 - y)) ^ 2 ≤ (2 * Real.sqrt (y + 1)) ^ 2 := by
      have := nonneg_of_mul_nonneg_left hnonneg_mul hxc_pos
      linarith
    have hle := nonneg_le_of_sq_le_sq (by positivity) hsq_le
    linarith [show b_copp * (2 - y) * (3 * Real.sqrt b_copp * y) =
      3 * b_copp * Real.sqrt b_copp * y * (2 - y) by ring, hle]
  · intro heq
    have hmul_eq : 3 * b_copp * Real.sqrt b_copp * y * (2 - y) = 2 * Real.sqrt (y + 1) := by
      have := (eq_div_iff (by positivity : (3 * Real.sqrt b_copp * y) ≠ 0)).mp heq
      linarith
    have hsq_eq :
        (2 * Real.sqrt (y + 1)) ^ 2 - (3 * b_copp * Real.sqrt b_copp * y * (2 - y)) ^ 2 = 0 := by
      rw [hmul_eq, sub_self]
    rw [hsq_eq, zero_mul] at hsq_diff
    have h4q_ne : 4 * ((2 - x_c) ^ 2 + (1 + x_c) * y * (4 - 2 * x_c - y)) ≠ 0 :=
      ne_of_gt (by positivity)
    have hprod0 :
        (y - x_c) ^ 2 * (4 * ((2 - x_c) ^ 2 + (1 + x_c) * y * (4 - 2 * x_c - y))) = 0 := by
      linarith [hsq_diff]
    have hsq0 : (y - x_c) ^ 2 = 0 := (mul_eq_zero.mp hprod0).resolve_right h4q_ne
    linarith [sq_eq_zero_iff.mp hsq0]

/-- Global variational optimality of the Coppersmith saddle point:
no positive choice of `(kappa, a)` can yield positive bulk margin at scan half-width `b_copp`. -/
theorem bulk_margin_nonpos (kappa a : ℝ) (hk : 0 < kappa) (ha : 0 < a) :
    bulk_margin kappa a ≤ 0 := by
  have hb : 0 < b_copp := b_copp_pos
  set y : ℝ := a / b_copp
  have hy_pos : 0 < y := div_pos ha hb
  have ha_eq : a = b_copp * y := by
    unfold y
    exact (mul_div_cancel₀ a (ne_of_gt hb)).symm
  have hrew : bulk_margin kappa a =
      b_copp * (2 - y) - (y + 1 + kappa ^ 2 * b_copp) / (3 * kappa * b_copp * y) := by
    unfold bulk_margin
    rw [ha_eq]
    field_simp [ne_of_gt hk, ne_of_gt hb, ne_of_gt hy_pos]
    ring
  rw [hrew]
  by_cases hy2 : 2 ≤ y
  · have h1 : b_copp * (2 - y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb) (by linarith)
    have h2 : 0 < (y + 1 + kappa ^ 2 * b_copp) / (3 * kappa * b_copp * y) := by positivity
    linarith
  · have hy_lt : y < 2 := lt_of_not_ge hy2
    have h1 := (amgm_loss_step hk hy_pos).1
    have h2 := (poly_loss_step hy_pos hy_lt).1
    linarith

/-- Uniqueness of the Coppersmith optimum over all `(kappa > 0, a > 0)`. -/
theorem bulk_margin_eq_zero_iff (kappa a : ℝ) (hk : 0 < kappa) (ha : 0 < a) :
    bulk_margin kappa a = 0 ↔ kappa = kappa_u ∧ a = a_copp := by
  constructor
  · intro hzero
    have hb : 0 < b_copp := b_copp_pos
    set y : ℝ := a / b_copp
    have hy_pos : 0 < y := div_pos ha hb
    have ha_eq : a = b_copp * y := by
      unfold y
      exact (mul_div_cancel₀ a (ne_of_gt hb)).symm
    have hrew : bulk_margin kappa a =
        b_copp * (2 - y) - (y + 1 + kappa ^ 2 * b_copp) / (3 * kappa * b_copp * y) := by
      unfold bulk_margin
      rw [ha_eq]
      field_simp [ne_of_gt hk, ne_of_gt hb, ne_of_gt hy_pos]
      ring
    have hy_lt : y < 2 := by
      by_contra hge
      have hle : 2 ≤ y := le_of_not_gt hge
      have h1 : b_copp * (2 - y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb) (by linarith)
      have h2 : 0 < (y + 1 + kappa ^ 2 * b_copp) / (3 * kappa * b_copp * y) := by positivity
      linarith [hzero, hrew]
    obtain ⟨h1, h1_eq⟩ := amgm_loss_step hk hy_pos
    obtain ⟨h2, h2_eq⟩ := poly_loss_step hy_pos hy_lt
    have hy_eq : y = x_c := h2_eq (by linarith [hzero, hrew, h1, h2])
    have hk_root : kappa * Real.sqrt b_copp = Real.sqrt (y + 1) :=
      h1_eq (by linarith [hzero, hrew, h1, h2])
    have ha_res : a = a_copp := by
      rw [ha_eq, hy_eq]
      unfold a_copp
      ring
    have hk_sq : kappa ^ 2 = kappa_u ^ 2 := by
      rw [kappa_u_sq, eq_div_iff (ne_of_gt hb), ← hy_eq]
      have hsb2 : Real.sqrt b_copp ^ 2 = b_copp := Real.sq_sqrt (le_of_lt hb)
      have hsy2 : Real.sqrt (y + 1) ^ 2 = y + 1 := Real.sq_sqrt (by linarith)
      calc
        kappa ^ 2 * b_copp = kappa ^ 2 * (Real.sqrt b_copp ^ 2) := by rw [hsb2]
        _ = (kappa * Real.sqrt b_copp) ^ 2 := by ring
        _ = Real.sqrt (y + 1) ^ 2 := by rw [hk_root]
        _ = 1 + y := by linarith [hsy2]
    exact ⟨pos_eq_of_sq_eq_sq (le_of_lt hk) (le_of_lt kappa_u_pos) hk_sq, ha_res⟩
  · rintro ⟨rfl, rfl⟩
    exact bulk_margin_at_coppersmith

end Coppersmith

#print axioms Coppersmith.C_m_bounds
#print axioms Coppersmith.C_m_lt_gnfs
#print axioms Coppersmith.rational_loss_eq_two_eta
#print axioms Coppersmith.algebraic_loss_eq_a
#print axioms Coppersmith.bulk_margin_at_coppersmith
#print axioms Coppersmith.bulk_margin_nonpos
#print axioms Coppersmith.bulk_margin_eq_zero_iff
end
