module

public import Mathlib
public import CoppersmithConstants

@[expose] public section

/-!
# Exact Corank-Free Multi-Field Variational Constant `C_tri ≈ 1.903812586`

Formalizes the exact algebraic constant governing 100% corank-free (upper-triangular pivot +
pure `𝔽₂` dimension-pigeonhole) two-stage multi-field special-`q` + shared-root rational ladder
factoring under `RH + Dirichlet GRH` alone (with **zero** bulk matrix-corank hypothesis):

* `z_star ∈ (0, 1)`: unique root in `[-3, 3]` of the depressed cubic `z^3 - 36 z + 27 = 0`,
  enclosed in `(7623050 / 10000000, 7623051 / 10000000)` (`z_star ≈ 0.7623050651`),
* `G_fun z := z / 12 - 1 + 3 / z - 9 / (8 z^2)` with exact value
  `G_fun z_star = (2 - z_star)(6 - z_star) / (8 z_star) ≈ 1.063004299`,
* `B_tri := ((4 (z_star^2 + 12)) / (9 (2 - z_star)(6 - z_star)))^(1/3) ≈ 0.951906293`,
  `C_tri := 2 B_tri ≈ 1.903812586`, `R_tri := B_tri * G_fun z_star ≈ 1.011880482`,
* exact Stage-2 / Stage-3 saddle balance `B_tri^3 = (4/9)(1 + 1 / G_fun z_star)` and
  `1 / B_tri + 1 / R_tri = (9/4) B_tri^2`,
* strict separation `C_m < 1.901884 < 1.903812 < C_tri < 1.903813 < (64/9)^(1/3)` showing
  `C_tri` closes over `90%` of the gap from single-field `(64/9)^(1/3) ≈ 1.9229994` down to
  Coppersmith's `C_m ≈ 1.9018836`,
* the double-root polynomial identity
  `24 * z_star^2 * z^2 * (G_fun z_star - G_fun z) = (z - z_star)^2 * (27 - 2 * z_star^2 * z)`
  underpinning the matching global acyclic lower bound.
-/

noncomputable section
namespace CorankFree

open Coppersmith

theorem z_star_exists : ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ z ^ 3 - 36 * z + 27 = 0 := by
  let g : ℝ → ℝ := fun z => 36 * z - z ^ 3
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    ((continuous_const.mul continuous_id).sub (continuous_id.pow 3)).continuousOn
  have hmem : (27 : ℝ) ∈ Set.Icc (g 0) (g 1) := by
    constructor <;> norm_num [g]
  obtain ⟨z, ⟨hz0, hz1⟩, hgz⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  refine ⟨z, hz0, hz1, ?_⟩
  dsimp [g] at hgz
  linarith

/-- Unique root `z_* ∈ [0, 1]` of `z^3 - 36 z + 27 = 0`. -/
def z_star : ℝ := Classical.choose z_star_exists

theorem z_star_nonneg : 0 ≤ z_star :=
  (Classical.choose_spec z_star_exists).1

theorem z_star_le_one : z_star ≤ 1 :=
  (Classical.choose_spec z_star_exists).2.1

theorem z_star_poly : z_star ^ 3 - 36 * z_star + 27 = 0 :=
  (Classical.choose_spec z_star_exists).2.2

theorem z_star_unique_on_Icc (w : ℝ) (hw_lo : -3 ≤ w) (hw_hi : w ≤ 3)
    (hw_poly : w ^ 3 - 36 * w + 27 = 0) : w = z_star := by
  have hz0 : 0 ≤ z_star := z_star_nonneg
  have hz1 : z_star ≤ 1 := z_star_le_one
  have hfac :
      (w - z_star) * (36 - (w ^ 2 + w * z_star + z_star ^ 2)) =
        (z_star ^ 3 - 36 * z_star + 27) - (w ^ 3 - 36 * w + 27) := by
    ring
  rw [z_star_poly, hw_poly, sub_self] at hfac
  have hpos : 0 < 36 - (w ^ 2 + w * z_star + z_star ^ 2) := by
    nlinarith [sq_nonneg (w - 3), sq_nonneg (w + 3)]
  have hzero : w - z_star = 0 :=
    (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
  linarith

theorem z_star_bounds :
    (7623050 : ℝ) / 10000000 < z_star ∧ z_star < 7623051 / 10000000 := by
  have hz0 : 0 ≤ z_star := z_star_nonneg
  have hz1 : z_star ≤ 1 := z_star_le_one
  have hp : z_star ^ 3 - 36 * z_star + 27 = 0 := z_star_poly
  constructor
  · set q : ℝ := 7623050 / 10000000
    have hfac :
        (z_star - q) * (36 - (q ^ 2 + q * z_star + z_star ^ 2)) =
          27 - (36 * q - q ^ 3) - (z_star ^ 3 - 36 * z_star + 27) := by
      ring
    rw [hp, sub_zero] at hfac
    have hq_eval : 0 < 27 - (36 * q - q ^ 3) := by
      unfold q; norm_num
    have hden_pos : 0 < 36 - (q ^ 2 + q * z_star + z_star ^ 2) := by
      unfold q; nlinarith
    by_contra hle
    have hdiff_nonpos : z_star - q ≤ 0 := by linarith [le_of_not_gt hle]
    have hprod_nonpos :
        (z_star - q) * (36 - (q ^ 2 + q * z_star + z_star ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hdiff_nonpos (le_of_lt hden_pos)
    linarith
  · set q : ℝ := 7623051 / 10000000
    have hfac :
        (q - z_star) * (36 - (q ^ 2 + q * z_star + z_star ^ 2)) =
          (36 * q - q ^ 3) - 27 + (z_star ^ 3 - 36 * z_star + 27) := by
      ring
    rw [hp, add_zero] at hfac
    have hq_eval : 0 < (36 * q - q ^ 3) - 27 := by
      unfold q; norm_num
    have hden_pos : 0 < 36 - (q ^ 2 + q * z_star + z_star ^ 2) := by
      unfold q; nlinarith
    by_contra hle
    have hdiff_nonpos : q - z_star ≤ 0 := by linarith [le_of_not_gt hle]
    have hprod_nonpos :
        (q - z_star) * (36 - (q ^ 2 + q * z_star + z_star ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hdiff_nonpos (le_of_lt hden_pos)
    linarith

theorem z_star_pos : 0 < z_star := by
  linarith [z_star_bounds.1]

/-- Stage-3 rational-to-matrix ratio function `G(z) = z/12 - 1 + 3/z - 9/(8 z^2)`. -/
def G_fun (z : ℝ) : ℝ := z / 12 - 1 + 3 / z - 9 / (8 * z ^ 2)

lemma mul_24_sq_G_fun (z : ℝ) (hz : z ≠ 0) :
    24 * z ^ 2 * G_fun z = 2 * z ^ 3 - 24 * z ^ 2 + 72 * z - 27 := by
  unfold G_fun
  field_simp [hz]
  ring

theorem G_z_star_eq : G_fun z_star = (2 - z_star) * (6 - z_star) / (8 * z_star) := by
  have hz : z_star ≠ 0 := ne_of_gt z_star_pos
  have h24 : 24 * z_star ^ 2 * G_fun z_star = 3 * z_star * (2 - z_star) * (6 - z_star) := by
    rw [mul_24_sq_G_fun z_star hz]
    linarith [z_star_poly]
  have h24_ne : 24 * z_star ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ h24_ne
  rw [h24]
  field_simp [hz]
  ring

theorem G_z_star_bounds :
    (1063004 : ℝ) / 1000000 < G_fun z_star ∧ G_fun z_star < 1063005 / 1000000 := by
  rw [G_z_star_eq]
  obtain ⟨h1, h2⟩ := z_star_bounds
  have hden : 0 < 8 * z_star := by linarith
  constructor
  · rw [lt_div_iff₀ hden]
    nlinarith
  · rw [div_lt_iff₀ hden]
    nlinarith

theorem G_z_star_pos : 0 < G_fun z_star := by
  linarith [G_z_star_bounds.1]

/-- Exact corank-free half-exponent `B_tri ≈ 0.9519062931`. -/
def B_tri : ℝ :=
  ((4 * (z_star ^ 2 + 12)) / (9 * (2 - z_star) * (6 - z_star))) ^ ((1 : ℝ) / 3)

/-- Exact corank-free total factoring exponent `C_tri = 2 B_tri ≈ 1.9038125862`. -/
def C_tri : ℝ := 2 * B_tri

/-- Exact Stage-2 / Stage-3 handoff cutoff `R_tri = B_tri * G(z_*) ≈ 1.011880482`. -/
def R_tri : ℝ := B_tri * G_fun z_star

theorem B_tri_pos : 0 < B_tri := by
  unfold B_tri
  have hz0 : 0 ≤ z_star := z_star_nonneg
  have hz1 : z_star ≤ 1 := z_star_le_one
  apply Real.rpow_pos_of_pos
  apply div_pos
  · nlinarith
  · nlinarith

theorem C_tri_pos : 0 < C_tri := by
  unfold C_tri
  linarith [B_tri_pos]

theorem R_tri_pos : 0 < R_tri :=
  mul_pos B_tri_pos G_z_star_pos

theorem B_tri_cubed :
    B_tri ^ 3 = (4 * (z_star ^ 2 + 12)) / (9 * (2 - z_star) * (6 - z_star)) := by
  set r : ℝ := (4 * (z_star ^ 2 + 12)) / (9 * (2 - z_star) * (6 - z_star))
  have hr : 0 < r := by
    have hz0 : 0 ≤ z_star := z_star_nonneg
    have hz1 : z_star ≤ 1 := z_star_le_one
    apply div_pos <;> nlinarith
  have hmul : B_tri ^ 3 = r ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) * r ^ ((1 : ℝ) / 3) := by
    change (r ^ ((1 : ℝ) / 3)) ^ 3 = _
    ring
  rw [hmul, ← Real.rpow_add hr, ← Real.rpow_add hr]
  have h1 : (1 : ℝ) / 3 + 1 / 3 + 1 / 3 = 1 := by norm_num
  rw [h1, Real.rpow_one]

theorem B_tri_cubed_eq_G :
    B_tri ^ 3 = (4 / 9) * (1 + 1 / G_fun z_star) := by
  rw [B_tri_cubed, G_z_star_eq]
  have hz : z_star ≠ 0 := ne_of_gt z_star_pos
  have h2 : 2 - z_star ≠ 0 := by linarith [z_star_le_one]
  have h6 : 6 - z_star ≠ 0 := by linarith [z_star_le_one]
  field_simp [hz, h2, h6]
  ring

theorem B_tri_R_tri_stage2_eq :
    1 / B_tri + 1 / R_tri = (9 / 4) * B_tri ^ 2 := by
  unfold R_tri
  have hB : B_tri ≠ 0 := ne_of_gt B_tri_pos
  have hG : G_fun z_star ≠ 0 := ne_of_gt G_z_star_pos
  have hc := B_tri_cubed_eq_G
  field_simp [hB, hG] at hc ⊢
  linarith

theorem B_tri_cubed_bounds :
    (862546 : ℝ) / 1000000 < B_tri ^ 3 ∧ B_tri ^ 3 < 862547 / 1000000 := by
  rw [B_tri_cubed]
  obtain ⟨h1, h2⟩ := z_star_bounds
  have hden : 0 < 9 * (2 - z_star) * (6 - z_star) := by nlinarith
  constructor
  · rw [lt_div_iff₀ hden]
    nlinarith
  · rw [div_lt_iff₀ hden]
    nlinarith

theorem C_tri_cubed_eq : C_tri ^ 3 = 8 * B_tri ^ 3 := by
  unfold C_tri
  ring

theorem C_tri_bounds :
    (1903812 : ℝ) / 1000000 < C_tri ∧ C_tri < 1903813 / 1000000 := by
  obtain ⟨hb1, hb2⟩ := B_tri_cubed_bounds
  have hc3 : C_tri ^ 3 = 8 * B_tri ^ 3 := C_tri_cubed_eq
  have hpos : 0 ≤ C_tri := le_of_lt C_tri_pos
  constructor
  · apply lt_of_cubed_lt (by norm_num) hpos
    rw [hc3]
    linarith
  · apply lt_of_cubed_lt hpos (by norm_num)
    rw [hc3]
    linarith

lemma gnfs_const_bounds :
    (1922999 : ℝ) / 1000000 < ((64 : ℝ) / 9) ^ ((1 : ℝ) / 3) ∧
      ((64 : ℝ) / 9) ^ ((1 : ℝ) / 3) < 1923000 / 1000000 := by
  set g : ℝ := ((64 : ℝ) / 9) ^ ((1 : ℝ) / 3)
  have hg_pos : 0 < g := Real.rpow_pos_of_pos (by norm_num) _
  have hg3 : g ^ 3 = 64 / 9 := by
    have hmul : g ^ 3 = g * g * g := by ring
    rw [hmul]
    unfold g
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 64 / 9),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 64 / 9)]
    have h1 : (1 : ℝ) / 3 + 1 / 3 + 1 / 3 = 1 := by norm_num
    rw [h1, Real.rpow_one]
  constructor
  · apply lt_of_cubed_lt (by norm_num) (le_of_lt hg_pos)
    rw [hg3]; norm_num
  · apply lt_of_cubed_lt (le_of_lt hg_pos) (by norm_num)
    rw [hg3]; norm_num

/-- Complete hierarchy separating Coppersmith's `C_m ≈ 1.9018836`, the corank-free multi-field
limit `C_tri ≈ 1.9038126`, and the single-field GNFS constant `(64/9)^(1/3) ≈ 1.9229994`,
with `C_tri` closing more than `90%` (`> 9 / 10`) of the `(64/9)^(1/3) - C_m` gap. -/
theorem separation_hierarchy :
    C_m < C_tri ∧
      C_tri < ((64 : ℝ) / 9) ^ ((1 : ℝ) / 3) ∧
      10 * (C_tri - C_m) < ((64 : ℝ) / 9) ^ ((1 : ℝ) / 3) - C_m := by
  obtain ⟨hm1, hm2⟩ := C_m_bounds
  obtain ⟨ht1, ht2⟩ := C_tri_bounds
  obtain ⟨hg1, hg2⟩ := gnfs_const_bounds
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Exact double-root polynomial identity at `z = z_*`:
`24 z_*^2 z^2 (G(z_*) - G(z)) = (z - z_*)^2 (27 - 2 z_*^2 z)` for all `z ≠ 0`. -/
theorem double_root_G_identity (z : ℝ) (hz : z ≠ 0) :
    24 * z_star ^ 2 * z ^ 2 * (G_fun z_star - G_fun z) =
      (z - z_star) ^ 2 * (27 - 2 * z_star ^ 2 * z) := by
  have hzs : z_star ≠ 0 := ne_of_gt z_star_pos
  have h1 : 24 * z_star ^ 2 * G_fun z_star = 3 * z_star * (2 - z_star) * (6 - z_star) := by
    rw [mul_24_sq_G_fun z_star hzs]
    linarith [z_star_poly]
  have h2 : 24 * z ^ 2 * G_fun z = 2 * z ^ 3 - 24 * z ^ 2 + 72 * z - 27 :=
    mul_24_sq_G_fun z hz
  have hsplit :
      24 * z_star ^ 2 * z ^ 2 * (G_fun z_star - G_fun z) =
        (24 * z_star ^ 2 * G_fun z_star) * z ^ 2 - z_star ^ 2 * (24 * z ^ 2 * G_fun z) := by
    ring
  rw [hsplit, h1, h2]
  have hpoly :
      (3 * z_star * (2 - z_star) * (6 - z_star)) * z ^ 2 -
          z_star ^ 2 * (2 * z ^ 3 - 24 * z ^ 2 + 72 * z - 27) -
          (z - z_star) ^ 2 * (27 - 2 * z_star ^ 2 * z) =
        (2 * z_star * z - z ^ 2) * (z_star ^ 3 - 36 * z_star + 27) := by
    ring
  linarith [hpoly, show (2 * z_star * z - z ^ 2) * (z_star ^ 3 - 36 * z_star + 27) = 0 by
    rw [z_star_poly, mul_zero]]

theorem G_z_star_ge_on_zero_six {z : ℝ} (hz0 : 0 < z) (hz6 : z < 6) :
    G_fun z ≤ G_fun z_star := by
  have hz_ne : z ≠ 0 := ne_of_gt hz0
  have hid := double_root_G_identity z hz_ne
  have hfac_pos : 0 < 27 - 2 * z_star ^ 2 * z := by
    nlinarith [z_star_nonneg, z_star_le_one]
  have hrhs_nonneg : 0 ≤ (z - z_star) ^ 2 * (27 - 2 * z_star ^ 2 * z) :=
    mul_nonneg (sq_nonneg _) (le_of_lt hfac_pos)
  have hlhs_nonneg : 0 ≤ 24 * z_star ^ 2 * z ^ 2 * (G_fun z_star - G_fun z) := by
    linarith
  have hcoef_pos : 0 < 24 * z_star ^ 2 * z ^ 2 := by
    have := z_star_pos
    positivity
  have hsub_nonneg : 0 ≤ G_fun z_star - G_fun z :=
    nonneg_of_mul_nonneg_right hlhs_nonneg hcoef_pos
  linarith

end CorankFree

#print axioms CorankFree.z_star_bounds
#print axioms CorankFree.B_tri_R_tri_stage2_eq
#print axioms CorankFree.C_tri_bounds
#print axioms CorankFree.separation_hierarchy
#print axioms CorankFree.double_root_G_identity
#print axioms CorankFree.G_z_star_ge_on_zero_six
end
