/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BezoutSublatticeEquidist
public import DiscreteGaussianPoisson
public import PaleyZygmundBoosting
public import BoundedMultiplicitySmooth
public import GaussianContent
public import LinearCoefficientFibre
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Coset.Basic
import all GaussianContent
import all LinearCoefficientFibre

@[expose] public section

/-! Finite lattice lifts, a two-dimensional Gaussian mesh estimate, and
the shell-rate minimization for Links 2 and 3. -/
namespace Link23BezoutGaussianGlue

open GaussianPair GaussianFibres GaussianSlice BezoutSublatticeEquidist

/-- Add the two diagonal Bézout directions to a feasible anchor evaluation. -/
theorem affine_rect_lift (d : ℕ) (hd : 3 ≤ d) (Pstar P1 P2 : ℤ × ℤ)
    (h1 : Int.gcd P1.1 P1.2 = 1) (h2 : Int.gcd P2.1 P2.2 = 1)
    (F : (ℤ × ℤ) → ℤ) (k1 k2 : ℤ) :
    ∃ u1 w1 u2 w2 : ℤ,
      let H := fun P => F P - k1 * A1_eval d Pstar P1 P2 u1 w1 P +
        k2 * A2_eval d Pstar P1 P2 u2 w2 P
      H Pstar = F Pstar ∧
      H P1 = F P1 + k1 * (det2 Pstar P1 * det2 P1 P2) ∧
      H P2 = F P2 + k2 * (det2 Pstar P2 * det2 P1 P2) := by
  have a := (Int.gcd_eq_gcd_ab P1.1 P1.2).symm
  have b := (Int.gcd_eq_gcd_ab P2.1 P2.2).symm
  rw [h1, Nat.cast_one, mul_comm P1.1, mul_comm P1.2] at a
  rw [h2, Nat.cast_one, mul_comm P2.1, mul_comm P2.2] at b
  refine ⟨Int.gcdA P1.1 P1.2, Int.gcdB P1.1 P1.2,
    Int.gcdA P2.1 P2.2, Int.gcdB P2.1 P2.2, ?_⟩
  have h := rect_sublattice_mem d hd Pstar P1 P2 _ _ _ _ a b k1 k2
  dsimp only at h ⊢
  obtain ⟨s, l, r⟩ := h
  constructor
  · linarith only [s]
  constructor
  · linarith only [l]
  · linarith only [r]

private noncomputable def lower (m : Mesh) : ℝ :=
  m.scale * (1 - thetaError m.scale)

private noncomputable def upper (m : Mesh) : ℝ :=
  m.scale * (1 + thetaError m.scale)

private theorem mesh_mass_bounds (m : Mesh) (center : ℝ) :
    lower m ≤ ∑' i, m.w center i ∧ (∑' i, m.w center i) ≤ upper m := by
  have h := abs_le.mp (progression m.width_pos m.step_pos m.origin center)
  change -thetaError m.scale ≤ (∑' i, m.w center i) / m.scale - 1 ∧
    (∑' i, m.w center i) / m.scale - 1 ≤ thetaError m.scale at h
  constructor
  · unfold lower
    rw [mul_comm, ← le_div_iff₀ m.scale_pos]
    linarith only [h.1]
  · unfold upper
    rw [mul_comm, ← div_le_iff₀ m.scale_pos]
    linarith only [h.2]

/-- A triangular rank-two Gaussian mesh has a two-sided mass estimate.
The inner center may vary arbitrarily with the row. The result preserves
the relative error of both one-dimensional Poisson estimates. -/
theorem triangular_mesh_mass (x y : Mesh) (cx : ℝ) (cy : ℤ → ℝ) :
    x.scale * (1 - thetaError x.scale) * (y.scale * (1 - thetaError y.scale)) ≤
        (∑' p, gridWeight x y cx cy p) ∧
      (∑' p, gridWeight x y cx cy p) ≤
        x.scale * (1 + thetaError x.scale) * (y.scale * (1 + thetaError y.scale)) := by
  change lower x * lower y ≤ _ ∧ _ ≤ upper x * upper y
  have flat : thetaError y.scale ≤ 1 / 2 := y.flat
  have hy0 : 0 ≤ lower y := mul_nonneg y.scale_pos.le (by linarith only [flat])
  have hy1 : 0 ≤ upper y := mul_nonneg y.scale_pos.le
    (by linarith only [thetaErrorNonneg y.scale_pos])
  have hs := gridSummable x y cx cy
  have rows := ((summable_prod_of_nonneg (f := gridWeight x y cx cy)
    (fun p => mul_nonneg (x.w_pos _ _).le (y.w_pos _ _).le)).1 hs).2
  rw [hs.tsum_prod]
  simp only [gridWeight, tsum_mul_left] at rows ⊢
  constructor
  · calc
      lower x * lower y ≤ (∑' i, x.w cx i) * lower y :=
        mul_le_mul_of_nonneg_right (mesh_mass_bounds x cx).1 hy0
      _ = ∑' i, x.w cx i * lower y := tsum_mul_right.symm
      _ ≤ _ := ((x.bounds cx).1.mul_right _).tsum_le_tsum
        (fun i => mul_le_mul_of_nonneg_left (mesh_mass_bounds y (cy i)).1 (x.w_pos _ _).le) rows
  · calc
      _ ≤ ∑' i, x.w cx i * upper y := rows.tsum_le_tsum
        (fun i => mul_le_mul_of_nonneg_left (mesh_mass_bounds y (cy i)).2 (x.w_pos _ _).le)
        ((x.bounds cx).1.mul_right _)
      _ = (∑' i, x.w cx i) * upper y := tsum_mul_right
      _ ≤ _ := mul_le_mul_of_nonneg_right (mesh_mass_bounds x cx).2 hy1

private noncomputable def residueMesh (m : Mesh) (q : ℕ) (r : ℤ)
    (hq : 0 < q) (hFlat : thetaError (m.scale / q) ≤ 1 / 2) : Mesh where
  width := m.width
  step := m.step * q
  origin := m.origin + m.step * r
  width_pos := m.width_pos
  step_pos := mul_pos m.step_pos (Nat.cast_pos.mpr hq)
  flat := by rwa [← div_div]

private theorem residue_mesh_weight (m : Mesh) (q : ℕ) (r : ℤ) (hq : 0 < q)
    (hFlat : thetaError (m.scale / q) ≤ 1 / 2) (c : ℝ) (i : ℤ) :
    (residueMesh m q r hq hFlat).w c i = m.w c (r + (q : ℤ) * i) := by
  have h : (m.origin + m.step * (r : ℝ)) + m.step * (q : ℝ) * (i : ℝ) - c =
      m.origin + m.step * ((r + (q : ℤ) * i : ℤ) : ℝ) - c := by
    push_cast
    ring
  simp only [Mesh.w, residueMesh, weight, pos]
  rw [h]

/-- Gaussian mass on a residue class of the two integer coordinates of a
triangular lattice chart. The coefficients qx and qy are the two steps of
the sublattice in this chart. -/
theorem triangular_residue_mass (x y : Mesh) (cx : ℝ) (cy : ℤ → ℝ)
    (qx qy : ℕ) (rx ry : ℤ) (hqx : 0 < qx) (hqy : 0 < qy)
    (hx : thetaError (x.scale / qx) ≤ 1 / 2) (hy : thetaError (y.scale / qy) ≤ 1 / 2) :
    let a := x.scale / qx
    let b := y.scale / qy
    let mass := ∑' i : ℤ × ℤ, gridWeight x y cx cy
      (rx + (qx : ℤ) * i.1, ry + (qy : ℤ) * i.2)
    a * (1 - thetaError a) * (b * (1 - thetaError b)) ≤ mass ∧
      mass ≤ a * (1 + thetaError a) * (b * (1 + thetaError b)) := by
  let X := residueMesh x qx rx hqx hx
  let Y := residueMesh y qy ry hqy hy
  have hX : X.scale = x.scale / qx := by simp only [X, Mesh.scale, residueMesh, div_div]
  have hY : Y.scale = y.scale / qy := by simp only [Y, Mesh.scale, residueMesh, div_div]
  have h := triangular_mesh_mass X Y cx (fun i => cy (rx + (qx : ℤ) * i))
  rw [hX, hY] at h
  have hGrid (i : ℤ × ℤ) :
      gridWeight X Y cx (fun k => cy (rx + (qx : ℤ) * k)) i =
        gridWeight x y cx cy (rx + (qx : ℤ) * i.1, ry + (qy : ℤ) * i.2) := by
    simp only [gridWeight, X, Y, residue_mesh_weight]
  simpa only [hGrid] using h

/-- Divide the residue-class mesh mass by the total mass. The central
ratio of the two mesh scales is 1/(qx*qy), with explicit Poisson errors. -/
theorem triangular_residue_probability (x y : Mesh) (cx : ℝ) (cy : ℤ → ℝ)
    (qx qy : ℕ) (rx ry : ℤ) (hqx : 0 < qx) (hqy : 0 < qy)
    (hx : thetaError (x.scale / qx) ≤ 1 / 2) (hy : thetaError (y.scale / qy) ≤ 1 / 2) :
    let ex := thetaError x.scale
    let ey := thetaError y.scale
    let erx := thetaError (x.scale / qx)
    let ery := thetaError (y.scale / qy)
    let q : ℝ := qx * qy
    let numerator := ∑' i : ℤ × ℤ, gridWeight x y cx cy
      (rx + (qx : ℤ) * i.1, ry + (qy : ℤ) * i.2)
    let denominator := ∑' i, gridWeight x y cx cy i
    (1 - erx) * (1 - ery) / (q * ((1 + ex) * (1 + ey))) ≤ numerator / denominator ∧
      numerator / denominator ≤ (1 + erx) * (1 + ery) / (q * ((1 - ex) * (1 - ey))) := by
  intro ex ey erx ery q numerator denominator
  have hNum := triangular_residue_mass x y cx cy qx qy rx ry hqx hqy hx hy
  have hDen := triangular_mesh_mass x y cx cy
  let NL := (x.scale / qx) * (1 - erx) * ((y.scale / qy) * (1 - ery))
  let NU := (x.scale / qx) * (1 + erx) * ((y.scale / qy) * (1 + ery))
  let DL := x.scale * (1 - ex) * (y.scale * (1 - ey))
  let DU := x.scale * (1 + ex) * (y.scale * (1 + ey))
  have hNL : 0 ≤ NL := by
    dsimp only [NL]
    have hxr : 0 ≤ 1 - erx := by change 0 ≤ 1 - thetaError (x.scale / qx); linarith only [hx]
    have hyr : 0 ≤ 1 - ery := by change 0 ≤ 1 - thetaError (y.scale / qy); linarith only [hy]
    exact mul_nonneg (mul_nonneg (div_nonneg x.scale_pos.le (Nat.cast_nonneg qx)) hxr)
      (mul_nonneg (div_nonneg y.scale_pos.le (Nat.cast_nonneg qy)) hyr)
  have hNU : 0 ≤ NU := hNL.trans (hNum.1.trans hNum.2)
  have hDL : 0 < DL := by
    dsimp only [DL]
    have fx : ex ≤ 1 / 2 := x.flat
    have fy : ey ≤ 1 / 2 := y.flat
    exact mul_pos (mul_pos x.scale_pos (by linarith only [fx]))
      (mul_pos y.scale_pos (by linarith only [fy]))
  have hDenPos : 0 < denominator := hDL.trans_le hDen.1
  have hqx' : (qx : ℝ) ≠ 0 := (Nat.cast_pos.mpr hqx : (0 : ℝ) < qx).ne'
  have hqy' : (qy : ℝ) ≠ 0 := (Nat.cast_pos.mpr hqy : (0 : ℝ) < qy).ne'
  have hPositiveX : 0 < 1 + ex := by linarith only [thetaErrorNonneg x.scale_pos]
  have hPositiveY : 0 < 1 + ey := by linarith only [thetaErrorNonneg y.scale_pos]
  have hTightX : 0 < 1 - ex := by
    have h : ex ≤ 1 / 2 := x.flat
    linarith only [h]
  have hTightY : 0 < 1 - ey := by
    have h : ey ≤ 1 / 2 := y.flat
    linarith only [h]
  constructor
  · calc
      _ = NL / DU := by
        dsimp only [NL, DU, q]
        field_simp [hqx', hqy', x.scale_pos.ne', y.scale_pos.ne', hPositiveX.ne', hPositiveY.ne']
      _ ≤ NL / denominator := div_le_div_of_nonneg_left hNL hDenPos hDen.2
      _ ≤ _ := div_le_div_of_nonneg_right hNum.1 hDenPos.le
  · calc
      _ ≤ NU / denominator := div_le_div_of_nonneg_right hNum.2 hDenPos.le
      _ ≤ NU / DL := div_le_div_of_nonneg_left hNU hDL hDen.1
      _ = _ := by
        dsimp only [NU, DL, q]
        field_simp [hqx', hqy', x.scale_pos.ne', y.scale_pos.ne', hTightX.ne', hTightY.ne']

/-- Strip the mandatory smooth content before testing the residual norm. -/
theorem smooth_content_cancel {y t u : ℕ} (ht : t ≠ 0) (hu : u ≠ 0)
    (hs : DiscreteGaussianPoisson.IsSmooth y t) :
    DiscreteGaussianPoisson.IsSmooth y (t * u) ↔ DiscreteGaussianPoisson.IsSmooth y u :=
  DiscreteGaussianPoisson.mandatory_smooth_content_invariance hs ht hu

/-- If shell load is x and its log-size is t, the total loss is bounded below
by both terms in the capped-rate formula. -/
theorem shell_loss_ge_cap {α a₀ a₁ c x t : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : a₀ < a₁) (hx : x ≤ c) (htα : t ≤ α)
    (htx : t ≤ a₁ * x) :
    max (α / (3 * a₁)) ((α - (a₁ - a₀) * c) / (3 * a₀)) ≤
      (α - t) / (3 * a₀) + x / 3 := by
  have h₁ : 0 < a₁ := ha₀.trans ha₁
  have hTail : (α - t) / (3 * a₁) ≤ (α - t) / (3 * a₀) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr htα) (by positivity) (by linarith)
  have hX : t / (3 * a₁) ≤ x / 3 := by
    rw [div_le_iff₀ (by positivity : 0 < 3 * a₁)]
    linarith only [htx, show x / 3 * (3 * a₁) = a₁ * x by ring]
  apply max_le
  · calc
      α / (3 * a₁) = (α - t) / (3 * a₁) + t / (3 * a₁) := by
        rw [← add_div, sub_add_cancel]
      _ ≤ _ := add_le_add hTail hX
  · have h := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha₁.le)
    rw [div_le_iff₀ (by positivity : 0 < 3 * a₀)]
    have hEq : ((α - t) / (3 * a₀) + x / 3) * (3 * a₀) =
        α - t + a₀ * x := by
      field_simp [ha₀.ne']
    rw [hEq]
    linarith only [h, htx]

/-- The variational lower bound is attained at the largest admissible
shell load up to the point where the uncapped rate takes over. -/
theorem shell_loss_attains_cap {α a₀ a₁ c : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ < a₁) :
    let x := min c (α / a₁)
    let t := a₁ * x
    max (α / (3 * a₁)) ((α - (a₁ - a₀) * c) / (3 * a₀)) =
      (α - t) / (3 * a₀) + x / 3 := by
  intro x t
  have ha : 0 < a₁ := ha₀.trans ha₁
  have htx : t ≤ α := by
    have h := mul_le_mul_of_nonneg_left (min_le_right c (α / a₁)) ha.le
    rwa [mul_div_cancel₀ _ ha.ne'] at h
  apply le_antisymm (shell_loss_ge_cap ha₀ ha₁ (min_le_left _ _) htx le_rfl)
  by_cases hc : c ≤ α / a₁
  · change (α - a₁ * min c (α / a₁)) / (3 * a₀) + min c (α / a₁) / 3 ≤ _
    rw [min_eq_left hc]
    have hEq : (α - a₁ * c) / (3 * a₀) + c / 3 =
        (α - (a₁ - a₀) * c) / (3 * a₀) := by
      field_simp [ha₀.ne']
      ring
    exact hEq.le.trans (le_max_right _ _)
  · change (α - a₁ * min c (α / a₁)) / (3 * a₀) + min c (α / a₁) / 3 ≤ _
    rw [min_eq_right (le_of_not_ge hc), mul_div_cancel₀ _ ha.ne', sub_self, zero_div, zero_add]
    exact (by rw [div_div, mul_comm a₁] : α / a₁ / 3 = α / (3 * a₁)).le.trans (le_max_left _ _)

/-- Paley--Zygmund and independent repetition. The caller supplies the
probability product for the chosen field law. -/
theorem pooled_failure_le {Ω : Type*} [DecidableEq Ω] (support : Finset Ω) (P W : Ω → ℝ)
    (hP : ∀ ω ∈ support, 0 ≤ P ω) (hW : ∀ ω ∈ support, 0 ≤ W ω)
    (hMoment : 0 < PaleyZygmundBoosting.secondMoment support P W) (K : ℕ)
    (hTotal : PaleyZygmundBoosting.posProb support P W ≤ 1)
    {failure : ℝ} (hIndependent : failure ≤ (1 - PaleyZygmundBoosting.posProb support P W) ^ K) :
    failure ≤ Real.exp (-(K : ℝ) * (PaleyZygmundBoosting.expect support P W) ^ 2 /
      PaleyZygmundBoosting.secondMoment support P W) := by
  have lower := PaleyZygmundBoosting.paley_zygmund_weighted_div support P W hP hW hMoment
  have nonneg : 0 ≤ PaleyZygmundBoosting.posProb support P W :=
    (div_nonneg (sq_nonneg _) hMoment.le).trans lower
  refine hIndependent.trans ((PaleyZygmundBoosting.one_sub_pow_le_exp_neg _ nonneg hTotal K).trans ?_)
  apply Real.exp_le_exp.mpr
  simpa only [mul_div_assoc] using mul_le_mul_of_nonpos_left lower
    (neg_nonpos.mpr (Nat.cast_nonneg K))

/-- Evaluate a degree-d homogeneous coefficient vector at an integer point. -/
def coefficientEval (d : ℕ) (a b : ℤ) : (Fin (d + 1) → ℤ) →ₗ[ℤ] ℤ where
  toFun z := ∑ i, z i * (a ^ (i : ℕ) * b ^ (d - (i : ℕ)))
  map_add' x y := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r z := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
    Finset.mul_sum, mul_assoc]

private theorem coefficientEval_single (d : ℕ) (a b k : ℤ) (j : Fin (d + 1)) :
    coefficientEval d a b (Pi.single j k) =
      k * (a ^ (j : ℕ) * b ^ (d - (j : ℕ))) := by
  classical
  simp [coefficientEval, Pi.single_apply, ite_mul]

/-- The two endpoint monomials alone generate the unit ideal at a
primitive point. This constructs an integer section. -/
theorem coefficientEval_has_unit (d : ℕ) {a b : ℤ} (hp : Int.gcd a b = 1) :
    ∃ z, coefficientEval d a b z = 1 := by
  have cop : IsCoprime (a ^ d) (b ^ d) := (Int.isCoprime_iff_gcd_eq_one.mpr hp).pow
  obtain ⟨u, v, huv⟩ := cop
  refine ⟨Pi.single (Fin.last d) u + Pi.single 0 v, ?_⟩
  rw [map_add, coefficientEval_single, coefficientEval_single]
  simpa using huv

/-- Split the integral coefficient module into its evaluation kernel and
the section of Z generated by an integer vector of evaluation one. -/
def splitCoefficients (d : ℕ) (a b : ℤ) (z₀ : Fin (d + 1) → ℤ)
    (h₀ : coefficientEval d a b z₀ = 1) :
    (Fin (d + 1) → ℤ) ≃ₗ[ℤ] ((coefficientEval d a b).ker × ℤ) where
  toFun z := (⟨z - (coefficientEval d a b z) • z₀, by
    change coefficientEval d a b (z - (coefficientEval d a b z) • z₀) = 0
    rw [map_sub, map_smul, h₀, smul_eq_mul, mul_one, sub_self]⟩, coefficientEval d a b z)
  invFun p := p.1 + p.2 • z₀
  left_inv z := by simp
  right_inv p := by
    have h := LinearMap.mem_ker.mp p.1.property
    have hEval : coefficientEval d a b (p.1 + p.2 • z₀) = p.2 := by
      rw [map_add, map_smul, h, h₀, smul_eq_mul, mul_one, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      change p.1 + p.2 • z₀ - coefficientEval d a b (p.1 + p.2 • z₀) • z₀ = p.1
      rw [hEval, add_sub_cancel_right]
    · exact hEval
  map_add' z w := by
    apply Prod.ext
    · apply Subtype.ext
      simp only [map_add, Prod.fst_add, Submodule.coe_add, add_smul]
      abel
    · simp
  map_smul' r z := by
    apply Prod.ext
    · apply Subtype.ext
      change r • z - coefficientEval d a b (r • z) • z₀ =
        r • (z - coefficientEval d a b z • z₀)
      rw [map_smul, smul_sub, smul_smul, smul_eq_mul]
    · exact map_smul (coefficientEval d a b) r z

/-- For nonnegative weights the finite homogeneous coefficient of degree
j is controlled by the positive Euler product at any interior z. -/
theorem shell_generating_upper {P : Type*} [Fintype P] [DecidableEq P] (w : P → ℝ) (j : ℕ) {z : ℝ}
    (hz : 0 < z) (hw : ∀ p, 0 ≤ w p) (hInterior : ∀ p, z * w p < 1) :
    z ^ j * (∑ e ∈ (Finset.univ : Finset (P → Fin (j + 1))).filter
        (fun e => (∑ p, (e p : ℕ)) = j), ∏ p, w p ^ (e p : ℕ)) ≤
      ∏ p, (1 - z * w p)⁻¹ := by
  classical
  let coeff := (Finset.univ : Finset (P → Fin (j + 1))).filter
    (fun e => (∑ p, (e p : ℕ)) = j)
  change z ^ j * (∑ e ∈ coeff, ∏ p, w p ^ (e p : ℕ)) ≤ _
  calc
    _ = ∑ e ∈ coeff, ∏ p, (z * w p) ^ (e p : ℕ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      have degree := (Finset.mem_filter.mp he).2
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, degree]
    _ ≤ ∑ e : P → Fin (j + 1), ∏ p, (z * w p) ^ (e p : ℕ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ =>
        Finset.prod_nonneg (fun p _ => pow_nonneg (mul_nonneg hz.le (hw p)) _))
    _ = ∏ p, ∑ i : Fin (j + 1), (z * w p) ^ (i : ℕ) :=
      (Fintype.prod_sum (fun p (i : Fin (j + 1)) => (z * w p) ^ (i : ℕ))).symm
    _ ≤ _ := by
      apply Finset.prod_le_prod₀
      · intro p _
        exact Finset.sum_nonneg (fun i _ => pow_nonneg (mul_nonneg hz.le (hw p)) _)
      · intro p _
        rw [Fin.sum_univ_eq_sum_range, ← Nat.Ico_zero_eq_range, inv_eq_one_div]
        simpa only [pow_zero] using geom_sum_Ico_le_of_lt_one (m := 0) (n := j + 1)
          (mul_nonneg hz.le (hw p)) (hInterior p)

private theorem collision_first_two {P : Type*} [Fintype P] [DecidableEq P]
    (w : P → ℝ) (n : ℕ) :
    (∑ f : Fin (n + 2) → P, if f 0 = f (Fin.succ 0) then ∏ i, w (f i) else 0) =
      (∑ p, w p ^ 2) * (∑ p, w p) ^ n := by
  let e : P × (P × (Fin n → P)) ≃ (Fin (n + 2) → P) :=
    (Equiv.prodCongr (Equiv.refl P) (Fin.consEquiv (fun _ : Fin (n + 1) => P))).trans
      (Fin.consEquiv (fun _ : Fin (n + 2) => P))
  let weight (p : P × (P × (Fin n → P))) :=
    if p.1 = p.2.1 then w p.1 ^ 2 * ∏ i, w (p.2.2 i) else 0
  have reindex := Fintype.sum_equiv e weight
    (fun f => if f 0 = f (Fin.succ 0) then ∏ i, w (f i) else 0) (by
      rintro ⟨x, y, f⟩
      by_cases h : x = y
      · subst y
        simp [weight, e, Fin.prod_univ_succ, pow_two, mul_assoc]
      · simp [weight, e, h])
  rw [← reindex, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have one (x y : P) :
      (∑ f : Fin n → P, weight (x, y, f)) =
        if x = y then w x ^ 2 * (∑ p, w p) ^ n else 0 := by
    by_cases h : x = y
    · simp only [weight, h, ite_eq_left, ← Finset.mul_sum, ← Fintype.sum_pow]
    · simp [weight, h]
  simp_rw [one]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hne
    simp [Ne.symm hne]
  · simp

/-- A collision at any specified pair of different coordinates has the
ambient two-equal-coordinate mass. -/
theorem shell_pair_collision {P : Type*} [Fintype P] [DecidableEq P] (w : P → ℝ)
    (n : ℕ) {a b : Fin (n + 2)} (hab : a ≠ b) :
    (∑ f : Fin (n + 2) → P, if f a = f b then ∏ i, w (f i) else 0) =
      (∑ p, w p ^ 2) * (∑ p, w p) ^ n := by
  let zero : Fin (n + 2) := 0
  let one : Fin (n + 2) := Fin.succ 0
  let s := Equiv.swap zero a
  let other := s.symm b
  have hz : s zero = a := Equiv.swap_apply_left _ _
  have hOther : zero ≠ other := by
    intro eq
    have he := congrArg s eq
    exact hab (by simpa [other, hz] using he)
  have hTwo : zero ≠ one := by simp [zero, one]
  let e := (Equiv.swap one other).trans s
  have eZero : e zero = a := by
    rw [show e zero = s (Equiv.swap one other zero) by rfl,
      Equiv.swap_apply_of_ne_of_ne hTwo hOther, hz]
  have eOne : e one = b := by
    simp [e, other]
  have hReindex := Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl P))
    (fun f : Fin (n + 2) → P => if f a = f b then ∏ i, w (f i) else 0)
    (fun f : Fin (n + 2) → P => if f zero = f one then ∏ i, w (f i) else 0) (by
      intro f
      change (if f a = f b then ∏ i, w (f i) else 0) =
        if f (e zero) = f (e one) then ∏ i, w (f (e i)) else 0
      have hProd : (∏ i, w (f (e i))) = ∏ i, w (f i) :=
        Fintype.prod_equiv e _ _ (fun _ => rfl)
      rw [eZero, eOne, hProd])
  rw [hReindex]
  exact collision_first_two w n

private def collides {P J : Type*} (s : Finset J) (f : J → P) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ f a = f b

private theorem collides_pair_iff {P J : Type*} [DecidableEq J]
    {a b : J} (hne : a ≠ b) (f : J → P) :
    collides {a, b} f ↔ f a = f b := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy, he⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact False.elim (hxy rfl)
      · exact he.trans (congrArg f (Finset.mem_singleton.mp hy))
    · have hxb := Finset.mem_singleton.mp hx
      subst x
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact he.symm
      · exact False.elim (hxy (Finset.mem_singleton.mp hy).symm)
  · intro h
    exact ⟨a, by simp, b, by simp, hne, h⟩

open scoped Classical

/-- Union-bound subtraction using exactly one event for each unordered pair
of tuple positions. The remaining mass consists of injective tuples. -/
theorem shell_distinct_tuple_lower {P : Type*} [Fintype P] [DecidableEq P]
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) (n : ℕ) :
    (∑ p, w p) ^ (n + 2) -
      ((n + 2).choose 2 : ℝ) * ((∑ p, w p ^ 2) * (∑ p, w p) ^ n) ≤
      ∑ f : Fin (n + 2) → P, if Function.Injective f then ∏ i, w (f i) else 0 := by
  classical
  let pairs := (Finset.univ : Finset (Fin (n + 2))).powersetCard 2
  let mass (f : Fin (n + 2) → P) := ∏ i, w (f i)
  let collisionSum := ((n + 2).choose 2 : ℝ) * ((∑ p, w p ^ 2) * (∑ p, w p) ^ n)
  have hPoint (f : Fin (n + 2) → P) :
      (if ¬Function.Injective f then mass f else 0) ≤
        ∑ s ∈ pairs, if collides s f then mass f else 0 := by
    have hPos (s : Finset (Fin (n + 2))) : 0 ≤ (if collides s f then mass f else 0) := by
      split
      · exact Finset.prod_nonneg (fun i _ => hw (f i))
      · exact le_rfl
    by_cases hi : Function.Injective f
    · simp only [hi, not_true_eq_false, ite_false]
      exact Finset.sum_nonneg (fun s _ => hPos s)
    · have existsCollision : ∃ a b, f a = f b ∧ a ≠ b := by
        by_contra no
        apply hi
        intro a b hab
        by_contra hne
        exact no ⟨a, b, hab, hne⟩
      obtain ⟨a, b, hab, hne⟩ := existsCollision
      have hPair : ({a, b} : Finset (Fin (n + 2))) ∈ pairs :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_eq_two.mpr ⟨a, b, hne, rfl⟩⟩
      have hit : collides {a, b} f := (collides_pair_iff hne f).mpr hab
      have hNot : ¬ Function.Injective f := fun h => hne (h hab)
      simpa only [hNot, not_false_eq_true, ite_true, hit] using
        (Finset.single_le_sum (fun s (_ : s ∈ pairs) => hPos s) hPair)
  have hBad : (∑ f, if ¬Function.Injective f then mass f else 0) ≤ collisionSum := by
    calc
      _ ≤ ∑ f, ∑ s ∈ pairs, if collides s f then mass f else 0 :=
        Finset.sum_le_sum (fun f _ => hPoint f)
      _ = ∑ s ∈ pairs, ∑ f, if collides s f then mass f else 0 := Finset.sum_comm
      _ = ∑ _s ∈ pairs, (∑ p, w p ^ 2) * (∑ p, w p) ^ n := by
        apply Finset.sum_congr rfl
        intro s hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
        simpa only [collides_pair_iff hab, mass] using shell_pair_collision w n hab
      _ = collisionSum := by
        simp only [collisionSum, pairs, Finset.sum_const, nsmul_eq_mul,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hAll : (∑ p, w p) ^ (n + 2) =
      (∑ f, if Function.Injective f then mass f else 0) +
        (∑ f, if ¬Function.Injective f then mass f else 0) := by
    rw [Fintype.sum_pow, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun f _ => by by_cases h : Function.Injective f <;> simp [mass, h])
  change _ - collisionSum ≤ _
  linarith only [hAll, hBad]

/-- The least squared norm on an affine span is invariant under translating
the starting point by a vector in that span. -/
private theorem reference_translate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (σ : ℝ) (B : Fin n → E) (x : E) (c : Fin n → ℝ) :
    KernelSmoothing.reference σ B (x + ∑ i, c i • B i) = KernelSmoothing.reference σ B x := by
  let y := x + ∑ i, c i • B i
  obtain ⟨u, hu⟩ := KernelSmoothing.leastNorm_attained B x
  obtain ⟨v, hv⟩ := KernelSmoothing.leastNorm_attained B y
  have h₁ := KernelSmoothing.leastNorm B y (u - c)
  have h₂ := KernelSmoothing.leastNorm B x (c + v)
  have eq₁ : y + ∑ i, (u - c) i • B i = x + ∑ i, u i • B i := by
    simp only [y, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    abel
  have eq₂ : x + ∑ i, (c + v) i • B i = y + ∑ i, v i • B i := by
    simp only [y, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  rw [eq₁, ← hu] at h₁
  rw [eq₂, ← hv] at h₂
  have hNorm := (sq_eq_sq_iff_abs_eq_abs _ _).mp (le_antisymm h₁ h₂)
  simp only [abs_of_nonneg (norm_nonneg _)] at hNorm
  simp only [← show y = x + ∑ i, c i • B i by rfl, KernelSmoothing.reference_eq, hNorm]

/-- Every residue translate of the scaled integer basis obeys the same
relative error in the full lattice rank, using Brown's shifted Poisson
estimate. The vector r gives the residue representatives in that basis. -/
theorem full_rank_residue_mass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (B : Fin n → E) (hB : LinearIndependent ℝ B) {W σ : ℝ}
    (hW : 0 < W) (hσ : 0 < σ) (width : ∀ i, ‖B i‖ ≤ W)
    (M : ℕ) (hM : 0 < M) (x : E) (r : Fin n → ℤ)
    (hFlat : thetaError (σ / ((M : ℝ) * W)) < 1) :
    let lattice := fun i => (M : ℝ) • B i
    let e := thetaError (σ / ((M : ℝ) * W))
    let coset := x + ∑ i, (r i : ℝ) • B i
    let total := ∑' t, KernelSmoothing.mass σ lattice coset t
    (1 - e)^n * KernelSmoothing.reference σ lattice x ≤ total ∧
      total ≤ (1 + e)^n * KernelSmoothing.reference σ lattice x := by
  intro lattice e coset total
  have mPos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  let U : ℝˣ := Units.mk0 (M : ℝ) mPos.ne'
  have hInd : LinearIndependent ℝ lattice := hB.units_smul (fun _ => U)
  have hWidth (i : Fin n) : ‖lattice i‖ ≤ (M : ℝ) * W := by
    change ‖(M : ℝ) • B i‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg mPos.le]
    exact mul_le_mul_of_nonneg_left (width i) mPos.le
  have hRef : KernelSmoothing.reference σ lattice coset = KernelSmoothing.reference σ lattice x := by
    have h := reference_translate σ lattice x (fun i => (r i : ℝ) / (M : ℝ))
    change KernelSmoothing.reference σ lattice (x + ∑ i, ((r i : ℝ) / M) • ((M : ℝ) • B i)) =
      KernelSmoothing.reference σ lattice x at h
    simpa only [smul_smul, div_mul_cancel₀ _ mPos.ne'] using h
  have h := (KernelSmoothing.shiftedLattice lattice hInd (mul_pos mPos hW)
    hσ hWidth hFlat coset).2
  rw [hRef] at h
  exact h

/-- Brown's polynomial chart is a bijective parametrization of the actual
conditioned coefficient vectors for a primitive anchor with nonzero second
coordinate. -/
theorem ancestor_coefficient_chart {n : ℕ} {a b : ℤ} (hb : b ≠ 0)
    (hPrimitive : Int.gcd a b = 1) (c₀ c : Fin (n + 1) → ℤ) :
    EvaluationKernel.atPoint a b (CoefficientFibres.pack c) =
      EvaluationKernel.atPoint a b (CoefficientFibres.pack c₀) ↔
      ∃! z : Fin n → ℤ, LinearCoefficientFibre.param (EvaluationKernel.line a b) c₀ z = c := by
  obtain ⟨u, v, h⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hPrimitive
  exact LinearCoefficientFibre.parametrization a b u v hb h c₀ c

/-- Brown's dehomogenized pack and the homogeneous Veronese evaluation
give the same fiber when the anchor denominator is nonzero. -/
theorem homogeneous_pack_eval (n : ℕ) (a b : ℤ) (hb : b ≠ 0) (c : Fin (n + 1) → ℤ) :
    (coefficientEval n a b c : ℚ) =
      (b : ℚ)^n * EvaluationKernel.atPoint a b (CoefficientFibres.pack c) := by
  have hb' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  change ((∑ i : Fin (n + 1), c i * (a ^ (i : ℕ) * b ^ (n - (i : ℕ))) : ℤ) : ℚ) = _
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, EvaluationKernel.atPoint,
    CoefficientFibres.pack, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    Int.coe_castRingHom, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
  have hp : (b : ℚ)^n = (b : ℚ)^(n - (i : ℕ)) * (b : ℚ)^(i : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  conv_rhs => rw [hp, div_pow]
  field_simp [pow_ne_zero _ hb']

/-- Use the actual integral anchor kernel in the full-rank residue bound.
The basis consists of the shifted coefficients of bX-a and has column
length sqrt(a²+b²). -/
theorem ancestor_residue_mass {n : ℕ} (a b : ℤ) (hb : b ≠ 0)
    (c₀ : Fin (n + 1) → ℤ) (r : Fin n → ℤ) (M : ℕ) (hM : 0 < M)
    {σ : ℝ} (hσ : 0 < σ)
    (hFlat : thetaError (σ / ((M : ℝ) * Real.sqrt ((a : ℝ)^2 + (b : ℝ)^2))) < 1) :
    let basis := LinearCoefficientFibre.columns n (LinearCoefficientFibre.realLine a b)
    let lattice := fun i => (M : ℝ) • basis i
    let start := CoefficientFibres.coefficientVector c₀
    let e := thetaError (σ / ((M : ℝ) * Real.sqrt ((a : ℝ)^2 + (b : ℝ)^2)))
    let mass := ∑' t, KernelSmoothing.mass σ lattice (start + ∑ i, (r i : ℝ) • basis i) t
    (1 - e)^n * KernelSmoothing.reference σ lattice start ≤ mass ∧
      mass ≤ (1 + e)^n * KernelSmoothing.reference σ lattice start := by
  intro basis lattice start e mass
  let W := Real.sqrt ((a : ℝ)^2 + (b : ℝ)^2)
  have hW : 0 < W := Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hb)))
  have hWidth (i : Fin n) : ‖basis i‖ ≤ W :=
    (Real.le_sqrt (norm_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))).mpr
      (LinearCoefficientFibre.normColumns n a b i).le
  have hLine : LinearCoefficientFibre.realLine a b ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := Int.castRingHom ℝ) Int.cast_injective).mpr
      (EvaluationKernel.lineNonzero _ _ hb)
  have hDegree : (LinearCoefficientFibre.realLine a b).natDegree ≤ 1 :=
    (Polynomial.natDegree_map_le (f := Int.castRingHom ℝ) (p := EvaluationKernel.line a b)).trans
      (EvaluationKernel.degreeLine _ _ hb).le
  exact full_rank_residue_mass basis (LinearCoefficientFibre.linearIndependentColumns _ _ hLine hDegree)
    hW hσ hWidth M hM start r hFlat

private theorem kernel_reference_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (B : Fin n → E) (hB : LinearIndependent ℝ B) (x : E) :
    0 < KernelSmoothing.reference σ B x := by
  induction n generalizing x with
  | zero => exact Real.exp_pos _
  | succ n ih =>
    rw [KernelSmoothing.reference]
    exact mul_pos (div_pos hσ (norm_pos_iff.mpr (hB.ne_zero 0)))
      (ih (KernelSmoothing.residualBasis B) (KernelSmoothing.residualIndependent hB) _)

/-- Normalized mass of a residue in the full coefficient lattice chart.
The normalizer is the sum over the complete finite box of residues. -/
theorem full_rank_residue_probability {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (B : Fin n → E) (hB : LinearIndependent ℝ B) {W σ : ℝ}
    (hW : 0 < W) (hσ : 0 < σ) (width : ∀ i, ‖B i‖ ≤ W)
    (M : ℕ) (hM : 0 < M) (x : E) (r : Fin n → Fin M)
    (hFlat : thetaError (σ / ((M : ℝ) * W)) < 1) :
    let lattice := fun i => (M : ℝ) • B i
    let e := thetaError (σ / ((M : ℝ) * W))
    let mass (representative : Fin n → Fin M) :=
      ∑' t, KernelSmoothing.mass σ lattice
        (x + ∑ i, ((representative i : ℕ) : ℝ) • B i) t
    (1 - e)^n / ((M : ℝ)^n * (1 + e)^n) ≤ mass r / (∑ c, mass c) ∧
      mass r / (∑ c, mass c) ≤ (1 + e)^n / ((M : ℝ)^n * (1 - e)^n) := by
  intro lattice e mass
  let A := KernelSmoothing.reference σ lattice x
  let L := (1 - e)^n
  let U := (1 + e)^n
  let num := (M : ℝ)^n
  have mPos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  let qUnit := Units.mk0 (M : ℝ) mPos.ne'
  have hInd : LinearIndependent ℝ lattice := hB.units_smul (fun _ => qUnit)
  have hA : 0 < A := kernel_reference_pos hσ lattice hInd x
  have hL : 0 < L := pow_pos (sub_pos.mpr hFlat) _
  have hU : 0 < U := pow_pos (by linarith only [thetaErrorNonneg (div_pos hσ (mul_pos mPos hW))]) _
  have hNum : 0 < num := pow_pos mPos _
  have bounds (c : Fin n → Fin M) : L * A ≤ mass c ∧ mass c ≤ U * A := by
    simpa only [Int.cast_natCast] using
      full_rank_residue_mass B hB hW hσ width M hM x (fun i => ((c i : ℕ) : ℤ)) hFlat
  have hCard (z : ℝ) : (∑ _c : Fin n → Fin M, z) = num * z := by
    simp [num, nsmul_eq_mul]
  have hDenL : num * (L * A) ≤ ∑ c, mass c := by
    rw [← hCard]
    exact Finset.sum_le_sum (fun c _ => (bounds c).1)
  have hDenU : (∑ c, mass c) ≤ num * (U * A) := by
    rw [← hCard]
    exact Finset.sum_le_sum (fun c _ => (bounds c).2)
  have hDenPos : 0 < ∑ c, mass c := (mul_pos hNum (mul_pos hL hA)).trans_le hDenL
  change L / (num * U) ≤ _ ∧ _ ≤ U / (num * L)
  constructor
  · calc
      _ = L * A / (num * (U * A)) := by field_simp [hU.ne', hA.ne', hNum.ne']
      _ ≤ L * A / (∑ c, mass c) :=
        div_le_div_of_nonneg_left (mul_nonneg hL.le hA.le) hDenPos hDenU
      _ ≤ _ := div_le_div_of_nonneg_right (bounds r).1 hDenPos.le
  · calc
      _ ≤ U * A / (∑ c, mass c) := div_le_div_of_nonneg_right (bounds r).2 hDenPos.le
      _ ≤ U * A / (num * (L * A)) :=
        div_le_div_of_nonneg_left (mul_nonneg hU.le hA.le) (mul_pos hNum (mul_pos hL hA)) hDenL
      _ = _ := by field_simp [hL.ne', hA.ne', hNum.ne']

/-- Every squarefree shell product with j primes is represented by j!
injective orderings of its prime support. -/
theorem shell_distinct_tuple_factorial {P : Type*} [Fintype P] [DecidableEq P]
    (w : P → ℝ) (j : ℕ) :
    (∑ f : Fin j → P, if Function.Injective f then ∏ i, w (f i) else 0) =
      (j.factorial : ℝ) * ∑ s ∈ (Finset.univ : Finset P).powersetCard j, ∏ p ∈ s, w p := by
  classical
  let sets := (Finset.univ : Finset P).powersetCard j
  let enumerate (x : Σ s : sets, (Fin j ≃ (s.val : Finset P))) :
      {f : Fin j → P // Function.Injective f} :=
    ⟨fun i => x.2 i, Subtype.val_injective.comp x.2.injective⟩
  have image (s : Finset P) (e : Fin j ≃ ↥s) :
      Finset.univ.image (fun i => (e i : P)) = s := by
    ext p
    constructor
    · rintro h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact (e i).property
    · intro h
      obtain ⟨i, hi⟩ := e.surjective ⟨p, h⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
  have bij : Function.Bijective enumerate := by
    constructor
    · rintro ⟨s, e⟩ ⟨t, f⟩ h
      have hFunc := congrArg Subtype.val h
      have hSet : (s : Finset P) = t := (image _ e).symm.trans
        ((congrArg (Finset.univ.image) hFunc).trans (image _ f))
      have ht : s = t := Subtype.ext hSet
      subst t
      have hEnum : e = f := Equiv.ext fun i => Subtype.ext (congrFun hFunc i)
      subst f
      rfl
    · rintro ⟨f, hf⟩
      let s := Finset.univ.image f
      have hs : s ∈ sets := by
        apply Finset.mem_powersetCard.mpr
        exact ⟨Finset.subset_univ _, by simp only [s, Finset.card_image_of_injective _ hf,
          Finset.card_univ, Fintype.card_fin]⟩
      let into (i : Fin j) : ↥s := ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      have hInto : Function.Bijective into := by
        refine ⟨fun _ _ e => hf (congrArg Subtype.val e), ?_⟩
        rintro ⟨p, hp⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact ⟨i, rfl⟩
      exact ⟨⟨⟨s, hs⟩, Equiv.ofBijective into hInto⟩, rfl⟩
  let e := Equiv.ofBijective enumerate bij
  have reindex := Fintype.sum_equiv e (fun a => ∏ p ∈ a.1.val, w p)
    (fun f => ∏ i, w (f.val i)) (by
      intro a
      exact ((Fintype.prod_equiv a.2 (fun i => w (a.2 i)) (fun p => w p)
        (fun _ => rfl)).trans (Finset.prod_coe_sort a.1.val w)).symm)
  have nEnum (s : sets) : Fintype.card (Fin j ≃ (s.val : Finset P)) = j.factorial := by
    have hj := (Finset.mem_powersetCard.mp s.property).2
    have hcard : Fintype.card (Fin j) = Fintype.card (s.val : Finset P) := by simp [hj]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard), Fintype.card_fin]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ, ← reindex, Fintype.sum_sigma]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, nEnum]
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_coe_sort sets (fun s : Finset P => ∏ p ∈ s, w p)

private theorem coefficientEval_cons_zero (d : ℕ) (a b : ℤ) (z : Fin (d + 1) → ℤ) :
    coefficientEval (d + 1) a b (Fin.cons (α := fun _ => ℤ) 0 z) = a * coefficientEval d a b z := by
  change (∑ i : Fin (d + 2), Fin.cons (α := fun _ => ℤ) 0 z i * (a^(i : ℕ) * b^(d+1-(i : ℕ)))) =
    a * (∑ i : Fin (d + 1), z i * (a^(i : ℕ) * b^(d-(i : ℕ))))
  rw [Fin.sum_univ_succ, Fin.cons_zero, zero_mul, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.cons_succ, Fin.val_succ, Nat.add_sub_add_right, pow_succ]
  ring

private theorem coefficientEval_snoc_zero (d : ℕ) (a b : ℤ) (z : Fin (d + 1) → ℤ) :
    coefficientEval (d + 1) a b (Fin.snoc (α := fun _ => ℤ) z 0) = b * coefficientEval d a b z := by
  change (∑ i : Fin (d + 2), Fin.snoc (α := fun _ => ℤ) z 0 i * (a^(i : ℕ) * b^(d+1-(i : ℕ)))) =
    b * (∑ i : Fin (d + 1), z i * (a^(i : ℕ) * b^(d-(i : ℕ))))
  rw [Fin.sum_univ_castSucc, Fin.snoc_last, zero_mul, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (i : ℕ) ≤ d := Nat.le_of_lt_succ i.isLt
  have he : d + 1 - (i : ℕ) = (d - (i : ℕ)) + 1 := by omega
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, he, pow_succ]
  ring

private def mulLinear {d : ℕ} (u w : ℤ) (z : Fin (d + 1) → ℤ) : Fin (d + 2) → ℤ :=
  u • Fin.cons (α := fun _ => ℤ) 0 z + w • Fin.snoc (α := fun _ => ℤ) z 0

private theorem coefficientEval_mulLinear {d : ℕ} (a b u w : ℤ) (z : Fin (d + 1) → ℤ) :
    coefficientEval (d + 1) a b (mulLinear u w z) =
      (u * a + w * b) * coefficientEval d a b z := by
  rw [mulLinear, map_add, map_smul, map_smul,
    coefficientEval_cons_zero, coefficientEval_snoc_zero, smul_eq_mul, smul_eq_mul]
  ring

private def linearPower (u w : ℤ) : (d : ℕ) → Fin (d + 1) → ℤ
  | 0 => fun _ => 1
  | d + 1 => mulLinear u w (linearPower u w d)

private theorem coefficientEval_linearPower (d : ℕ) (a b u w : ℤ) :
    coefficientEval d a b (linearPower u w d) = (u * a + w * b)^d := by
  induction d with
  | zero => simp [linearPower, coefficientEval]
  | succ d ih => rw [linearPower, coefficientEval_mulLinear, ih, pow_succ']

/-- The rectangular sublattice lies in the image of the actual integral
coefficient kernel. The two directions use the two vanishing linear forms
and the appropriate primitive Bézout power. -/
theorem coefficient_kernel_rectangle (d : ℕ) (Pstar P₁ P₂ : ℤ × ℤ)
    (h₁ : Int.gcd P₁.1 P₁.2 = 1) (h₂ : Int.gcd P₂.1 P₂.2 = 1) (k₁ k₂ : ℤ) :
    ∃ z : Fin (d+2+1) → ℤ,
      coefficientEval (d+2) Pstar.1 Pstar.2 z = 0 ∧
      coefficientEval (d+2) P₁.1 P₁.2 z = k₁ * (det2 Pstar P₁ * det2 P₁ P₂) ∧
      coefficientEval (d+2) P₂.1 P₂.2 z = k₂ * (det2 Pstar P₂ * det2 P₁ P₂) := by
  obtain ⟨u₁, w₁, e₁⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h₁
  obtain ⟨u₂, w₂, e₂⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h₂
  let A (P : ℤ × ℤ) (u w : ℤ) :=
    mulLinear (-Pstar.2) Pstar.1 (mulLinear (-P.2) P.1 (linearPower u w d))
  have poly (P Q : ℤ × ℤ) (u w : ℤ) :
      coefficientEval (d+2) Q.1 Q.2 (A P u w) =
        det2 Pstar Q * det2 P Q * (u * Q.1 + w * Q.2)^d := by
    dsimp only [A]
    rw [coefficientEval_mulLinear, coefficientEval_mulLinear, coefficientEval_linearPower]
    unfold det2
    ring
  refine ⟨(-k₁) • A P₂ u₁ w₁ + k₂ • A P₁ u₂ w₂, ?_, ?_, ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul, poly, det2_self,
      zero_mul, mul_zero, add_zero]
  · simp only [map_add, map_smul, smul_eq_mul, poly, e₁, one_pow, det2_self,
      zero_mul, mul_zero, add_zero, mul_one, det2_skew P₂ P₁]
    ring
  · simp only [map_add, map_smul, smul_eq_mul, poly, e₂, one_pow,
      det2_self, zero_mul, mul_zero, zero_add, mul_one]

/-- Push an approximately uniform residue mass through a surjective
homomorphism. Each fiber has the same number of coefficient residues. -/
theorem residue_mass_pushforward {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G]
    (f : G →+ H) (hf : Function.Surjective f) (p : G → ℝ) {L U : ℝ}
    (hL : ∀ g, L ≤ p g) (hU : ∀ g, p g ≤ U) (h : H) :
    (Fintype.card f.ker : ℝ) * L ≤ (∑ x : f ⁻¹' {h}, p x.val) ∧
      (∑ x : f ⁻¹' {h}, p x.val) ≤ (Fintype.card f.ker : ℝ) * U := by
  classical
  have card := Fintype.card_congr (AddMonoidHom.fiberEquivKerOfSurjective hf h)
  constructor
  · calc
      _ = ∑ _x : f ⁻¹' {h}, L := by simp only [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun x _ => hL x
  · calc
      _ ≤ ∑ _x : f ⁻¹' {h}, U := Finset.sum_le_sum fun x _ => hU x
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]

/-- The unordered squarefree shell mass, multiplied by the factorial,
loses at most the explicit collision term. -/
theorem shell_squarefree_mass_lower {P : Type*} [Fintype P] [DecidableEq P]
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) (n : ℕ) :
    (∑ p, w p) ^ (n + 2) -
      ((n + 2).choose 2 : ℝ) * ((∑ p, w p ^ 2) * (∑ p, w p) ^ n) ≤
      ((n + 2).factorial : ℝ) *
        ∑ s ∈ (Finset.univ : Finset P).powersetCard (n + 2), ∏ p ∈ s, w p := by
  rw [← shell_distinct_tuple_factorial]
  exact shell_distinct_tuple_lower w hw n

end Link23BezoutGaussianGlue

#print axioms Link23BezoutGaussianGlue.affine_rect_lift
#print axioms Link23BezoutGaussianGlue.triangular_mesh_mass
#print axioms Link23BezoutGaussianGlue.smooth_content_cancel
#print axioms Link23BezoutGaussianGlue.shell_loss_ge_cap
#print axioms Link23BezoutGaussianGlue.triangular_residue_mass
#print axioms Link23BezoutGaussianGlue.pooled_failure_le
#print axioms Link23BezoutGaussianGlue.triangular_residue_probability
#print axioms Link23BezoutGaussianGlue.shell_loss_attains_cap
#print axioms Link23BezoutGaussianGlue.coefficientEval_has_unit
#print axioms Link23BezoutGaussianGlue.shell_generating_upper
#print axioms Link23BezoutGaussianGlue.shell_pair_collision
#print axioms Link23BezoutGaussianGlue.shell_distinct_tuple_lower
#print axioms Link23BezoutGaussianGlue.full_rank_residue_mass
#print axioms Link23BezoutGaussianGlue.ancestor_coefficient_chart
#print axioms Link23BezoutGaussianGlue.splitCoefficients
#print axioms Link23BezoutGaussianGlue.homogeneous_pack_eval
#print axioms Link23BezoutGaussianGlue.ancestor_residue_mass
#print axioms Link23BezoutGaussianGlue.full_rank_residue_probability
#print axioms Link23BezoutGaussianGlue.shell_distinct_tuple_factorial
#print axioms Link23BezoutGaussianGlue.coefficient_kernel_rectangle
#print axioms Link23BezoutGaussianGlue.residue_mass_pushforward
#print axioms Link23BezoutGaussianGlue.shell_squarefree_mass_lower
