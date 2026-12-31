/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GProjectedAngle
public import Wave3GProjectedTailPrice

@[expose] public section

noncomputable section
namespace Wave3GProjectedOscillation

open Filter Real IntegerInputScales OriginalUniformSignedScales
open scoped Classical Topology
set_option maxHeartbeats 1700000

/-- The printed mesh absorbs the polynomial change in angle from the
projected row geometry. The two angle factors cancel against the
exponential part of the mesh. -/
theorem price (K : ℝ) : ∀ᶠ N : ℕ in atTop,∀d τ : ℝ,
    1≤d → 0<τ → τ⁻¹≤K*(D N)^2*ShortDescent.angleScale N →
    let r := exp (-(printedMeshCost N 100 d))
    let R := 32*(N.size:ℝ)^11
    let δ := 16*(N.size:ℝ)^11*r
    let η := 2*(Real.pi*(10*R*δ/τ^2))
    η≤1/2 ∧ η≤(D N)^(-8*B N) := by
  filter_upwards [geometry,OriginalMainProxyRadial.sizePrice,Dtop.eventually_ge_atTop
    (max 2 (40960*K^2))] with N geo size large
  intro d τ d1 τp angle r R δ η
  let θ := ShortDescent.angleScale N
  let m := (N.size:ℝ)
  let D' := D N
  have D1 : 1≤D' := geo.1
  have Dp : 0<D' := zero_lt_one.trans_le D1
  have D2 : 2≤D' := (le_max_left _ _).trans large
  have Dcost : 40960*K^2≤D' := (le_max_right _ _).trans large
  have LL : L N≤2*log D' := by
    change log (2*D')≤_
    rw [log_mul (by norm_num) Dp.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) D2]
  have m6 : m≤D'^6 := by
    apply size.trans
    rw [←rpow_natCast,rpow_def_of_pos Dp]
    apply exp_le_exp.mpr
    norm_num only [Nat.cast_ofNat]
    linarith only [LL]
  have θp : 0<θ := exp_pos _
  have rp : 0<r := exp_pos _
  have m0 : 0≤m := Nat.cast_nonneg _
  have cost0 : 0≤log (100*d) := log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) d1)
  have cancel : r*θ^2≤D'^(-10*B N) := by
    rw [rpow_def_of_pos Dp]
    dsimp only [r,θ,ShortDescent.angleScale,printedMeshCost]
    rw [←exp_nat_mul,←exp_add,exp_le_exp]
    push_cast
    linarith only [cost0,mul_assoc (2:ℝ) ((D N)^(1/6:ℝ)) ((lam N)^2)]
  have θsq : τ⁻¹^2≤(K*D'^2*θ)^2 := pow_le_pow_left₀ (inv_pos.mpr τp).le angle 2
  have osc : η≤(40960*K^2)*(m^22*D'^4)*(r*θ^2) := by
    dsimp only [η,R,δ]
    rw [div_eq_mul_inv,←inv_pow]
    calc
      _ ≤ 2*(Real.pi*(10*(32*m^11)*(16*m^11*r)*(K*D'^2*θ)^2)) := by
        gcongr
      _ = Real.pi*10240*K^2*m^22*D'^4*(r*θ^2) := by ring
      _ ≤ _ := by
        have q : 0≤10240*K^2*m^22*D'^4*(r*θ^2) := by positivity
        calc
          _ = Real.pi*(10240*K^2*m^22*D'^4*(r*θ^2)) := by ring
          _ ≤ 4*(10240*K^2*m^22*D'^4*(r*θ^2)) := mul_le_mul_of_nonneg_right pi_le_four q
          _ = _ := by ring
  have coarse : (40960*K^2)*(m^22*D'^4)≤D'^137 := by
    have p := pow_le_pow_left₀ m0 m6 22
    have q := mul_le_mul_of_nonneg_right p (pow_nonneg Dp.le 4)
    apply (mul_le_mul Dcost q (mul_nonneg (pow_nonneg m0 22) (pow_nonneg Dp.le 4)) Dp.le).trans_eq
    ring
  have Blarge : 1000≤B N := by
    unfold B
    have b := (Nat.cast_nonneg N.size.size : (0:ℝ)≤N.size.size)
    calc
      (1000:ℝ) ≤ (10:ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith only [b]) 3
  have delta : D'^137*D'^(-10*B N)≤D'^(-8*B N) := by
    rw [←rpow_natCast,←rpow_add Dp]
    apply rpow_le_rpow_of_exponent_le D1
    norm_num only [Nat.cast_ofNat]
    linarith only [Blarge]
  have ll : η≤D'^(-8*B N) := osc.trans ((mul_le_mul coarse cancel
    (mul_nonneg rp.le (sq_nonneg θ)) (pow_nonneg Dp.le 137)).trans delta)
  have half : D'^(-8*B N)≤1/2 := by
    have e : -8*B N≤(-1:ℝ) := by linarith only [Blarge]
    simpa only [rpow_neg_one,inv_eq_one_div] using
      ((rpow_le_rpow_of_exponent_le D1 e).trans
        (by simpa only [rpow_neg_one,inv_eq_one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) D2))
  exact ⟨ll.trans half,ll⟩

end Wave3GProjectedOscillation

#print axioms Wave3GProjectedOscillation.price
