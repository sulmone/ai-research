/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GProjectedAngle
public import Wave3GProjectedOscillation

@[expose] public section

noncomputable section
namespace Wave3GProjectedAngleBudget

open Real Filter IntegerInputScales EvaluationPlane KernelSmoothing
open OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale)
open scoped Classical Topology
set_option maxHeartbeats 1800000

/-- The actual marked-box determinant pays the near-row period and all
angles. On separated pairs the printed angle bins also pay oscillation. -/
theorem actual : ∀ᶠ N : ℕ in atTop,∀(n e : ℕ) (a : ℝ) (w z : ℕ×ℕ),
    ((n+3:ℕ):ℝ)≤2048*rootScale N →
    (1/2:ℝ)*H N≤levelY e → 0<w.2 → 0<z.2 →
    log (w.2:ℝ)≤H N → log (z.2:ℝ)≤H N →
    let s := (w.1:ℝ)/w.2
    let t := (z.1:ℝ)/z.2
    let k := (PairGeometry.det w.1 w.2 z.1 z.2).natAbs
    let τ := sine (remove (row (n+3) a) (row (n+3) s))
      (remove (row (n+3) a) (row (n+3) t))
    |a|≤1 → |s|≤1 → |t|≤1 → t≠a → t≠s → 0<k →
    0<τ ∧ τ≤1 ∧ log τ≥-4*H N ∧ log (k:ℝ)≤10*levelY e ∧
    log ((k:ℝ)/τ)≤32*levelY e ∧ log ((k:ℝ)/τ)≤4*H N ∧
    (1/(ShortDescent.angleBins N:ℝ)≤|t-s| →
      τ⁻¹≤(8*2048^2)*(D N)^2*ShortDescent.angleScale N) := by
  filter_upwards [geometry,IntegerInputScales.schedule 2,Ltop.eventually_ge_atTop 32]
    with N geo sched Lbig
  intro n e a w z dCap Ylo wb zb wLog zLog s t k τ a1 s1 t1 ta ts kp
  let U := row (n+3) a
  let V := remove U (row (n+3) s)
  let R := remove U (row (n+3) t)
  let d := ((n+3:ℕ):ℝ)
  have dp : 0<d := by dsimp only [d];positivity
  have Dp : 0<D N := zero_lt_one.trans_le geo.1
  have wb' : 0<(w.2:ℝ) := Nat.cast_pos.mpr wb
  have zb' : 0<(z.2:ℝ) := Nat.cast_pos.mpr zb
  have k1 : (1:ℝ)≤k := Nat.one_le_cast.mpr kp
  have kP : 0<(k:ℝ) := zero_lt_one.trans_le k1
  have sep : |(t-a)*(t-s)|≤4*‖remove V R‖ :=
    Wave3GProjectedRows.conditional_separation n a s t a1 s1
  have pos := abs_pos.mpr (mul_ne_zero (sub_ne_zero.mpr ta) (sub_ne_zero.mpr ts))
  have r0 : 0<‖remove V R‖ := by linarith only [sep,pos]
  have R0 : 0<‖R‖ := (r0.trans_le (remove_contracts V R))
  have τp : 0<τ := div_pos r0 R0
  have τ1 : τ≤1 := (div_le_iff₀ R0).mpr (by rw [one_mul];exact remove_contracts V R)
  have period := Wave3GProjectedAngle.period_price n a w z wb zb a1 s1 t1 ta ts
  have bound := log_le_log (div_pos kP τp) period
  rw [log_div kP.ne' τp.ne',log_mul (by positivity : 4*d^2≠0) (mul_pos wb' zb').ne',
    log_mul (by norm_num : (4:ℝ)≠0) (pow_pos dp _).ne',log_mul wb'.ne' zb'.ne',log_pow] at bound
  have Dlog : log (D N)≤L N := log_le_log Dp (by change D N≤2*D N;linarith only [Dp.le])
  have dLog : log d≤L N := by
    have a := log_le_log dp dCap
    change log d≤log (2048*((D N)^(1/3:ℝ))) at a
    rw [log_mul (by norm_num) (rpow_pos_of_pos Dp _).ne',log_rpow Dp] at a
    have lg : log 2048≤11 := by
      rw [show (2048:ℝ)=2^11 by norm_num,log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [a,lg,Dlog,Lbig]
  have Hbig := sched.2.2.2.2.2.2.1
  have L2 : (L N)^2≤(L N)^16 := pow_le_pow_right₀ (by linarith only [Lbig]) (by decide)
  have LH : 3+2*L N≤2*H N := by
    nlinarith only [L2,Lbig,Hbig,mul_nonneg (sub_nonneg.mpr Lbig) (show 0≤L N by linarith only [Lbig])]
  have normal : log (k:ℝ)-log τ≤4*H N := by
    norm_num only [Nat.cast_ofNat] at bound
    linarith only [bound,dLog,wLog,zLog,LH,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have kLog : log (k:ℝ)≤4*H N := by linarith only [normal,log_nonpos τp.le τ1]
  have H0 : 0≤H N := by linarith only [LH,Lbig]
  refine ⟨τp,τ1,by linarith only [normal,log_nonneg k1],by linarith only [kLog,Ylo,H0],?_,?_,?_⟩
  · rw [log_div kP.ne' τp.ne']
    linarith only [normal,Ylo,H0]
  · simpa only [log_div kP.ne' τp.ne'] using normal
  intro gap
  let θ := ShortDescent.angleScale N
  let J := (ShortDescent.angleBins N:ℝ)
  have θ1 : 1≤θ := one_le_exp (by positivity)
  have θp := zero_lt_one.trans_le θ1
  have θJ : θ≤J := Nat.le_ceil θ
  have Jp := θp.trans_le θJ
  have Jcap : J≤2*θ := by
    have bd := Nat.ceil_lt_add_one θp.le
    change J<θ+1 at bd
    linarith only [bd,θ1]
  have invGap : 1/|t-s|≤J := by
    have q := one_div_le_one_div_of_le (by exact div_pos zero_lt_one Jp) gap
    rwa [one_div_one_div] at q
  have reciprocal := Wave3GProjectedAngle.reciprocal_sine n a s t a1 s1 t1 ta ts
  change τ⁻¹≤4*d^2/|t-s| at reciprocal
  rw [div_eq_mul_one_div] at reciprocal
  have dBound : d≤2048*D N := dCap.trans (mul_le_mul_of_nonneg_left
    (by
      change (D N)^(1/3:ℝ)≤D N
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le geo.1
        (by norm_num : (1/3:ℝ)≤1))
    (by norm_num))
  have dSquare := pow_le_pow_left₀ dp.le dBound 2
  apply reciprocal.trans
  calc
    _ ≤ (4*d^2)*J := mul_le_mul_of_nonneg_left invGap (by positivity)
    _ ≤ (4*(2048*D N)^2)*(2*θ) := mul_le_mul (mul_le_mul_of_nonneg_left dSquare (by norm_num))
      Jcap Jp.le (by positivity)
    _ = _ := by ring

end Wave3GProjectedAngleBudget

#print axioms Wave3GProjectedAngleBudget.actual
