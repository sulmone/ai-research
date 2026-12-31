/- SPDX-License-Identifier: MIT -/
/- Portions adapted from the Brown formalization, Copyright (c) 2026 Adam Brown. -/
module

public import PhysicalOuterComparison
import all PhysicalOuterComparison

@[expose] public section

/-! A marked child can divide the physical axis by one full report
cutoff. The fixed-content smooth density grows by a fixed power of D
over that displacement, with the ordinary cutoff held fixed. -/
noncomputable section
namespace MainTenSourceDensityDriftCm

open Filter Real IntegerInputScales OriginalUniformSignedScales FifthOwnRationalPopulation
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 6500000

theorem shift (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀ (e : ℕ) (u J : ℝ),
      rootScale N≤10*u → u≤3*rootScale N → (24/25:ℝ)*H N≤levelY e → levelY e≤workScale N →
      |J|≤2*levelY e →
      |log (PhysicalSmoothProjection.density (2^e) (exp (u*levelY e-J)) /
        PhysicalSmoothProjection.density (2^e) (exp (u*levelY e)))|≤600*log (D N) := by
  obtain ⟨u0,law⟩ := eventually_atTop.mp ((PhysicalSmoothShift.logRatio rh).and
    (FifthChildRadial.toleranceSmall 1 (by norm_num)))
  filter_upwards [saddleScale 20 u0 (by norm_num),scaleTop.eventually_ge_atTop 1000,
    Dtop.eventually_ge_atTop 12,geometry,eventually_ge_atTop (4:ℕ)] with N saddle big db geo n4
  intro e u J lo hi yl yh displacement
  let a := rootScale N
  let Y := levelY e
  let l := lam N
  let γ := 1-SmoothRatios.saddle e (u*Y)
  have ap : 0<a := (by norm_num : (0:ℝ)<1000).trans_le big
  have lp : 0<l := zero_lt_one.trans_le geo.2.1
  have u1 : 1≤u := by change 1000≤a at big; change a≤10*u at lo; linarith only [big,lo]
  have Y0 : 0≤Y := (mul_nonneg (by norm_num) (mul_nonneg ap.le lp.le)).trans yl
  have W0 := Y0.trans yh
  obtain ⟨bits,u₁,uY,Yu,_,β1,tilt⟩ := saddle e u
    (by change a≤20*u; linarith only [lo,u1]) (by change u≤20*a; linarith only [hi,ap])
    (by change H N≤20*Y; change (24/25:ℝ)*H N≤Y at yl; linarith only [yl,Y0])
    (by change Y≤20*workScale N; linarith only [yh,W0])
  have γ0 : 0≤γ := sub_nonneg.mpr β1
  have aD : a≤D N := by
    change (D N)^(1/3:ℝ)≤D N
    nth_rw 2 [←rpow_one (D N)]
    exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
  have Lcap : TiltedPrimeBand.L u≤4*l := by
    have h := mul_le_mul_of_nonneg_right db (zero_le_one.trans geo.1)
    have q : 8*u≤(2*D N)^2 := by nlinarith only [hi,aD,h]
    have r := log_le_log (mul_pos (by norm_num : (0:ℝ)<8) (zero_lt_one.trans_le u1)) q
    rw [log_pow] at r
    change log (8*u)≤2*L N at r
    change log (8*u)≤4*lam N
    linarith only [r,geo.2.2.2.1]
  have L2 : 2≤TiltedPrimeBand.L u := by
    have h := log_le_log (by norm_num : (0:ℝ)<8) (by linarith only [u1] : (8:ℝ)≤8*u)
    change log (8:ℝ)≤TiltedPrimeBand.L u at h
    rw [show (8:ℝ)=2^3 by norm_num,log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,Real.log_two_gt_d9]
  have room : |J|≤Y*(TiltedPrimeBand.L u)^5/2 := by
    have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) L2 5) Y0
    linarith only [m,displacement,Y0]
  have γY := tilt.trans (mul_le_mul_of_nonneg_left Lcap (by norm_num : (0:ℝ)≤32))
  change γ*Y≤32*(4*l) at γY
  have move := mul_le_mul_of_nonneg_left displacement γ0
  have lbound : l≤2*log (D N) := by
    have logn : 0<log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
    have half := log_le_sub_one_of_pos (half_pos lp)
    rw [log_div lp.ne' (by norm_num)] at half
    have logtwo := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    rw [IntegerInputScales.D,log_div logn.ne' lp.ne']
    change l≤2*(l-log l)
    linarith only [half,logtwo]
  let T := log (PhysicalSmoothProjection.density (2^e) (exp (u*Y-J)) /
    PhysicalSmoothProjection.density (2^e) (exp (u*Y)))
  have approx := ((law u u₁).1 e J bits uY Yu room).trans (law u u₁).2
  have tri := abs_sub_le T (γ*J) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg γ0] at tri
  have l1 : 1≤l := geo.2.1
  change |T|≤_
  change |T-γ*J|≤1 at approx
  linarith only [tri,approx,move,γY,lbound,l1,
    show γ*(2*Y)=2*(γ*Y) by ring]

theorem compare (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀ (e X x : ℕ),0<X → 0<x →
      let u := FixedContentBand.index e X 1
      rootScale N≤10*u → u≤3*rootScale N → (24/25:ℝ)*H N≤levelY e → levelY e≤workScale N →
      |log ((X:ℝ)/x)|≤2*levelY e →
      FixedContentBand.dens e x 1≤(D N)^(600:ℝ)*FixedContentBand.dens e X 1 := by
  filter_upwards [shift rh,timeTop.eventually_gt_atTop 0,geometry] with N shift time geo
  intro e X x Xp xp u lo hi yl yh gap
  let J := log ((X:ℝ)/x)
  have Y0 : 0<levelY e := (mul_pos (by norm_num) time).trans_le yl
  have x0 : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have X0 : 0<(X:ℝ) := Nat.cast_pos.mpr Xp
  have exp_X : u*levelY e=log (X:ℝ) := by
    change (log ((X:ℝ)/((1:ℕ):ℝ))/levelY e)*levelY e=log (X:ℝ)
    rw [Nat.cast_one,div_one,div_mul_cancel₀ _ Y0.ne']
  have exp_x : log (X:ℝ)-J=log (x:ℝ) := by unfold J; rw [log_div X0.ne' x0.ne']; ring
  have b := shift e u J lo hi yl yh gap
  rw [exp_X,exp_x,exp_log x0,exp_log X0] at b
  have Xd : 0<FixedContentBand.dens e X 1 := by
    rw [FixedContentBand.dens,Nat.cast_one,div_one]
    exact div_pos (SmoothRatios.positive (by exact_mod_cast Xp)) X0
  have xd : 0<FixedContentBand.dens e x 1 := by
    rw [FixedContentBand.dens,Nat.cast_one,div_one]
    exact div_pos (SmoothRatios.positive (by exact_mod_cast xp)) x0
  apply (div_le_iff₀ Xd).mp
  rw [rpow_def_of_pos (zero_lt_one.trans_le geo.1)]
  apply (log_le_iff_le_exp (div_pos xd Xd)).mp
  rw [mul_comm (log (D N)),FixedContentBand.dens,FixedContentBand.dens,Nat.cast_one,div_one,div_one]
  exact (le_abs_self _).trans b

end MainTenSourceDensityDriftCm

#print axioms MainTenSourceDensityDriftCm.compare
