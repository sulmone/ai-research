/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GBulkRadius
public import Wave3GProjectedTailPrice
public import Wave3GProjectedReferenceRatio

@[expose] public section

noncomputable section
namespace Wave3GBulkRates

open Real Filter IntegerInputScales OriginalUniformSignedScales AuxiliaryPrintedScales
open Wave3GProjectedEndpoint (radiusCenter radiusCenterScale)
open FifthOwnRationalPopulation (rootScale workScale workTop timeTop scaleTop floorExpLog)
open PhysicalPointTest FixedContentBand
open scoped Topology
set_option maxHeartbeats 2100000
set_option maxRecDepth 13000

theorem cut {κ a : ℝ} (κp : 0<κ) (alo : (1/2:ℝ)<a) (ahi : a≤1) :
    ∀ᶠ N : ℕ in atTop,
    let e := bits κ a N
    64≤e ∧ (1/2:ℝ)*H N≤levelY e ∧ levelY e≤2*H N ∧ 2*levelY e≤workScale N := by
  have ap := (by norm_num : (0:ℝ)<1/2).trans alo
  have hi : a<2 := ahi.trans_lt (by norm_num)
  have lim := alphabetScale κ a κp ap
  filter_upwards [lim.eventually (lt_mem_nhds alo),lim.eventually (gt_mem_nhds hi),
    timeTop.eventually_ge_atTop 128,scaleTop.eventually_ge_atTop 4] with N lo hi H128 root4
  intro e
  have H0 := (by norm_num : (0:ℝ)<128).trans_le H128
  have yl := ((lt_div_iff₀ H0).mp lo).le
  have yh := ((div_lt_iff₀ H0).mp hi).le
  change (1/2:ℝ)*H N≤levelY e at yl
  change levelY e≤2*H N at yh
  have ylog : levelY e=(e:ℝ)*log 2 := by unfold levelY;rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have le : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ye : levelY e≤e := by
    rw [ylog]
    exact (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg e)).trans_eq (mul_one _)
  have e64 : (64:ℝ)≤(e:ℝ) := by linarith only [yl,H128,ye]
  refine ⟨by exact_mod_cast e64,yl,yh,?_⟩
  change 2*levelY e≤rootScale N*H N
  nlinarith only [yh,mul_le_mul_of_nonneg_right root4 H0.le]

/-- Convert the genuine real radius envelope to all the integer
reference bounds needed by the positive and signed estimates. -/
theorem radius (rh : RiemannHypothesis) {κ B a ε K : ℝ}
    (κp : 0<κ) (Bp : 0<B) (ap : 0<a) (ep : 0<ε)
    (rangeLow : a/10<1/κ+κ*B) (rangeHigh : 1/κ+κ*B<3*a)
    (density : (1/κ+κ*B)/(3*a)+ε≤966/1000) :
    ∀ᶠ N : ℕ in atTop,∀X : ℝ,0<X → |log X-radiusCenter κ B N|≤K*H N →
    let e := bits κ a N
    let Y := levelY e
    let Xf := ⌊X⌋₊
    let d := dens e Xf 1
    let rate := (1/κ+κ*B)/(3*a)
    Y≤2*H N →
    13≤Xf ∧ |log (Xf:ℝ)-radiusCenter κ B N|≤(K+1)*H N ∧
    rootScale N≤10*index e Xf 1 ∧ index e Xf 1≤3*rootScale N ∧
    exp (-((rate+ε)*H N))≤d ∧ exp (-H N)≤d ∧ d≤1 ∧
    (∀x : ℕ,X/(2*(((2^e:ℕ):ℝ)^(256:ℝ)))≤x → (x:ℝ)≤X →
      0<x ∧ rootScale N≤10*index e x 1 ∧ index e x 1≤3*rootScale N ∧
      exp (-(966/1000:ℝ)*H N)≤dens e x 1) := by
  let α := 1/κ+κ*B
  have αp : 0<α := add_pos (one_div_pos.mpr κp) (mul_pos κp Bp)
  have lim := (radiusCenterScale κp Bp).sub (AuxiliaryPrintedEndpoint.timeFraction.const_mul (K+4))
  simp only [mul_zero,sub_zero] at lim
  filter_upwards [Wave3GProjectedEndpoint.endpoint rh (K:=K+1) κp Bp ap ep rangeLow rangeHigh,
    Wave3GProjectedEndpoint.cropped rh (K:=K) κp Bp ap ep rangeLow rangeHigh density,
    lim.eventually (lt_mem_nhds αp),workTop.eventually_gt_atTop 0,timeTop.eventually_ge_atTop 1]
    with N endpoint cropped lim Wp H1
  intro X Xp cap e Y Xf d rate Yhi
  change 0<radiusCenter κ B N/workScale N-(K+4)*(H N/workScale N) at lim
  have L : 4≤log X := by
    have l' : 0<radiusCenter κ B N-(K+4)*H N := by
      apply (div_pos_iff_of_pos_right Wp).mp
      rw [sub_div,mul_div_assoc]
      exact lim
    linarith only [l',(abs_le.mp cap).1,H1]
  have big : (13:ℝ)≤X := by
    have E : (13:ℝ)≤exp 4 := by
      rw [show (4:ℝ)=2+2 by norm_num,exp_add]
      have t := add_one_le_exp 1
      have e2 : (4:ℝ)≤exp 2 := by
        rw [show (2:ℝ)=1+1 by norm_num,exp_add]
        nlinarith only [t,exp_pos (1:ℝ)]
      nlinarith only [e2,exp_pos (2:ℝ)]
    exact E.trans ((exp_le_exp.mpr L).trans_eq (exp_log Xp))
  have large : 13≤Xf := Nat.le_floor big
  have xp : 0<Xf := (by decide : 0<(13:ℕ)).trans_le large
  have two : log 2≤log X := by linarith only [L,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  obtain ⟨_,lo,hi⟩ := floorExpLog two
  rw [exp_log Xp] at lo hi
  have xf : |log (Xf:ℝ)-radiusCenter κ B N|≤(K+1)*H N := by
    apply abs_le.mpr
    constructor <;> linarith only [lo,hi,(abs_le.mp cap).1,(abs_le.mp cap).2,H1,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  obtain ⟨loI,hiI,bd,_⟩ := endpoint Xf xp xf
  have lower : exp (-H N)≤d := (exp_le_exp.mpr (by
    change -H N≤ -((rate+ε)*H N)
    nlinarith only [mul_le_mul_of_nonneg_right density (zero_le_one.trans H1),H1])).trans bd
  exact ⟨large,xf,loI,hiI,bd,lower,Wave3GProjectedReferenceRatio.unit e Xf xp,cropped X Xp cap Yhi⟩

end Wave3GBulkRates

#print axioms Wave3GBulkRates.cut
#print axioms Wave3GBulkRates.radius
