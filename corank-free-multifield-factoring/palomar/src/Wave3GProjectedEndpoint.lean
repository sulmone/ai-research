/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPairRates
public import OriginalMainProxyRadial
import all OriginalMainProxyRadial

@[expose] public section

noncomputable section
namespace Wave3GProjectedEndpoint

open Filter Real IntegerInputScales OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop)
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open ActualFieldDegree (degree)
open scoped Classical Topology
set_option maxHeartbeats 2100000
set_option maxRecDepth 11000

def radiusCenter (κ W : ℝ) (N : ℕ) : ℝ :=
  center κ W N+log (noise N:ℝ)

theorem radiusCenterScale {κ W : ℝ} (κp : 0<κ) (Wp : 0<W) :
    Tendsto (fun N => radiusCenter κ W N/workScale N) atTop (𝓝 (1/κ+κ*W)) := by
  have h := (centerScale κ W κp Wp).add noiseCost
  rw [add_zero] at h
  exact h.congr (fun N => by unfold radiusCenter;rw [add_div])

/-- A bounded change on the H scale preserves the genuine smooth
density exponent and index range of every projected bulk endpoint. -/
theorem endpoint (rh : RiemannHypothesis) {κ W a ε K : ℝ}
    (κp : 0<κ) (Wp : 0<W) (ap : 0<a) (ep : 0<ε)
    (rangeLow : a/10<1/κ+κ*W) (rangeHigh : 1/κ+κ*W<3*a) :
    ∀ᶠ N : ℕ in atTop,∀x : ℕ,0<x →
      |log (x:ℝ)-radiusCenter κ W N|≤K*H N →
      let u := FixedContentBand.index (bits κ a N) x 1
      let dens := FixedContentBand.dens (bits κ a N) x 1
      let rate := (1/κ+κ*W)/(3*a)
      rootScale N≤10*u ∧ u≤3*rootScale N ∧
      exp (-((rate+ε)*H N))≤dens ∧ dens≤exp (-((rate-ε)*H N)) := by
  let α := 1/κ+κ*W
  have α0 : 0<α := add_pos (one_div_pos.mpr κp) (mul_pos κp Wp)
  let L₀ N := radiusCenter κ W N-K*H N
  let U₀ N := radiusCenter κ W N+K*H N
  have low : Tendsto (fun N => L₀ N/workScale N) atTop (𝓝 α) := by
    have s := (radiusCenterScale κp Wp).sub (timeFraction.const_mul K)
    simp only [mul_zero,sub_zero] at s
    exact s.congr (fun N => by dsimp only [L₀];rw [sub_div,mul_div_assoc])
  have high : Tendsto (fun N => U₀ N/workScale N) atTop (𝓝 α) := by
    have s := (radiusCenterScale κp Wp).add (timeFraction.const_mul K)
    simp only [mul_zero,add_zero] at s
    exact s.congr (fun N => by dsimp only [U₀];rw [add_div,mul_div_assoc])
  have Ylim := alphabetScale κ a κp ap
  have den := Link23AsymptoticClosure.uniform_residual_prefix rh α0 ap ep L₀ U₀ (bits κ a)
    low high Ylim
  have lower := (low.sub (Ylim.div_const 10)).eventually
    (lt_mem_nhds (show 0<α-a/10 by linarith only [rangeLow]))
  have upper := (high.sub (Ylim.const_mul 3)).eventually
    (gt_mem_nhds (show α-3*a<0 by linarith only [rangeHigh]))
  filter_upwards [den,lower,upper,Ylim.eventually (lt_mem_nhds ap),workTop.eventually_gt_atTop 0,
    timeTop.eventually_gt_atTop 0] with N den lo hi yp wp hp
  intro x xp cap u dens rate
  have bottom : L₀ N≤log (x:ℝ) := by dsimp only [L₀];linarith only [(abs_le.mp cap).1]
  have top : log (x:ℝ)≤U₀ N := by dsimp only [U₀];linarith only [(abs_le.mp cap).2]
  have Yp : 0<levelY (bits κ a N) := by simpa only [levelY,alphabet,zero_mul] using (lt_div_iff₀ hp).mp yp
  have eq₁ : (log (alphabet κ a N:ℝ)/H N/10)*workScale N =
      rootScale N*levelY (bits κ a N)/10 := by
    change (levelY (bits κ a N)/H N/10)*workScale N=_
    rw [show workScale N=rootScale N*H N from rfl]
    field_simp [hp.ne']
  have eq₂ : (3*(log (alphabet κ a N:ℝ)/H N))*workScale N =
      3*rootScale N*levelY (bits κ a N) := by
    change (3*(levelY (bits κ a N)/H N))*workScale N=_
    rw [show workScale N=rootScale N*H N from rfl]
    field_simp [hp.ne']
  have lo' := mul_lt_mul_of_pos_right lo wp
  have hi' := mul_lt_mul_of_pos_right hi wp
  change (0:ℝ)*workScale N < (L₀ N/workScale N-log (alphabet κ a N:ℝ)/H N/10)*workScale N at lo'
  change (U₀ N/workScale N-3*(log (alphabet κ a N:ℝ)/H N))*workScale N < (0:ℝ)*workScale N at hi'
  rw [zero_mul,sub_mul,div_mul_cancel₀ _ wp.ne',eq₁] at lo'
  rw [zero_mul,sub_mul,div_mul_cancel₀ _ wp.ne',eq₂] at hi'
  have uLow : rootScale N≤10*u := by
    change rootScale N≤10*(log ((x:ℝ)/((1:ℕ):ℝ))/levelY (bits κ a N))
    rw [Nat.cast_one,div_one,←mul_div_assoc,le_div_iff₀ Yp]
    linarith only [lo',bottom]
  have uHigh : u≤3*rootScale N := by
    change log ((x:ℝ)/((1:ℕ):ℝ))/levelY (bits κ a N)≤3*rootScale N
    rw [Nat.cast_one,div_one,div_le_iff₀ Yp]
    linarith only [hi',top]
  obtain ⟨dL,dU⟩ := den _ (Nat.cast_pos.mpr xp) bottom top
  exact ⟨uLow,uHigh,by
    simpa only [dens,rate,α,FixedContentBand.dens,PhysicalSmoothProjection.density,Nat.cast_one,div_one,neg_mul]
      using And.intro dL dU⟩

/-- Exponential projection and division costs may change the outer
radius by a fixed multiple of H in its logarithm. Every retained
reflected node still has the ordinary signed arithmetic density. -/
theorem cropped (rh : RiemannHypothesis) {κ W a ε K : ℝ}
    (κp : 0<κ) (Wp : 0<W) (ap : 0<a) (ep : 0<ε)
    (rangeLow : a/10<1/κ+κ*W) (rangeHigh : 1/κ+κ*W<3*a)
    (density : (1/κ+κ*W)/(3*a)+ε≤966/1000) :
    ∀ᶠ N : ℕ in atTop,∀ X : ℝ,0<X → |log X-radiusCenter κ W N|≤K*H N →
      levelY (bits κ a N)≤2*H N →
      ∀ x : ℕ,X/(2*(((2^(bits κ a N):ℕ):ℝ)^(256:ℝ)))≤x → (x:ℝ)≤X →
      let u := FixedContentBand.index (bits κ a N) x 1
      0<x ∧ rootScale N≤10*u ∧ u≤3*rootScale N ∧
        exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens (bits κ a N) x 1 := by
  filter_upwards [endpoint rh (K:=K+514) κp Wp ap ep rangeLow rangeHigh,
    timeTop.eventually_ge_atTop 1] with N endpoints hp
  intro X Xp cap yHi x low high u
  have y : 0<((2^(bits κ a N):ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have yp : 0<((2^(bits κ a N):ℕ):ℝ)^(256:ℝ) := rpow_pos_of_pos y _
  have two : 0<2*(((2^(bits κ a N):ℕ):ℝ)^(256:ℝ)) := mul_pos (by norm_num) yp
  have xp : 0<(x:ℝ) := (div_pos Xp two).trans_le low
  have lo := log_le_log (div_pos Xp two) low
  have hi := log_le_log xp high
  have l2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  rw [log_div Xp.ne' two.ne',log_mul (by norm_num) yp.ne',log_rpow y] at lo
  change log X-(log 2+256*log ((2^(bits κ a N):ℕ):ℝ))≤log (x:ℝ) at lo
  change log ((2^(bits κ a N):ℕ):ℝ)≤2*H N at yHi
  have charge : |log (x:ℝ)-radiusCenter κ W N|≤(K+514)*H N := by
    apply abs_le.mpr
    constructor <;> nlinarith only [(abs_le.mp cap).1,(abs_le.mp cap).2,lo,hi,yHi,l2,hp]
  obtain ⟨uL,uH,dL,_⟩ := endpoints x (Nat.cast_pos.mp xp) charge
  refine ⟨Nat.cast_pos.mp xp,uL,uH,?_⟩
  rw [←neg_mul] at dL
  exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg density) (zero_le_one.trans hp))).trans dL

/-- The genuine outer radius and its projected versions share a
bounded logarithmic envelope after including the sampler noise term
in the center. The half-box and strip losses are charged explicitly. -/
theorem radius_envelope {κ W Kq Kl : ℝ} (κp : 0<κ) (κ2 : κ<2) :
    ∀ᶠ N : ℕ in atTop,∀q : ℕ,0<q → log (q:ℝ)≤Kq*H N →
    ∀ v : AuxiliaryOuterReferences.Site (height κ N) (alphabet κ W N),
    ∀ L : ℝ,0<L → |log L|≤Kl*H N →
    let X := outer κ N q v.h v.b v.t/L
    0<X ∧ |log X-radiusCenter κ W N|≤(Kq+Kl+45)*H N := by
  have dlim := ((ActualFieldDegree.scale κp).1).eventually (gt_mem_nhds κ2)
  filter_upwards [dlim,OriginalMainProxyRadial.sizePrice,geometry,IntegerInputScales.schedule 2,
    scaleTop.eventually_gt_atTop 0,timeTop.eventually_ge_atTop 1,
    InputDegreeScale.sizeTop.eventually_ge_atTop 1,
    (AuxiliaryFieldGeometry.heightTop κ κp).eventually_gt_atTop 0] with
    N dLim size geo sched ap H1 jn hm
  intro q qp qLog v L Lp Llog X
  let d := degree κ N
  let M := height κ N
  let V := alphabet κ W N
  let R := ‖EvaluationPlane.row d v.t‖
  have d3 : 3≤d := (ActualFieldDegree.rounding _).2.1
  have dp : 0<d := (by decide : 0<3).trans_le d3
  have dr : (1:ℝ)≤d := Nat.one_le_cast.mpr dp
  have dj := (div_lt_iff₀ ap).mp dLim
  have aH : rootScale N≤H N := le_mul_of_one_le_right ap.le geo.2.1
  have dH : (d:ℝ)≤2*H N := dj.le.trans (mul_le_mul_of_nonneg_left aH (by norm_num))
  have m0 : 0<(M:ℝ) := Nat.cast_pos.mpr hm
  have v0 : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have b0 : 0<(v.b:ℝ) := (half_pos v0).trans_le v.left
  have h0 : 0<(v.h:ℝ) := Nat.cast_pos.mpr v.pos
  have j0 : 0<(N.size:ℝ) := Nat.cast_pos.mpr jn
  have ns0 : 0<(noise N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have r1 : 1≤R := FifthHighEndpoint.rowLower dp v.t
  have rp := zero_lt_one.trans_le r1
  have ru := FifthHighEndpoint.rowUpper dp v.t0 v.t1
  have hlow := log_le_log (div_pos (mul_pos m0 v0) (by norm_num : (0:ℝ)<8)) v.low
  have hhigh := log_le_log h0 (show (v.h:ℝ)≤(M:ℝ)*V by exact_mod_cast v.high)
  rw [log_div (mul_pos m0 v0).ne' (by norm_num),log_mul m0.ne' v0.ne'] at hlow
  rw [log_mul m0.ne' v0.ne'] at hhigh
  have b1 := log_le_log (half_pos v0) v.left
  rw [log_div v0.ne' (by norm_num)] at b1
  have b2 := log_le_log b0 (Nat.cast_le.mpr v.right)
  have blo := mul_le_mul_of_nonneg_left b1 (sub_nonneg.mpr dr)
  have bhi := mul_le_mul_of_nonneg_left b2 (sub_nonneg.mpr dr)
  have rl := log_nonneg r1
  have rh := (log_le_log rp ru).trans (log_le_sub_one_of_pos (zero_lt_one.trans_le dr))
  have l2 := log_nonneg (by norm_num : (1:ℝ)≤2)
  have l8 := log_nonneg (by norm_num : (1:ℝ)≤8)
  have l2u := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have l8u := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  have ql := log_nonneg (Nat.one_le_cast.mpr qp)
  have jl := log_nonneg (Nat.one_le_cast.mpr jn)
  have ju := (log_le_log j0 size).trans_eq (log_exp _)
  have L1 := (by norm_num : (1:ℝ)≤16).trans sched.2.1
  have LH := (le_self_pow₀ L1 (by decide : 16≠0)).trans sched.2.2.2.2.2.2.1
  have outerPos : 0<outer κ N q v.h v.b v.t := by
    dsimp only [outer]
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
      (pow_pos j0 11)) ns0) h0) (pow_pos b0 _)) rp) q0
  refine ⟨div_pos outerPos Lp,?_⟩
  have formula : log X=log 8+11*log (N.size:ℝ)+log (noise N:ℝ)+log (v.h:ℝ)+
      ((d:ℝ)-1)*log (v.b:ℝ)+log R-log (q:ℝ)-log L := by
    have c1 := mul_pos (by norm_num : (0:ℝ)<8) (pow_pos j0 11)
    have c2 := mul_pos c1 ns0
    have c3 := mul_pos c2 h0
    have c4 := mul_pos c3 (pow_pos b0 (d-1))
    have c5 := mul_pos c4 rp
    dsimp only [X]
    rw [log_div outerPos.ne' Lp.ne']
    change log (8*(N.size:ℝ)^11*(noise N:ℝ)*v.h*(v.b:ℝ)^(d-1)*R/q)-log L=_
    rw [log_div c5.ne' q0.ne',log_mul c4.ne' rp.ne',
      log_mul c3.ne' (pow_pos b0 _).ne',log_mul c2.ne' h0.ne',log_mul c1.ne' ns0.ne',
      log_mul (by norm_num) (pow_pos j0 _).ne',log_pow,log_pow]
    rw [Nat.cast_sub dp]
    norm_num only [Nat.cast_ofNat]
  rw [formula]
  change |log 8+11*log (N.size:ℝ)+log (noise N:ℝ)+log (v.h:ℝ)+
      ((d:ℝ)-1)*log (v.b:ℝ)+log R-log (q:ℝ)-log L-
        (log (M:ℝ)+(d:ℝ)*log (V:ℝ)+log (noise N:ℝ))|≤_
  have two : ((d:ℝ)-1)*log 2≤2*H N := by
    rw [mul_comm]
    exact (mul_le_mul l2u (show (d:ℝ)-1≤2*H N by linarith only [dH]) (sub_nonneg.mpr dr)
      (by norm_num : (0:ℝ)≤2-1)).trans_eq (by ring)
  apply abs_le.mpr
  constructor <;> linarith only [hlow,hhigh,blo,bhi,rl,rh,dH,two,l2,l8,l8u,ql,qLog,jl,ju,LH,H1,
    (abs_le.mp Llog).1,(abs_le.mp Llog).2]

end Wave3GProjectedEndpoint

#print axioms Wave3GProjectedEndpoint.cropped

#print axioms Wave3GProjectedEndpoint.radius_envelope
