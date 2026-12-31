/- SPDX-License-Identifier: MIT
Brown's OriginalMainNearScale.capFromIndices, adapted for the lower cutoff.

MIT License

Copyright (c) 2026 Adam Brown

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import OriginalMainNearScale
import all OriginalMainNearScale

@[expose] public section

noncomputable section
namespace Wave3GPositiveRows

open Filter Real Finset IntegerInputScales OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open PhysicalCentralRows PhysicalPointTest
open FifthWindowCase MainInternalRational MainInternalPhysicalEndpoint FifthIncomingNormalization
open OriginalMainCalibration SignedPhysicalScore
open scoped Topology Classical
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

/-- Brown's positive central-row bound at any cutoff between half the time
scale and half the work scale. The larger dummy cutoff supplies only
the polynomial bit bounds. All arithmetic tests use the actual cutoff. -/
theorem capFromIndices (T ω : ℝ) (P₀ : ℕ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(e ep h K X len : ℕ) (G : ℝ) (o : Mode e ep ω ω0),
    0<h → h≤N → 0<K → K≤N → 13≤X → 0<G →
    let Y := levelY ep
    let u := FixedContentBand.index ep X o.edge
    let γ := tilt ep u
    let d := ref o.ask X h
    (1/2:ℝ)*H N≤Y → 2*Y≤workScale N → rootScale N≤10*u → u≤3*rootScale N →
    (∀p : ℕ,0<p → p≤2^e → log (p:ℝ)≤7*Y) → exp (-H N)≤d →
    log G≤2048*Y → log (K:ℝ)≤10*Y → rootScale N*Y≤2048*log (len:ℝ) →
    64≤ep ∧ AllAnglePointCount.ready o.ask T P₀ h K X len G γ ∧
    AllAnglePointCount.cap o.ask h K X G γ≤(D N)^(300000:ℝ)*d := by
  obtain ⟨J,_,numeric⟩ := across 2048 2 (by norm_num) (by norm_num)
  let F := 112*(exp 5/ω)
  filter_upwards [saddleScale 2048 T (by norm_num),numeric,integerCaps 2048 F (by norm_num),
    scaleTop.eventually_ge_atTop 1000,Dtop.eventually_ge_atTop 120,geometry,
    bandRoom 2048 (by norm_num) P₀,timeTop.eventually_ge_atTop 100]
    with N saddle data caps big D120 geo bandReq bigH
  intro e ep h K X len G o hp hN Kp KN X13 Gp Y u γ d Ylo Yhi uL uU plog dL Glog Klog long
  let a := rootScale N
  have x0 : 0<X := (by decide : 0<(13:ℕ)).trans_le X13
  have u8 : 8≤u := by linarith only [big,uL]
  have up := (by norm_num : (0:ℝ)<8).trans_le u8
  have Y1 : 1≤Y := by linarith only [Ylo,bigH]
  have Yp := zero_lt_one.trans_le Y1
  have YL : H N≤2048*levelY ep := by change H N≤2048*Y;linarith only [Ylo,Y1]
  have YU : levelY ep≤2048*ShortDescent.work N := by
    change Y≤2048*workScale N
    linarith only [Yhi,Y1]
  have uLow : a≤2048*u := by linarith only [uL,up]
  have uUp : u≤2048*a := by linarith only [uU,big]
  have prices := data ep u uLow uUp YL
  obtain ⟨wide,_,_,_,_,_,_⟩ := saddle ep u uLow uUp YL YU
  have parent (p : ℕ) (pj : p∈parents o.ask h) : AllAnglePointCount.Parameters T G γ ep X p := by
    let v := FixedContentBand.index ep X p
    have pBound : u≤v ∧ v≤2*u := by
      cases o with
      | ordinary =>
        have a : p=1 := by simpa [Mode.ask,parents] using pj
        subst p
        exact ⟨le_rfl,by change u≤2*u;linarith only [up]⟩
      | octave P w lo hi wt =>
        exact bandIndices x0 ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo)
          (mem_filter.mp pj).1 Y1 ((by norm_num : (1:ℝ)≤8).trans u8)
    have vL : a≤2048*v := uLow.trans (mul_le_mul_of_nonneg_left pBound.1 (by norm_num))
    have vH : v≤2048*a := by linarith only [pBound.2,uU,big]
    obtain ⟨_,old,vLow,vHigh,_,_,slope⟩ := saddle ep v vL vH YL YU
    have vp := up.trans_le pBound.1
    have vLg : TiltedPrimeBand.L v≤2*TiltedPrimeBand.L u := by
      have a := log_le_log (mul_pos (by norm_num) vp) (mul_le_mul_of_nonneg_left pBound.2 (by norm_num : (0:ℝ)≤8))
      change TiltedPrimeBand.L v≤log (8*(2*u)) at a
      rw [show 8*(2*u)=2*(8*u) by ring,log_mul (by norm_num) (mul_pos (by norm_num) up).ne'] at a
      change TiltedPrimeBand.L v≤log 2+TiltedPrimeBand.L u at a
      have c := log_le_log (by norm_num : (0:ℝ)<2) (show 2≤8*u by linarith only [u8])
      change log 2≤TiltedPrimeBand.L u at c
      linarith only [a,c]
    have shift : log G≤levelY ep*(TiltedPrimeBand.L v)^5/2 := (prices.shift G Glog).trans (by
      have c := log_le_log (mul_pos (by norm_num) up) (mul_le_mul_of_nonneg_left pBound.1 (by norm_num : (0:ℝ)≤8))
      have l0 : 0≤TiltedPrimeBand.L u := log_nonneg (by change (1:ℝ)≤8*u;linarith only [u8])
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0 c 5) Yp.le) (by norm_num))
    have id : v*Y=log ((X:ℝ)/p) := div_mul_cancel₀ _ Yp.ne'
    change (1-SmoothRatios.saddle ep (v*Y))*Y≤_ at slope
    rw [id] at slope
    refine ⟨old,vLow,vHigh,shift,?_⟩
    change 1-SmoothRatios.saddle ep (log ((X:ℝ)/p))≤64*TiltedPrimeBand.L u/Y
    exact (le_div_iff₀ Yp).mpr (slope.trans (by linarith only [vLg]))
  have wN : workScale N≤log (N:ℝ) := by
    have eq := ShortDescent.workIdentity N (zero_lt_one.trans_le geo.1) (zero_lt_one.trans_le geo.2.1)
    rw [←eq]
    exact le_mul_of_one_le_left (Yp.le.trans (by linarith only [Yhi,Yp] : Y≤workScale N)) (one_le_rpow geo.1 (by norm_num))
  have double : levelY (2*ep) = 2*Y := by
    simp only [Y,levelY,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul]
    ring
  have lowDouble : (24/25:ℝ)*H N≤levelY (2*ep) := by
    rw [double]
    linarith only [Ylo,bigH]
  obtain ⟨per,bitsDouble,coef,_⟩ := caps (2*ep) u uLow prices.comparable.upper u8
    lowDouble (double.symm ▸ Yhi)
  have ybits : ((((2^ep:ℕ).log2+2:ℕ):ℝ))≤u^4 := by
    have L (d : ℕ) : Nat.log2 (2^d)=d := by
      rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]
    rw [L] at bitsDouble ⊢
    exact (Nat.cast_le.mpr (show ep + 2 ≤ 2*ep + 2 by omega)).trans bitsDouble
  have ready : AllAnglePointCount.ready o.ask T P₀ h K X len G γ := by
    cases o with
    | ordinary => exact parent 1 (by simp [Mode.ask,parents])
    | octave P w lo hi wt =>
      have pp : 0<2*P := Nat.mul_pos (by decide) ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo)
      have lenp : 0<len := by
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero,mul_zero] at long
        exact (not_le_of_gt (mul_pos (by linarith only [big] : 0<a) Yp)) long
      have data := bandReq ep h K P len YL hp hN Kp lo lenp
        (by change _≤2048*Y;linarith only [Klog,Yp.le])
        (by change _≤2048*Y;linarith only [plog (2*P) pp hi,Yp.le]) long
      exact ⟨data.1,data.2.1,data.2.2,fun p pj => parent p pj⟩
  have hbits := per h hp hN
  have kbits := per K Kp KN
  have factor : AllAnglePointCount.factor o.ask K≤2*u^8 := by
    have u1 : 1≤u := (by norm_num : (1:ℝ)≤8).trans u8
    cases o with
    | ordinary =>
      change 1≤2*u^8
      linarith only [one_le_pow₀ (n := 8) u1]
    | octave P w lo hi wt =>
      have pp : 0<2*P := Nat.mul_pos (by decide) ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo)
      have pwork := (plog (2*P) pp hi).trans (mul_le_mul_of_nonneg_left ((by linarith only [Yhi,Yp] : Y≤workScale N).trans wN) (by norm_num : (0:ℝ)≤7))
      have mult0 : 0≤CompleteBandMoment.multiplier P ω := by
        unfold CompleteBandMoment.multiplier
        exact mul_nonneg (mul_nonneg (by norm_num) (log_natCast_nonneg _)) (div_nonneg (exp_pos _).le ω0.le)
      have mult : CompleteBandMoment.multiplier P ω≤u^4 := by
        have t := mul_le_mul_of_nonneg_right pwork (mul_nonneg (by norm_num : (0:ℝ)≤16) (div_nonneg (exp_pos 5).le ω0.le))
        unfold CompleteBandMoment.multiplier
        dsimp only [F] at coef
        linarith only [t,coef]
      have go := mul_le_mul kbits mult mult0 (pow_nonneg up.le 4)
      change 1+(K.size:ℝ)*CompleteBandMoment.multiplier P ω≤2*u^8
      nlinarith only [go,one_le_pow₀ (n := 8) u1]
  have tiltCap := prices.cap G Gp Glog
  have d0 := (exp_pos _).le.trans dL
  have u1 : 1≤u := (by norm_num : (1:ℝ)≤8).trans u8
  have hK := mul_le_mul hbits kbits (Nat.cast_nonneg K.size) (pow_nonneg up.le 4)
  have simple : (1+4*((2^ep).log2+2:ℕ):ℝ)≤5*u^4 := by linarith only [ybits,one_le_pow₀ (n := 4) u1]
  have hK' : ScalarPopulations.loss h K≤2*u^8 := by unfold ScalarPopulations.loss;nlinarith only [hK]
  have cap0 : AllAnglePointCount.cap o.ask h K X G γ≤120*u^(power 2048+20)*d := by
    have f0 : 0≤AllAnglePointCount.factor o.ask K := by
      cases o with
      | ordinary => exact zero_le_one
      | octave P w lo hi wt =>
        change 0≤1+(K.size:ℝ)*CompleteBandMoment.multiplier P ω
        unfold CompleteBandMoment.multiplier
        exact add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
          (mul_nonneg (by norm_num) (log_natCast_nonneg _)) (div_nonneg (exp_pos _).le ω0.le)))
    have f := mul_le_mul_of_nonneg_right factor d0
    have l0 : 0≤(1+4*((2^ep).log2+2:ℕ):ℝ) := add_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have t := mul_le_mul tiltCap simple l0 (rpow_nonneg up.le (power 2048))
    have b := mul_le_mul (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ)≤6)) f
      (mul_nonneg f0 d0) (mul_nonneg (by norm_num) (mul_nonneg (rpow_nonneg up.le (power 2048)) (mul_nonneg (by norm_num) (pow_nonneg up.le 4))))
    have c := mul_le_mul hK' b (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (rpow_nonneg Gp.le _) l0)) (mul_nonneg f0 d0))
      (mul_nonneg (by norm_num) (pow_nonneg up.le _))
    calc
      _ ≤ _ := by simpa only [AllAnglePointCount.cap,PhysicalContentSource.inflation,mul_assoc] using c
      _ = _ := by
        have eq : u^(20:ℝ)=u^(20:ℕ) := by rw [←rpow_natCast];norm_num
        rw [rpow_add up,eq]
        ring
  refine ⟨wide,ready,cap0.trans ?_⟩
  have q := rpow_le_rpow up.le prices.comparable.upper (show 0≤power 2048+20 by norm_num [power])
  have price := mul_le_mul D120 q (rpow_nonneg up.le (power 2048+20)) (zero_le_one.trans geo.1)
  have res := mul_le_mul_of_nonneg_right price d0
  apply res.trans
  rw [show D N*(D N)^(power 2048+20)=(D N)^(1+(power 2048+20)) by
    rw [rpow_add (zero_lt_one.trans_le geo.1) 1 _,rpow_one]]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le geo.1 (by norm_num [power])) d0


end Wave3GPositiveRows

#print axioms Wave3GPositiveRows.capFromIndices
