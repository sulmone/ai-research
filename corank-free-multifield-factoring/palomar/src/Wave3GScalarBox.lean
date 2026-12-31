/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPairRates
public import Stage2PhysicalScales

@[expose] public section

noncomputable section
namespace Wave3GScalarBox

open Filter Real Finset IntegerInputScales OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale workTop scaleTop timeTop rootIdentity)
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint AuxiliaryOuterReferences
open OriginalMainOrdinaryWindows
open scoped Topology Classical
set_option maxHeartbeats 4500000

/-- The ordinary Gaussian core uses the real height and ordinary
cutoff of the new source. Its spectral cost and dyadic reference
floor are computed at the same inputs as the positive pair bound. -/
theorem scalarBox (rh : RiemannHypothesis) {κ W a cap ε : ℝ}
    (κ1 : 1<κ) (W0 : (1/2:ℝ)<W) (a0 : (1/2:ℝ)<a) (a1 : a≤1) (cap0 : 0<cap)
    (slack : (1/2:ℝ)≤15*κ*W-18/κ) (eps : 0<ε)
    (rate : (1/κ+κ*W)/(3*a)+ε<1) (room : a/10<1/κ+κ*W) :
    ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) (v : Site (height κ N) (alphabet κ W N)),
      0<q → q≤alphabet κ cap N →
      let X := outer κ N q v.h v.b v.t
      let Y := levelY (bits κ a N)
      let u := log X/Y
      let T := X/(8*(N.size:ℝ)^11)
      let f := smallWidth N.size ⌈u⌉₊
      let d := SmoothRatios.Ψ (alphabet κ a N) X/X
      0<X ∧ 0<T ∧ v.h≤N ∧ (v.h.size:ℝ)≤8*workScale N ∧
      H N≤2*Y ∧ Y≤20*workScale N ∧ rootScale N/10≤u ∧ u≤3*rootScale N ∧
      (workScale N+rootScale N*Y)/10≤15*log X-33*log ((v.h:ℝ)/f) ∧
      GaussianFibres.thetaError (T/v.h)≤1/2 ∧
      4*exp (-H N)≤d ∧ (1/2:ℝ)*exp (-(((1/κ+κ*W)/(3*a)+ε)*H N))≤d := by
  have κ0 : 0<κ := zero_lt_one.trans κ1
  let α := 1/κ+κ*W
  let j := α/(3*a)+ε
  have Wp : 0<W := (by norm_num : (0:ℝ)<1/2).trans W0
  have ap : 0<a := (by norm_num : (0:ℝ)<1/2).trans a0
  have αp : 0<α := add_pos (one_div_pos.mpr κ0) (mul_pos κ0 Wp)
  have rate' : α/(3*a)<1 := by
    change α/(3*a)+ε<1 at rate
    linarith only [rate,eps]
  have αhi : α<3*a := by simpa only [one_mul] using (div_lt_iff₀ (by positivity : 0<3*a)).mp rate'
  have rawLow := (centerScale κ W κ0 Wp).sub (costScale κ (cap+1) κ0)
  have rawHigh := (centerScale κ W κ0 Wp).add (costScale κ (cap+1) κ0)
  rw [sub_zero] at rawLow
  rw [add_zero] at rawHigh
  have Ylim := alphabetScale κ a κ0 ap
  have low := (rawLow.sub (Ylim.const_mul (1/10))).eventually
    (lt_mem_nhds (show 0<α-(1/10)*a by linarith only [room]))
  have high := (rawHigh.sub (Ylim.const_mul 3)).eventually
    (gt_mem_nhds (show α-3*a<0 by linarith only [αhi]))
  have logh := (heightScale κ κ0).add (AuxiliaryCroppedDensity.cutoffWork κ W κ0 Wp)
  rw [add_zero] at logh
  have timeSmall := Ylim.mul timeFraction
  rw [mul_zero] at timeSmall
  let Lh := 1/κ+1
  have LhPos : 0<Lh := by dsimp only [Lh]; positivity
  have gap := sub_pos.mpr rate
  have price := Wave3GPeelingPlane.spectralPrice κ0 Wp ap a1 cap0 slack
  filter_upwards [price,Wave3GPairRates.referenceRate rh κ0 Wp ap cap0 eps,
    low,high, Ylim.eventually (lt_mem_nhds a0),
    timeSmall.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    (alphabetScale κ W κ0 Wp).eventually (lt_mem_nhds W0),
    logh.eventually (gt_mem_nhds (show 1/κ<Lh from lt_add_one _)),
    rawLow.eventually (lt_mem_nhds (half_lt_self αp)),
    workTop.eventually_ge_atTop (6/α),
    timeTop.eventually_ge_atTop (8/(1-j)),timeTop.eventually_gt_atTop 0,
    scaleTop.eventually_ge_atTop (Lh+1), workTop.eventually_ge_atTop 1, geometry,
    OriginalMainOrdinaryWindows.overhead, OriginalUniformGaussianEnvelope.axis (1/20) 256 (by norm_num) (by norm_num),
    eventually_gt_atTop (0:ℕ), (AuxiliaryFieldGeometry.heightTop κ κ0).eventually_gt_atTop 0,
    AuxiliaryPointDensity.cap κ cap κ0 cap0]
    with N spectral ref rateLo rateHi yLo yWork wall hHeight big wide logGap Hp root W1 geo mesh axis Np Mp caps
  intro q v qp capQ X Y u T f d
  have wp : 0<workScale N := zero_lt_one.trans_le W1
  have r0 : 0<rootScale N := by linarith only [root,LhPos]
  have yLower : (1/2:ℝ)*H N≤Y := ((lt_div_iff₀ Hp).mp yLo).le
  have yp : 0<Y := (mul_pos (by norm_num : (0:ℝ)<1/2) Hp).trans_le yLower
  have yUpper : Y≤workScale N := by
    change (Y/H N)*(H N/workScale N)<1 at yWork
    have ident : (Y/H N)*(H N/workScale N)=Y/workScale N := by field_simp [Hp.ne',wp.ne']
    rw [ident] at yWork
    simpa only [one_mul] using ((div_lt_iff₀ wp).mp yWork).le
  have pLog : log ((1:ℕ):ℝ)≤(cap+1)*H N := by
    simpa using mul_nonneg (by linarith only [cap0] : 0≤cap+1) Hp.le
  obtain ⟨Xp,debt⟩ := endpoint Np Mp qp (by decide : 0<(1:ℕ)) v.pos v.low
    (by exact_mod_cast v.high) v.left v.right v.t0 v.t1 (caps q qp capQ) pLog
  simp only [Nat.cast_one,div_one] at Xp debt
  change 0<X at Xp
  change |log X-center κ W N|≤cost κ (cap+1) N at debt
  have XBig : 2≤X := by
    apply (log_le_log_iff (by norm_num : (0:ℝ)<2) Xp).mp
    have A := (div_le_iff₀ αp).mp wide
    rw [←sub_div] at big
    nlinarith only [(lt_div_iff₀ wp).mp big,A,(abs_le.mp debt).1,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have uLo : rootScale N/10≤u := by
    have price : ((1/10:ℝ)*(Y/H N))*workScale N< center κ W N-cost κ (cap+1) N := by
      apply (lt_div_iff₀ wp).mp
      rw [sub_div]
      change 0 < center κ W N/workScale N-cost κ (cap+1) N/workScale N-(1/10:ℝ)*(Y/H N) at rateLo
      linarith only [rateLo]
    have ident : ((1/10:ℝ)*(Y/H N))*workScale N=(rootScale N/10)*Y := by
      unfold workScale
      field_simp [Hp.ne']
    rw [ident] at price
    exact (le_div_iff₀ yp).mpr (by linarith only [price,(abs_le.mp debt).1])
  have uHi : u≤3*rootScale N := by
    have price : center κ W N+cost κ (cap+1) N < (3*(Y/H N))*workScale N := by
      apply (div_lt_iff₀ wp).mp
      rw [add_div]
      change center κ W N/workScale N+cost κ (cap+1) N/workScale N-3*(Y/H N)<0 at rateHi
      linarith only [rateHi]
    have ident : (3*(Y/H N))*workScale N=3*rootScale N*Y := by
      unfold workScale
      field_simp [Hp.ne']
    rw [ident] at price
    exact (div_le_iff₀ yp).mpr (by linarith only [price,(abs_le.mp debt).2])
  have hp : 0<(v.h:ℝ) := Nat.cast_pos.mpr v.pos
  have mp : 0<(height κ N:ℝ) := Nat.cast_pos.mpr Mp
  have vp : 0<(alphabet κ W N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hhi : log (v.h:ℝ)≤Lh*workScale N := by
    have r := log_le_log hp (by exact_mod_cast v.high : (v.h:ℝ)≤(height κ N:ℝ)*(alphabet κ W N:ℝ))
    rw [log_mul mp.ne' vp.ne'] at r
    rw [←add_div] at hHeight
    exact r.trans ((div_lt_iff₀ wp).mp hHeight).le
  have hN : v.h≤N := by
    apply Nat.cast_le.mp ((log_le_log_iff hp (Nat.cast_pos.mpr Np)).mp _)
    rw [←rootIdentity geo.1 geo.2.1]
    exact hhi.trans (mul_le_mul_of_nonneg_right (by linarith only [root]) wp.le)
  have hSmall : (v.h.size:ℝ)≤8*workScale N := by
    have hLo : 1/κ<1 := (div_lt_iff₀ κ0).mpr (by simpa only [one_mul] using κ1)
    have hCap : Lh≤3 := by dsimp only [Lh]; linarith only [hLo]
    exact (logSize v.pos).trans (by nlinarith only [hhi,mul_le_mul_of_nonneg_right hCap wp.le,W1])
  obtain ⟨j2,kp,_,fp,_,Ap,Aprice,_,_⟩ := mesh u uLo uHi
  let A := 512*(N.size:ℝ)^11*(⌈u⌉₊:ℝ)
  have N1 : (1:ℝ)≤N.size := Nat.one_le_cast.mpr (Nat.size_pos.mpr Np)
  have j11 : (N.size:ℝ)≤(N.size:ℝ)^11 := le_self_pow₀ N1 (by decide)
  have smallf : 1/f≤A := by
    change 1 / (1/(128*(N.size:ℝ)*(⌈u⌉₊:ℝ))) ≤ _
    rw [one_div_one_div]
    dsimp only [A]
    exact mul_le_mul_of_nonneg_right (by linarith only [j11,N1]) (Nat.cast_nonneg _)
  have fPrice : log (1/f)≤H N/2 :=
    (log_le_log (one_div_pos.mpr fp) smallf).trans Aprice
  have wL : (1/2:ℝ)*H N≤log (alphabet κ W N:ℝ) := ((lt_div_iff₀ Hp).mp wall).le
  have kBound : 1/f≤8*(alphabet κ W N:ℝ)^2 := by
    apply (log_le_log_iff (one_div_pos.mpr fp) (by positivity)).mp
    rw [log_mul (by norm_num) (pow_ne_zero _ vp.ne'),log_pow,Nat.cast_ofNat]
    linarith only [fPrice,wL,Hp.le,log_nonneg (by norm_num : (1:ℝ)≤8)]
  have spectral' := spectral q qp capQ v (1/f) (one_div_pos.mpr fp) kBound
  rw [one_div,←div_eq_mul_inv] at spectral'
  have Tp : 0<T := div_pos Xp (by positivity)
  have rad : 8*(N.size:ℝ)^11*T=X := by
    dsimp only [T]
    field_simp [show (8*(N.size:ℝ)^11)≠0 by positivity]
  have dY : levelY (2*bits κ a N)=2*Y := by
    simp only [Y,levelY,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul]
    ring
  have sec : (1/20:ℝ)*(ShortDescent.work N+(D N)^(1/3:ℝ)*levelY (2*bits κ a N)) ≤
      (workScale N+rootScale N*Y)/10 := by
    rw [dY]
    change (1/20:ℝ)*(workScale N+rootScale N*(2*Y))≤_
    nlinarith only [wp.le]
  have weak := spectral q qp capQ v 1 zero_lt_one
    (by have h : (1:ℝ)≤alphabet κ W N := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
        nlinarith only [sq_nonneg ((alphabet κ W N:ℝ)-1),h])
  have flat := axis (2*bits κ a N) v.h 1 T 1 v.pos (by decide) Tp zero_lt_one le_rfl
    (by rw [dY]; linarith only [yLower,Hp.le])
    (by rw [rad,Nat.cast_one,log_one,mul_zero,sub_zero,div_one]
        simpa only [mul_one] using sec.trans weak)
  have floorLow := (ref q v qp capQ).1
  have fxPos : 0<(⌊X⌋₊:ℝ) := Nat.cast_pos.mpr (Nat.le_floor XBig |> Nat.zero_lt_two.trans_le)
  have floHalf : X/2≤(⌊X⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one X,XBig]
  simp only [FixedContentBand.dens,PhysicalSmoothProjection.density,Nat.cast_one,div_one] at floorLow
  change exp (-(j*H N))≤SmoothRatios.Ψ (alphabet κ a N) ((⌊X⌋₊:ℕ):ℝ)/((⌊X⌋₊:ℕ):ℝ) at floorLow
  have psi : SmoothRatios.Ψ (alphabet κ a N) ((⌊X⌋₊:ℕ):ℝ)=SmoothRatios.Ψ (alphabet κ a N) X := by
    simp [SmoothRatios.Ψ]
  rw [psi] at floorLow
  have sharp : (1/2:ℝ)*exp (-(j*H N))≤d := (le_div_iff₀ Xp).mpr (by
    have h := mul_le_mul_of_nonneg_left floHalf (exp_pos (-(j*H N))).le
    exact (by convert h using 1; ring : (1/2:ℝ)*exp (-(j*H N))*X≤_).trans ((le_div_iff₀ fxPos).mp floorLow))
  have roomExp : 8≤exp ((1-j)*H N) := by
    have h := (div_le_iff₀ gap).mp logGap
    exact (by nlinarith only [h] : (8:ℝ)≤(1-j)*H N+1).trans (add_one_le_exp _)
  have dFloor : 4*exp (-H N)≤d := by
    have h := mul_le_mul_of_nonneg_right roomExp ((half_pos (exp_pos (-H N))).le)
    have p : exp ((1-j)*H N)*exp (-H N)=exp (-(j*H N)) := by rw [←exp_add]; congr 1; ring
    calc
      _ = 8*(exp (-H N)/2) := by ring
      _ ≤ _ := h
      _ = (1/2:ℝ)*exp (-(j*H N)) := by
        rw [show exp ((1-j)*H N)*(exp (-H N)/2) =
          (1/2:ℝ)*(exp ((1-j)*H N)*exp (-H N)) by ring,p]
      _ ≤ _ := sharp
  exact ⟨Xp,Tp,hN,hSmall,by linarith only [yLower],
    yUpper.trans (by linarith only [wp]),uLo,uHi,spectral',by simpa only [one_mul] using flat.2.2.1,
    dFloor,sharp⟩

end Wave3GScalarBox

#print axioms Wave3GScalarBox.scalarBox
