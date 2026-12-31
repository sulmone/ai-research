/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedAxisShape
public import RetimedWideOrdinaryGeometryCm
public import RetimedWideScalarBoxCm
public import AuxiliaryCroppedDensity
import all AuxiliaryCroppedDensity

@[expose] public section

/-! Pay the ordinary cropped-cell calibration at the actual wide
smoothness cutoff. Ordinary requests use the sole auxiliary divisor
one, including when the physical field itself is marked. -/
noncomputable section
namespace RetimedWideCroppedAxisCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop workTop rootIdentity)
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open OriginalUniformSignedScales (levelY)
open RetimedWideGeometryCm (degreeRate)
open RetimedWideOrdinaryGeometryCm (Window numerator)
open Wave3GMainRetimedIdealPair (AxisBounds)
open scoped Topology Classical

set_option maxHeartbeats 7300000
set_option maxRecDepth 24000

theorem at_site (rh : RiemannHypothesis) {B W Yc dc K : ℝ}
    (lo : 95/100 ≤ B) (hi : B ≤ 24/25) (geom : Window B W Yc) (cutDegree : 0 < dc)
    (cap : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ q h b : ℕ, ∀ t : ℝ,
      let d := degreeRate B
      let V := alphabet d W N
      let M := height d N
      let e := bits dc Yc N
      let X := outer d N q h b t
      0 < q → 0 < h → (M:ℝ)*(V:ℝ)/8 ≤ h → (h:ℝ) ≤ (M:ℝ)*V →
      (V:ℝ)/2 ≤ b → b ≤ V → 0 ≤ t → t ≤ 1 → log (q:ℝ) ≤ K*H N →
      (47/50:ℝ)*H N ≤ levelY e ∧ levelY e ≤ workScale N ∧ h ≤ N ∧ 2 ≤ X ∧
      (∀ k : ℕ, 0<k → (k:ℝ) ≤ 2*(V:ℝ)^2 → k ≤ N ∧ log (k:ℝ) ≤ 10*levelY e) ∧
      AxisBounds N 0 e X := by
  let d := degreeRate B
  let a := numerator B W
  let z : ℝ := 1/1000
  have Bp := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have dp : 0<d := by unfold d degreeRate; positivity
  have wp := Bp.trans_le geom.wide
  have yp := Bp.trans_le geom.cutoff
  have zp : 0<z := by norm_num [z]
  have aPos : 0<a := add_pos (one_div_pos.mpr dp) (mul_pos dp wp)
  have qOne : (0:ℕ)<1 := by decide
  have center := centerScale d W dp wp
  have error := costScale d K dp
  have little := (workTop.inv_tendsto_atTop.const_mul (2*log 2)).add
    ((AuxiliaryCroppedDensity.cutoffWork dc Yc cutDegree yp).const_mul 256)
  let cropped := fun N => AuxiliaryPrintedEndpoint.center d W N-cost d K N-
    (2*log 2+256*log (alphabet dc Yc N:ℝ))
  have lc := (center.sub error).sub little
  have high := center.add error
  simp only [sub_zero,add_zero,mul_zero] at lc high
  have low : Tendsto (fun N => cropped N/workScale N) atTop (𝓝 a) :=
    lc.congr (fun N => by simp only [cropped, Pi.inv_apply]; ring)
  filter_upwards [
    low.eventually (lt_mem_nhds (sub_lt_self a zp)),
    high.eventually (gt_mem_nhds (lt_add_of_pos_right a zp)),
    (alphabetScale dc Yc cutDegree yp).eventually (lt_mem_nhds (sub_lt_self Yc zp)),
    (alphabetScale dc Yc cutDegree yp).eventually (gt_mem_nhds (lt_add_of_pos_right Yc zp)),
    (alphabetScale d W dp wp).eventually (gt_mem_nhds (lt_add_of_pos_right W zp)),
    AuxiliaryCroppedDensity.endpointDensity rh d W dc Yc K 256 (1/1000)
      dp wp cutDegree yp (by norm_num) (by norm_num),
    RetimedWideScalarBoxCm.geometry lo hi geom.wide geom.cutoff cutDegree geom.lower geom.upper geom.spectral K,
    scaleTop.eventually_ge_atTop (max (2*W+3) (Yc+1)),
    workTop.eventually_gt_atTop 0,timeTop.eventually_ge_atTop 1,
    IntegerInputScales.geometry,eventually_gt_atTop (0:ℕ)]
    with N low high cutLo cutHi volume smooth box rootLarge workPos timeLarge scales Npos
  intro q h b t d' V M e X qp hp hL hU bL bU t0 t1 qcap
  let y := alphabet dc Yc N
  let Y := levelY e
  have timePos : 0<H N := zero_lt_one.trans_le timeLarge
  have rootPos : 0<rootScale N := by
    have b := (le_max_right (2*W+3) (Yc+1)).trans rootLarge
    linarith only [b,yp]
  have pcap : log ((1:ℕ):ℝ) ≤ K*H N := by rw [Nat.cast_one, log_one]; positivity
  obtain ⟨Xpos,Tpos,hN,_,_,_,_,_,_,long⟩ := box q h b 1 t qp qOne hp hL hU bL bU t0 t1 qcap pcap
  simp only [Nat.cast_one, div_one] at Xpos long
  change 0 < X at Xpos
  change 2 ≤ (X/(8*(N.size:ℝ)^11))/(h:ℝ) at long
  have size : (1:ℝ) ≤ N.size := Nat.one_le_cast.mpr (Nat.size_pos.mpr Npos)
  have floorX : 2 ≤ X := by
    have denom : (0:ℝ)<8*(N.size:ℝ)^11 := by positivity
    have long' := (le_div_iff₀ (Nat.cast_pos.mpr hp)).mp long
    have a := (le_div_iff₀ denom).mp (show (2:ℝ)≤X/(8*(N.size:ℝ)^11) by
      have h : (1:ℝ)≤h := Nat.one_le_cast.mpr hp
      linarith only [long',h])
    have base := one_le_pow₀ (n:=11) size
    linarith only [a,base]
  have Ylo : (Yc-z)*H N ≤ Y := ((lt_div_iff₀ timePos).mp cutLo).le
  have Yhi : Y ≤ (Yc+z)*H N := ((div_lt_iff₀ timePos).mp cutHi).le
  have floorY : (47/50:ℝ)*H N ≤ Y := by
    have c := mul_le_mul_of_nonneg_right (show (47/50:ℝ)≤Yc-z by dsimp [z]; linarith only [lo,geom.cutoff]) timePos.le
    exact c.trans Ylo
  have Yp := (mul_pos (by norm_num : (0:ℝ)<47/50) timePos).trans_le floorY
  have Ywork : Y≤workScale N := Yhi.trans
    (mul_le_mul_of_nonneg_right (by dsimp [z]; linarith only [(le_max_right (2*W+3) (Yc+1)).trans rootLarge]) timePos.le)
  have Mpos : 0<M := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no, Nat.cast_zero, zero_mul] at hU
    exact (not_le_of_gt (Nat.cast_pos.mpr hp)) hU
  obtain ⟨_, envelope⟩ := endpoint Npos Mpos qp qOne hp hL hU bL bU t0 t1 qcap pcap
  simp only [Nat.cast_one,div_one] at envelope
  rw [←add_div] at high
  have lowRatio := (le_div_iff₀ yp).mp geom.lower
  have highRatio := (div_le_iff₀ yp).mp geom.upper
  have crop (j : ℕ) (bottom : X/(2*(y:ℝ)^(256:ℝ)) ≤ (j:ℝ)) (top : (j:ℝ)≤ X) :
      0<j ∧ rootScale N≤10*FixedContentBand.index e j 1 ∧
      FixedContentBand.index e j 1≤3*rootScale N ∧
      exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens e j 1 := by
    have yPos : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have denPos : 0<2*(y:ℝ)^(256:ℝ) := mul_pos (by norm_num) (rpow_pos_of_pos yPos _)
    have jpos : 0<(j:ℝ) := (div_pos Xpos denPos).trans_le bottom
    have lowj := log_le_log (div_pos Xpos denPos) bottom
    rw [log_div Xpos.ne' denPos.ne',log_mul (by norm_num) (rpow_pos_of_pos yPos _).ne', log_rpow yPos] at lowj
    have lowx := (abs_le.mp envelope).1
    have highx := (abs_le.mp envelope).2
    have zlo := (lt_div_iff₀ workPos).mp low
    dsimp only [cropped] at zlo
    have zhi := (div_lt_iff₀ workPos).mp high
    have l : (a-z)*workScale N ≤ log (j:ℝ) := by
      change _ < AuxiliaryPrintedEndpoint.center d W N - cost d K N - (2*log 2+256*log (y:ℝ)) at zlo
      linarith only [zlo, lowj, lowx, log_nonneg (by norm_num : (1:ℝ)≤2)]
    have u : log (j:ℝ) ≤ (a+z)*workScale N := by
      change AuxiliaryPrintedEndpoint.center d W N + cost d K N < _ at zhi
      exact (log_le_log jpos top).trans (by linarith only [zhi,highx])
    have lowIndex : rootScale N ≤ 10*FixedContentBand.index e j 1 := by
      unfold FixedContentBand.index
      simp only [Nat.cast_one, div_one]
      change rootScale N≤10*(log (j:ℝ)/Y)
      rw [←mul_div_assoc]
      apply (le_div_iff₀ Yp).mpr
      have b := mul_le_mul_of_nonneg_left Yhi rootPos.le
      have ratioCheck : Yc+z ≤ 10*(a-z) := by
        change Yc+1/1000 ≤ 10*(a-1/1000)
        linarith only [lowRatio,geom.cutoff,lo]
      have enough : (Yc+z)*workScale N ≤ 10*((a-z)*workScale N) := calc
        _ ≤ (10*(a-z))*workScale N := mul_le_mul_of_nonneg_right ratioCheck workPos.le
        _ = _ := by ring
      exact (b.trans_eq (by unfold workScale;ring)).trans
        (enough.trans (mul_le_mul_of_nonneg_left l (by norm_num)))
    have highIndex : FixedContentBand.index e j 1 ≤ 3*rootScale N := by
      unfold FixedContentBand.index
      simp only [Nat.cast_one, div_one]
      change log (j:ℝ)/Y ≤ 3*rootScale N
      apply (div_le_iff₀ Yp).mpr
      have enough : (a+z)*workScale N ≤ (3*(Yc-z))*workScale N :=
        mul_le_mul_of_nonneg_right (by simp only [z]; linarith only [highRatio,geom.cutoff,lo]) workPos.le
      have lift := mul_le_mul_of_nonneg_left Ylo (mul_nonneg (by norm_num : (0:ℝ)≤3) rootPos.le)
      exact (u.trans enough).trans ((by unfold workScale; nlinarith only [lift]) :
        (3*(Yc-z))*workScale N ≤ (3*rootScale N)*Y)
    obtain ⟨_, rate⟩ := smooth q h b 1 t j qp qOne hp hL hU bL bU t0 t1 qcap pcap
      (by simpa only [Nat.cast_one,div_one] using bottom) (by simpa only [Nat.cast_one,div_one] using top)
    rw [Nat.floor_natCast] at rate
    have lowerExp : exp (-(966/1000:ℝ)*H N) ≤ exp (-((a/(3*Yc)+1/1000)*H N)) := by
      apply exp_le_exp.mpr
      have frac : a/(3*Yc) ≤ 24/25 := by rw [show a/(3*Yc)=a/Yc/3 by ring];linarith only [geom.upper]
      have b := mul_le_mul_of_nonneg_right (show a/(3*Yc)+1/1000 ≤ (966/1000:ℝ) by linarith only [frac]) timePos.le
      linarith only [b]
    refine ⟨Nat.cast_pos.mp jpos,lowIndex,highIndex,?_⟩
    unfold FixedContentBand.dens PhysicalSmoothProjection.density
    rw [Nat.cast_one, div_one]
    exact lowerExp.trans rate
  have axis : AxisBounds N 0 e X := by
    constructor
    · intro p pp ph
      have pOne : p=1 := by
        have h : p≤1 := by simpa using ph
        omega
      subst p
      have fl : X/2 ≤ (⌊X⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one X,floorX]
      have ypos : (1:ℝ)≤y := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
      have bot := (div_le_div_of_nonneg_left Xpos.le (by norm_num : (0:ℝ)<2)
        (le_mul_of_one_le_right (by norm_num : (0:ℝ)≤2) (one_le_rpow ypos (by norm_num : (0:ℝ)≤256)))).trans fl
      obtain ⟨_,l,u,_⟩ := crop ⌊X⌋₊ bot (Nat.floor_le Xpos.le)
      exact ⟨l,u⟩
    · intro j p pp ph bottom top
      have pOne : p=1 := by
        have h : p≤1 := by simpa using ph
        omega
      subst p
      obtain ⟨jpos,l,u,d⟩ := crop j bottom top
      exact ⟨jpos,jpos,l,u,d⟩
  refine ⟨floorY,Ywork,hN,floorX,?_,axis⟩
  intro k kp bound
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have capV : log (V:ℝ) ≤ (W+z)*H N := ((div_lt_iff₀ timePos).mp volume).le
  have logK := log_le_log (Nat.cast_pos.mpr kp) bound
  rw [log_mul (by norm_num) (pow_pos Vp 2).ne',log_pow] at logK
  norm_num only [Nat.cast_ofNat] at logK
  have capK : log (k:ℝ) ≤ (2*(W+z)+1)*H N := by
    linarith only [logK,capV,timeLarge,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have shape : 2*(W+z)+1 ≤ rootScale N := by
    dsimp only [z]
    linarith only [(le_max_left (2*W+3) (Yc+1)).trans rootLarge]
  have rootBig : 1 ≤ rootScale N := by
    linarith only [shape, wp, zp]
  have logN : log (N:ℝ) = rootScale N * workScale N := by
    rw [←rootIdentity scales.1 scales.2.1]
  have sizeN : log (k:ℝ) ≤ log (N:ℝ) := by
    rw [logN]
    exact (capK.trans (mul_le_mul_of_nonneg_right shape timePos.le)).trans
      (le_mul_of_one_le_left (by positivity : 0≤workScale N) rootBig)
  have hbound := mul_le_mul_of_nonneg_right
    (show (57/40:ℝ)≤d by dsimp [d,degreeRate];linarith only [lo]) wp.le
  have wbound : 2*(W+z)+1 ≤ 10*(Yc-z) := by
    have pos := one_div_nonneg.mpr dp.le
    dsimp only [a,numerator,d,z] at highRatio pos ⊢
    dsimp only [d] at hbound
    linarith only [highRatio,hbound,pos,lo,geom.cutoff]
  exact ⟨Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr kp) (Nat.cast_pos.mpr Npos)).mp sizeN),
    (capK.trans (mul_le_mul_of_nonneg_right wbound timePos.le)).trans
      (by have b := mul_le_mul_of_nonneg_left Ylo (by norm_num : (0:ℝ)≤10); nlinarith only [b])⟩

end RetimedWideCroppedAxisCm

#print axioms RetimedWideCroppedAxisCm.at_site
