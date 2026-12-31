/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideCroppedAxisCm

@[expose] public section

/-! Cropped scalar saddle and density on the reached wide axis after
division by any parent in the entered octave envelope. -/
noncomputable section
namespace RetimedWideOctaveAxisCm

open Filter Real IntegerInputScales ActualFieldDegree
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open OriginalUniformSignedScales (levelY)
open FifthOwnRationalPopulation (rootScale workScale workTop scaleTop timeTop)
open RetimedWideGeometryCm (degreeRate)
open RetimedWideOrdinaryGeometryCm (Window numerator)
open Wave3GMainRetimedIdealPair (AxisBounds)
open scoped Topology

set_option maxRecDepth 19000
set_option maxHeartbeats 7800000

theorem at_site (rh : RiemannHypothesis) {β W Yc dc K : ℝ}
    (lo : 95/100≤β) (hi : β≤24/25) (geom : Window β W Yc) (cutDegree : 0<dc) (cap : 0≤K) :
    ∀ᶠ N : ℕ in atTop, ∀ q h b : ℕ, ∀ t : ℝ, ∀ e : ℕ,
      let d := degreeRate β
      let V := alphabet d W N
      let M := height d N
      let e' := bits dc Yc N
      let X := outer d N q h b t
      0<q → 0<h → (M:ℝ)*(V:ℝ)/8≤h → (h:ℝ)≤(M:ℝ)*V →
      (V:ℝ)/2≤b → b≤V → 0≤t → t≤1 → log (q:ℝ)≤K*H N →
      (∀ p : ℕ,0<p → p≤2^e → log (p:ℝ)≤K*H N) → AxisBounds N e e' X := by
  let d := degreeRate β
  let a := numerator β W
  let z : ℝ := 1/1000
  have Bp := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have dp : 0<d := by unfold d degreeRate; positivity
  have wp := Bp.trans_le geom.wide
  have yp := Bp.trans_le geom.cutoff
  have zp : 0<z := by norm_num [z]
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
  filter_upwards [low.eventually (lt_mem_nhds (sub_lt_self a zp)),
    high.eventually (gt_mem_nhds (lt_add_of_pos_right a zp)),
    (alphabetScale dc Yc cutDegree yp).eventually (lt_mem_nhds (sub_lt_self Yc zp)),
    (alphabetScale dc Yc cutDegree yp).eventually (gt_mem_nhds (lt_add_of_pos_right Yc zp)),
    AuxiliaryCroppedDensity.endpointDensity rh d W dc Yc K 256 (1/1000)
      dp wp cutDegree yp (by norm_num) (by norm_num),
    RetimedWideCroppedAxisCm.at_site rh lo hi geom cutDegree cap,
    (AuxiliaryFieldGeometry.heightTop d dp).eventually_gt_atTop 0,
    scaleTop.eventually_gt_atTop 0,workTop.eventually_ge_atTop 1000,
    timeTop.eventually_ge_atTop 1000,eventually_gt_atTop (0:ℕ)] with
    N low high cutLo cutHi smooth plain Mpos rootPos workLarge timeLarge Npos
  intro q h b t e d' V M e' X qp hp hL hU bL bU t0 t1 qcap parents
  let y := alphabet dc Yc N
  let Y := levelY e'
  have timePos : 0<H N := (by norm_num : (0:ℝ)<1000).trans_le timeLarge
  have workPos : 0<workScale N := (by norm_num : (0:ℝ)<1000).trans_le workLarge
  have X2 : 2≤X := (plain q h b t qp hp hL hU bL bU t0 t1 qcap).2.2.2.1
  have Xpos := zero_lt_two.trans_le X2
  have Ylo : (Yc-z)*H N ≤ Y := ((lt_div_iff₀ timePos).mp cutLo).le
  have Yhi : Y ≤ (Yc+z)*H N := ((div_lt_iff₀ timePos).mp cutHi).le
  have Yp : 0<Y := (mul_pos (show 0<Yc-z by dsimp only [z]; linarith only [lo,geom.cutoff]) timePos).trans_le Ylo
  have yPos : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have yOne : (1:ℝ)≤y := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  rw [←add_div] at high
  have ratioL := (le_div_iff₀ yp).mp geom.lower
  have ratioU := (div_le_iff₀ yp).mp geom.upper
  have crop (j p : ℕ) (pp : 0<p) (lim : p≤2^e)
      (lower : X/(2*(y:ℝ)^(256:ℝ))≤(j:ℝ)) (upper : (j:ℝ)≤X) :
      0<j ∧ p≤j ∧ rootScale N≤10*FixedContentBand.index e' j p ∧
      FixedContentBand.index e' j p≤3*rootScale N ∧
      exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens e' j p := by
    let J := (j:ℝ)/p
    have pPos : 0<(p:ℝ) := Nat.cast_pos.mpr pp
    have jPos : 0<(j:ℝ) := (div_pos Xpos (mul_pos (by norm_num) (rpow_pos_of_pos yPos _))).trans_le lower
    have Jpos : 0<J := div_pos jPos pPos
    have below : X/(p:ℝ)/(2*(y:ℝ)^(256:ℝ))≤J := by
      rw [div_div, mul_comm (p:ℝ),←div_div]
      exact div_le_div_of_nonneg_right lower pPos.le
    have above : J≤X/(p:ℝ) := div_le_div_of_nonneg_right upper pPos.le
    obtain ⟨_,rad⟩ := endpoint Npos Mpos qp pp hp hL hU bL bU t0 t1 qcap (parents p pp lim)
    change |log (X/(p:ℝ))-AuxiliaryPrintedEndpoint.center d W N|≤cost d K N at rad
    have zlo := (lt_div_iff₀ workPos).mp low
    have zhi := (div_lt_iff₀ workPos).mp high
    dsimp only [cropped] at zlo
    have logLow := log_le_log (div_pos (div_pos Xpos pPos)
      (mul_pos (by norm_num) (rpow_pos_of_pos yPos _))) below
    rw [log_div (div_pos Xpos pPos).ne' (by positivity),
      log_mul (by norm_num) (rpow_pos_of_pos yPos _).ne',log_rpow yPos] at logLow
    have l : (a-z)*workScale N ≤ log J := by
      linarith only [zlo,logLow,(abs_le.mp rad).1,log_nonneg (by norm_num : (1:ℝ)≤2)]
    have boundTop : log (X/(p:ℝ))≤cost d K N+AuxiliaryPrintedEndpoint.center d W N :=
      sub_le_iff_le_add.mp (abs_le.mp rad).2
    have u : log J≤(a+z)*workScale N :=
      (log_le_log Jpos above).trans (boundTop.trans ((add_comm _ _).le.trans zhi.le))
    have lowIndex : rootScale N≤10*FixedContentBand.index e' j p := by
      change rootScale N≤10*(log J/Y)
      rw [←mul_div_assoc]
      apply (le_div_iff₀ Yp).mpr
      have b := mul_le_mul_of_nonneg_left Yhi rootPos.le
      have ratio : Yc+z≤10*(a-z) := by dsimp only [z]; linarith only [ratioL,lo,geom.cutoff]
      have cost := mul_le_mul_of_nonneg_right ratio workPos.le
      have e : (Yc+z)*workScale N≤10*log J := by linarith only [cost,l]
      exact (b.trans_eq (by unfold workScale; ring)).trans e
    have highIndex : FixedContentBand.index e' j p≤3*rootScale N := by
      change log J/Y≤3*rootScale N
      apply (div_le_iff₀ Yp).mpr
      have ratio : a+z≤3*(Yc-z) := by dsimp only [z]; linarith only [ratioU,lo,geom.cutoff]
      have enough := u.trans (mul_le_mul_of_nonneg_right ratio workPos.le)
      exact enough.trans ((mul_le_mul_of_nonneg_left Ylo (mul_nonneg (by norm_num) rootPos.le)).trans_eq'
        (by unfold workScale; ring))
    have Jtwo : 2≤J := by
      have aa : (1/2:ℝ)≤a-z := by dsimp only [z]; linarith only [ratioL,lo,geom.cutoff]
      have b := mul_le_mul_of_nonneg_right aa workPos.le
      apply (log_le_log_iff (by norm_num : (0:ℝ)<2) Jpos).mp
      have log2 : log (2:ℝ)≤1 := (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by norm_num)
      exact log2.trans ((show (1:ℝ)≤(1/2)*workScale N by linarith only [workLarge]).trans (b.trans l))
    have pLe : p≤j := Nat.cast_le.mp ((one_le_div pPos).mp ((by norm_num : (1:ℝ)≤2).trans Jtwo))
    obtain ⟨fPos,rate⟩ := smooth q h b p t J qp pp hp hL hU bL bU t0 t1 qcap (parents p pp lim) below above
    have floorHalf : J/2≤(⌊J⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one J,Jtwo]
    have floorDens : (1/2:ℝ)*exp (-((a/(3*Yc)+1/1000)*H N))≤FixedContentBand.dens e' j p := by
      change (1/2:ℝ)*exp (-((a/(3*Yc)+1/1000)*H N))≤SmoothRatios.Ψ y J/J
      have raw := (le_div_iff₀ (Nat.cast_pos.mpr fPos)).mp rate
      change exp (-((a/(3*Yc)+1/1000)*H N))*(⌊J⌋₊:ℝ)≤_ at raw
      have balance := (mul_le_mul_of_nonneg_left floorHalf (exp_pos _).le).trans raw
      apply (le_div_iff₀ Jpos).mpr
      have f : SmoothRatios.Ψ y (⌊J⌋₊:ℝ)=SmoothRatios.Ψ y J := by simp only [SmoothRatios.Ψ,Nat.floor_natCast]
      rw [f] at balance
      exact (show (1/2:ℝ)*exp (-((a/(3*Yc)+1/1000)*H N))*J =
        exp (-((a/(3*Yc)+1/1000)*H N))*(J/2) by ring).le.trans balance
    have rateFloor : a/(3*Yc)+1/1000≤(961/1000:ℝ) := by
      rw [show a/(3*Yc)=a/Yc/3 by ring]
      linarith only [geom.upper]
    have debt : exp (-(966/1000:ℝ)*H N)≤(1/2:ℝ)*exp (-((a/(3*Yc)+1/1000)*H N)) := by
      apply (log_le_log_iff (exp_pos _) (mul_pos (by norm_num) (exp_pos _))).mp
      rw [log_exp,log_mul (by norm_num) (exp_pos _).ne',log_exp,
        log_div one_ne_zero (by norm_num : (2:ℝ)≠0),log_one]
      have scale := mul_le_mul_of_nonneg_right rateFloor timePos.le
      linarith only [scale,timeLarge,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    exact ⟨Nat.cast_pos.mp jPos,pLe,lowIndex,highIndex,debt.trans floorDens⟩
  have half : X/2 ≤ (⌊X⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one X,X2]
  have floorNear : X/(2*(y:ℝ)^(256:ℝ))≤(⌊X⌋₊:ℝ) :=
    (div_le_div_of_nonneg_left Xpos.le (by norm_num : (0:ℝ)<2)
      (le_mul_of_one_le_right (by norm_num : (0:ℝ)≤2) (one_le_rpow yOne (by norm_num)))).trans half
  refine ⟨?_,crop⟩
  intro p pp lim
  have h := crop ⌊X⌋₊ p pp lim floorNear (Nat.floor_le Xpos.le)
  exact ⟨h.2.2.1,h.2.2.2.1⟩

end RetimedWideOctaveAxisCm

#print axioms RetimedWideOctaveAxisCm.at_site
