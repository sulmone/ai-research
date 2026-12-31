/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideScalarScalesCm
public import Stage2PhysicalScales

@[expose] public section

/-! The actual retimed scalar boxes satisfy the progression hypotheses
at separate width and smoothness scales. -/
noncomputable section
namespace RetimedWideScalarBoxCm

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open OriginalUniformSignedScales OriginalMainOrdinaryWindows
open RetimedWideGeometryCm (degreeRate)
open scoped Topology

set_option maxHeartbeats 6400000
set_option maxRecDepth 22000

theorem geometry {B W Yc dc : ℝ} (lo : 95/100 ≤ B) (_hi : B ≤ 24/25)
    (width : B ≤ W) (cut : B ≤ Yc) (cutDegree : 0 < dc)
    (uLower : (7/10:ℝ) ≤ (1/degreeRate B+degreeRate B*W)/Yc)
    (uUpper : (1/degreeRate B+degreeRate B*W)/Yc ≤ 72/25)
    (spectralMargin : (1+Yc)/10+1 ≤ 15*(1/degreeRate B+degreeRate B*W)-33/degreeRate B)
    (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ q h v p : ℕ, ∀ t : ℝ,
    let d := degreeRate B
    0 < q → 0 < p → 0 < h →
    (height d N : ℝ)*(alphabet d W N : ℝ)/8 ≤ h →
    (h:ℝ) ≤ (height d N : ℝ)*(alphabet d W N : ℝ) →
    (alphabet d W N : ℝ)/2 ≤ v → v ≤ alphabet d W N →
    0 ≤ t → t ≤ 1 → log (q:ℝ) ≤ K*H N → log (p:ℝ) ≤ K*H N →
    let X := outer d N q h v t/(p:ℝ)
    let e := bits dc Yc N
    let Y := levelY e
    let u := log X / Y
    let f := smallWidth N.size ⌈u⌉₊
    let T := X/(8*(N.size:ℝ)^11)
    0 < X ∧ 0 < T ∧ h ≤ N ∧ (h.size:ℝ) ≤ 8*workScale N ∧
      H N ≤ 2*Y ∧ Y ≤ 20*workScale N ∧ rootScale N/10 ≤ u ∧ u ≤ 3*rootScale N ∧
      (workScale N+rootScale N*Y)/10 ≤ 15*log X-33*log ((h:ℝ)/f) ∧ 2 ≤ T/(h:ℝ) := by
  let d := degreeRate B
  let a := 1/d+d*W
  let z : ℝ := 1/1000
  have Bp : 0 < B := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have dp : 0 < d := by unfold d degreeRate; positivity
  have wp := Bp.trans_le width
  have yp := Bp.trans_le cut
  have inv : 1/d ≤ 1 := by
    apply (div_le_iff₀ dp).mpr
    dsimp only [d, degreeRate]
    linarith only [lo]
  have dLo : (57/40:ℝ) ≤ d := by dsimp only [d,degreeRate]; linarith only [lo]
  have hscale := (heightScale d dp).add (AuxiliaryCroppedDensity.cutoffWork d W dp wp)
  simp only [add_zero] at hscale
  have low := (centerScale d W dp wp).sub (costScale d K dp)
  have high := (centerScale d W dp wp).add (costScale d K dp)
  simp only [sub_zero,add_zero] at low high
  have zp : 0 < z := by norm_num [z]
  filter_upwards [
    low.eventually (lt_mem_nhds (sub_lt_self a zp)),
    high.eventually (gt_mem_nhds (lt_add_of_pos_right a zp)),
    hscale.eventually (gt_mem_nhds (lt_add_of_pos_right (1/d) zp)),
    (alphabetScale dc Yc cutDegree yp).eventually (lt_mem_nhds (sub_lt_self Yc zp)),
    (alphabetScale dc Yc cutDegree yp).eventually (gt_mem_nhds (lt_add_of_pos_right Yc zp)),
    (AuxiliaryFieldGeometry.heightTop d dp).eventually_gt_atTop 0,
    scaleTop.eventually_ge_atTop (max 100 (Yc+1)),
    workTop.eventually_ge_atTop 1, timeTop.eventually_gt_atTop 0,
    IntegerInputScales.geometry, eventually_gt_atTop (0:ℕ), OriginalMainOrdinaryWindows.overhead]
    with N low high hscale ylo yhi M0 rootLarge workBig H0 sizes Np mesh
  intro q h v p t d' qp pp hp hL hU vL vU t0 t1 qcap pcap X e Y u f T
  have work0 : 0 < workScale N := zero_lt_one.trans_le workBig
  have large : 100 ≤ rootScale N := (le_max_left _ _).trans rootLarge
  have cutLarge : Yc+1 ≤ rootScale N := (le_max_right _ _).trans rootLarge
  have root0 : 0 < rootScale N := by linarith only [large]
  have hp0 : 0 < (h:ℝ) := Nat.cast_pos.mpr hp
  have V0 : 0 < (alphabet d W N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  obtain ⟨Xp, envelope⟩ := endpoint Np M0 qp pp hp hL hU vL vU t0 t1 qcap pcap
  have Xlo : (a-z)*workScale N ≤ log X := by
    rw [←sub_div] at low
    have k := (lt_div_iff₀ work0).mp low
    linarith only [k,(abs_le.mp envelope).1]
  have Xhi : log X ≤ (a+z)*workScale N := by
    rw [←add_div] at high
    have k := (div_lt_iff₀ work0).mp high
    linarith only [k,(abs_le.mp envelope).2]
  have hhi : log (h:ℝ) ≤ (1/d+z)*workScale N := by
    rw [←add_div] at hscale
    have k := (div_lt_iff₀ work0).mp hscale
    have lh := log_le_log hp0 hU
    rw [log_mul (Nat.cast_pos.mpr M0).ne' V0.ne'] at lh
    linarith only [k,lh]
  have hN : h ≤ N := by
    apply Nat.cast_le.mp ((log_le_log_iff hp0 (Nat.cast_pos.mpr Np)).mp _)
    rw [←rootIdentity sizes.1 sizes.2.1]
    exact hhi.trans (mul_le_mul_of_nonneg_right (by dsimp [z]; linarith only [large,inv]) work0.le)
  have hSize : (h.size:ℝ) ≤ 8*workScale N := by
    have h' := mul_le_mul_of_nonneg_right (show 1/d+z ≤ 2 by dsimp [z]; linarith only [inv]) work0.le
    linarith only [logSize hp,hhi,h',workBig]
  have Ylo : (Yc-z)*H N ≤ Y := ((lt_div_iff₀ H0).mp ylo).le
  have Yhi : Y ≤ (Yc+z)*H N := ((div_lt_iff₀ H0).mp yhi).le
  have YcL : (95/100:ℝ) ≤ Yc := lo.trans cut
  have lower : (1/2:ℝ)*H N ≤ Y :=
    (mul_le_mul_of_nonneg_right (by dsimp [z]; linarith only [YcL] : (1/2:ℝ) ≤ Yc-z) H0.le).trans Ylo
  have Yp : 0 < Y := (mul_pos (by norm_num) H0).trans_le lower
  have Ywork : Y ≤ workScale N :=
    Yhi.trans (mul_le_mul_of_nonneg_right (by dsimp [z]; linarith only [cutLarge]) H0.le)
  have Hwork : 100*H N ≤ workScale N := mul_le_mul_of_nonneg_right large H0.le
  have aLo : (7/10:ℝ)*Yc ≤ a := (le_div_iff₀ yp).mp uLower
  have aHi : a ≤ (72/25:ℝ)*Yc := (div_le_iff₀ yp).mp uUpper
  have yLowWork : (Yc-z)*workScale N ≤ rootScale N*Y := by
    simpa only [workScale, mul_left_comm, mul_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left Ylo root0.le
  have yHighWork : rootScale N*Y ≤ (Yc+z)*workScale N := by
    simpa only [workScale, mul_left_comm, mul_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left Yhi root0.le
  have uL : rootScale N/10 ≤ u := by
    apply (le_div_iff₀ Yp).mpr
    have eq : rootScale N/10*Y = (rootScale N*Y)/10 := by ring
    rw [eq]
    have compare := mul_le_mul_of_nonneg_right
      (show (Yc+z)/10 ≤ a-z by dsimp [z]; linarith only [aLo,YcL]) work0.le
    calc
      _ ≤ ((Yc+z)*workScale N)/10 := div_le_div_of_nonneg_right yHighWork (by norm_num)
      _ = ((Yc+z)/10)*workScale N := by ring
      _ ≤ _ := compare.trans Xlo
  have uU : u ≤ 3*rootScale N := by
    apply (div_le_iff₀ Yp).mpr
    have compare := mul_le_mul_of_nonneg_right
      (show a+z ≤ 3*(Yc-z) by dsimp [z]; linarith only [aHi,YcL]) work0.le
    linarith only [Xhi,yLowWork,compare]
  have ⟨j2,kp,_,fp,_,Ap,meshH,_,_⟩ := mesh u uL uU
  have j0 : 0 < (N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr Np)
  have j1 : (1:ℝ) ≤ N.size := Nat.one_le_cast.mpr (Nat.size_pos.mpr Np)
  have k0 : 0 < (⌈u⌉₊:ℝ) := Nat.cast_pos.mpr kp
  have k1 : (1:ℝ) ≤ ⌈u⌉₊ := Nat.one_le_cast.mpr kp
  let scale := 512*(N.size:ℝ)^11*(⌈u⌉₊:ℝ)
  have smallf : 1/f ≤ scale := by
    change 1 / (1/(128*(N.size:ℝ)*(⌈u⌉₊:ℝ))) ≤ scale
    rw [one_div_one_div]
    dsimp only [scale]
    have j11 : (N.size:ℝ) ≤ (N.size:ℝ)^11 := le_self_pow₀ j1 (by decide)
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left j11 (by norm_num)) k0.le)
    linarith only [mul_nonneg (pow_nonneg j0.le 11) k0.le]
  have fprice : log (1/f) ≤ H N/2 :=
    (log_le_log (one_div_pos.mpr fp) smallf).trans meshH
  have hprice : log ((h:ℝ)/f) ≤ (1/d+z+1/200)*workScale N := by
    rw [log_div hp0.ne' fp.ne']
    rw [log_div one_ne_zero fp.ne', log_one, zero_sub] at fprice
    linarith only [hhi,fprice,Hwork]
  have spectral : (workScale N+rootScale N*Y)/10 ≤ 15*log X-33*log ((h:ℝ)/f) := by
    have near := mul_le_mul_of_nonneg_right
      (show (1+Yc+z)/10 ≤ 15*(a-z)-33*(1/d+z+1/200) by
        dsimp only [a,z]
        have aligned : 33*(1/d+1/1000+1/200) = 33/d+33*(1/1000+1/200) := by ring
        rw [aligned]
        linarith only [spectralMargin]) work0.le
    calc
      _ ≤ (workScale N+(Yc+z)*workScale N)/10 :=
        div_le_div_of_nonneg_right (add_le_add_right yHighWork _) (by norm_num)
      _ = ((1+Yc+z)/10)*workScale N := by ring
      _ ≤ _ := near
      _ = 15*((a-z)*workScale N)-33*((1/d+z+1/200)*workScale N) := by ring
      _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left Xlo (by norm_num))
        (mul_le_mul_of_nonneg_left hprice (by norm_num))
  have Tp : 0 < T := div_pos Xp (by positivity)
  have wide : 2 ≤ T/(h:ℝ) := by
    have c0 : 0 < 16*(N.size:ℝ)^11 := by positivity
    have cA : 16*(N.size:ℝ)^11 ≤ scale := by
      dsimp only [scale]
      nlinarith only [pow_pos j0 11,mul_nonneg (sub_nonneg.mpr k1) (pow_nonneg j0.le 11)]
    have logc := (log_le_log c0 cA).trans meshH
    have lower : (1:ℝ) ≤ a-z-(1/d+z) := by
      have mult := mul_le_mul dLo (lo.trans width) (by norm_num : (0:ℝ)≤95/100) dp.le
      dsimp only [a,z]
      linarith only [mult]
    have mult : 16*(N.size:ℝ)^11*(h:ℝ) ≤ X := by
      apply (log_le_log_iff (mul_pos c0 hp0) Xp).mp
      rw [log_mul c0.ne' hp0.ne']
      change log (16*(N.size:ℝ)^11)+log (h:ℝ) ≤ log X
      have gain : (1+(1/d+z))*workScale N ≤ (a-z)*workScale N :=
        mul_le_mul_of_nonneg_right (by linarith only [lower]) work0.le
      have enough : workScale N + log (h:ℝ) ≤ log X := calc
        _ ≤ workScale N + (1/d+z)*workScale N := add_le_add_right hhi _
        _ = (1+(1/d+z))*workScale N := by ring
        _ ≤ (a-z)*workScale N := gain
        _ ≤ log X := Xlo
      exact (add_le_add_left (logc.trans (by linarith only [Hwork,H0])) _).trans enough
    apply (le_div_iff₀ hp0).mpr
    apply (le_div_iff₀ (by positivity : 0<8*(N.size:ℝ)^11)).mpr
    exact (le_of_eq (by ring)).trans mult
  exact ⟨Xp,Tp,hN,hSize,by linarith only [lower],by linarith only [Ywork, work0],
    uL,uU,spectral,wide⟩

end RetimedWideScalarBoxCm

#print axioms RetimedWideScalarBoxCm.geometry
