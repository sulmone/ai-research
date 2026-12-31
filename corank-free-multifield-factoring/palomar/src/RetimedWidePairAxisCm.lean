/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideOrdinaryGeometryCm
public import AuxiliaryPrintedEndpoint
public import AuxiliaryCroppedDensity
public import AuxiliaryFieldGeometry
public import OriginalUniformSignedScales
import all AuxiliaryPrintedEndpoint
import all AuxiliaryCroppedDensity
import all AuxiliaryFieldGeometry
import all OriginalUniformSignedScales

@[expose] public section

/-! Pay the actual quadratic projection price on a retimed wide
axis. The stock eight-work-scale reserve is unnecessary here. -/
noncomputable section
namespace RetimedWidePairAxisCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop)
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open OriginalUniformSignedScales (levelY)
open RetimedWideGeometryCm (degreeRate)
open RetimedWideOrdinaryGeometryCm (Window numerator)
open scoped Topology

set_option maxHeartbeats 4700000
set_option maxRecDepth 20500

theorem axis {B W Yc dc K : ℝ} (lo : 95/100 ≤ B)
    (geometry : Window B W Yc) (cutDegree : 0 < dc) :
    ∀ᶠ N : ℕ in atTop, ∀ q h b p : ℕ, ∀ t price : ℝ,
      let d := degreeRate B
      let V := alphabet d W N
      let M := height d N
      let X := outer d N q h b t
      let Y := levelY (bits dc Yc N)
      0 < q → 0 < h → 0 < p → 0 < price →
      (M:ℝ)*(V:ℝ)/8 ≤ h → (h:ℝ) ≤ (M:ℝ)*V →
      (V:ℝ)/2 ≤ b → b ≤ V → 0 ≤ t → t ≤ 1 →
      log (q:ℝ) ≤ K*H N → log (p:ℝ) ≤ K*H N →
      price ≤ 8*(V:ℝ)^2 →
      (workScale N+rootScale N*Y)/10 ≤
        15*log X - 33*log ((h:ℝ)*price) - 15*log (p:ℝ) := by
  let d := degreeRate B
  let a := numerator B W
  let z : ℝ := 1/1000
  let C := 33*(2*(W+1)+7)+15*max K 0
  have Bp := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have dp : 0<d := by unfold d degreeRate; positivity
  have wp := Bp.trans_le geometry.wide
  have yp := Bp.trans_le geometry.cutoff
  have zp : 0<z := by norm_num [z]
  have center := (centerScale d W dp wp).sub (costScale d K dp)
  simp only [sub_zero] at center
  have height := (AuxiliaryPrintedScales.heightScale d dp).add
    (AuxiliaryCroppedDensity.cutoffWork d W dp wp)
  simp only [add_zero] at height
  filter_upwards [
    center.eventually (lt_mem_nhds (sub_lt_self a zp)),
    height.eventually (gt_mem_nhds (lt_add_of_pos_right (1/d) zp)),
    (alphabetScale d W dp wp).eventually (gt_mem_nhds (lt_add_of_pos_right W zero_lt_one)),
    (alphabetScale dc Yc cutDegree yp).eventually (gt_mem_nhds (lt_add_of_pos_right Yc zp)),
    (AuxiliaryFieldGeometry.heightTop d dp).eventually_gt_atTop 0,
    scaleTop.eventually_ge_atTop (max 1 (100*C)),timeTop.eventually_ge_atTop 1,
    workTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
    with N low tall val cutV Mpos rootLarge Hlarge workPos Npos
  intro q h b p t price d' V M X Y qq hh pp pricePos hL hU vL vU t0 t1 qcap pcap priceLimit
  have Hpos : 0<H N := zero_lt_one.trans_le Hlarge
  have rootPos : 0≤rootScale N := zero_le_one.trans ((le_max_left _ _).trans rootLarge)
  obtain ⟨Xp, debt⟩ := endpoint Npos Mpos qq (by decide : (0:ℕ)<1) hh hL hU vL vU t0 t1
    qcap (show log ((1:ℕ):ℝ)≤K*H N by
      rw [Nat.cast_one,log_one]
      exact (log_nonneg (Nat.one_le_cast.mpr (Nat.succ_le_of_lt qq))).trans qcap)
  have xMin : (a-z)*workScale N ≤ log X := by
    rw [←sub_div] at low
    have got := (lt_div_iff₀ workPos).mp low
    simp only [Nat.cast_one,div_one] at debt
    linarith only [got,(abs_le.mp debt).1]
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hp : 0<(h:ℝ) := Nat.cast_pos.mpr hh
  have hMax : log (h:ℝ) ≤ (1/d+z)*workScale N := by
    rw [←add_div] at tall
    have got := (div_lt_iff₀ workPos).mp tall
    have lv := log_le_log hp hU
    rw [log_mul (Nat.cast_pos.mpr Mpos).ne' Vp.ne'] at lv
    exact lv.trans got.le
  have vMax : log (V:ℝ) ≤ (W+1)*H N := ((div_lt_iff₀ Hpos).mp val).le
  have yMax : rootScale N*Y ≤ (Yc+z)*workScale N := by
    have l : Y ≤ (Yc+z)*H N := ((div_lt_iff₀ Hpos).mp cutV).le
    exact (mul_le_mul_of_nonneg_left l rootPos).trans_eq
      (by unfold workScale; ring)
  have pairMax : log price ≤ (2*(W+1)+7)*H N := by
    have z := log_le_log pricePos priceLimit
    have eight : log (8:ℝ) ≤ 7 := by
      have one := log_le_sub_one_of_pos (by norm_num : 0<(8:ℝ))
      norm_num at one ⊢
      exact one
    rw [log_mul (by norm_num : (8:ℝ)≠0) (pow_ne_zero _ Vp.ne'),log_pow] at z
    norm_num only [Nat.cast_ofNat] at z
    have seven := mul_le_mul_of_nonneg_left Hlarge (by norm_num : (0:ℝ)≤7)
    linarith only [z,vMax,eight,seven]
  have charged : 33*log price+15*log (p:ℝ) ≤ workScale N/100 := by
    have beyond := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans rootLarge) Hpos.le
    have pp := pcap.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) Hpos.le)
    dsimp only [C] at beyond
    unfold workScale
    nlinarith only [pairMax,pp,beyond]
  have slack : (1+Yc+z)/10 ≤ 15*(a-z)-33*(1/d+z)-1/100 := by
    have margin := geometry.spectral
    change (1+Yc)/10+1 ≤ 15*a-33/d at margin
    dsimp only [z]
    rw [show 33/d=33*(1/d) by ring] at margin
    linarith only [margin]
  rw [log_mul hp.ne' pricePos.ne']
  calc
    _ ≤ ((1+Yc+z)/10)*workScale N := by
      rw [show ((1+Yc+z)/10)*workScale N =
        (workScale N+(Yc+z)*workScale N)/10 by ring]
      exact div_le_div_of_nonneg_right (add_le_add le_rfl yMax) (by norm_num)
    _ ≤ (15*(a-z)-33*(1/d+z)-1/100)*workScale N :=
      mul_le_mul_of_nonneg_right slack workPos.le
    _ = 15*((a-z)*workScale N)-33*((1/d+z)*workScale N)-workScale N/100 := by ring
    _ ≤ 15*log X - 33*log (h:ℝ) - (33*log price+15*log (p:ℝ)) :=
      sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left xMin (by norm_num))
        (mul_le_mul_of_nonneg_left hMax (by norm_num))) charged
    _ = _ := by ring

end RetimedWidePairAxisCm

#print axioms RetimedWidePairAxisCm.axis
