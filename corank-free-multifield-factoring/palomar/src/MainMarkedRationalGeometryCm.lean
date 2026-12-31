/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedRationalProfileCm
public import MainInternalRationalCells
public import AuxiliaryFieldGeometry
public import MainRoutedSchedule
import all MainInternalRationalCells
import all AuxiliaryFieldGeometry
import all MainRoutedSchedule

@[expose] public section

/-! The actual corrected Main strip and entered label meet the
rational-grid phase and prime-interval bounds. -/
noncomputable section
namespace MainMarkedRationalGeometryCm

open Filter Real Finset IntegerInputScales FifthIncoming
open FifthOwnRationalPopulation (primePrice primePriceSmall dens denominatorCount envLower
  workScale timeTop scaleTop rationalCutoff mesh meshRanges)
open Wave3GPrivateTenMainInputs (δ fieldHeight width)
open FifthWindowCase (topBits)
open FifthHighBoxes (E)
open MainRoutedSchedule (levelBits)
open MainRetimedCutRecurrenceCm (base)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 6600000

structure Geometry (N M V q : ℕ) : Prop where
  profile : MainMarkedRationalProfileCm.Profile N M V q
  width : 32≤V
  volume : V^2≤M
  yFits : rationalCutoff N≤3*M/4
  vFits : V≤3*M/4
  qFits : q≤3*M/4
  environment : 0<envSize M
  heightPrice : primePrice M≤(M:ℝ)/32
  widthPrice : primePrice V≤(V:ℝ)/(32*(mesh N:ℝ))
  meshFits : mesh N≤V
  denWhole : (V:ℝ)/(8*log (V:ℝ))≤(dens V).card
  denSupply : 2≤(dens V).card
  residuePrice : 32*log (V:ℝ)≤(q:ℝ)
  parentCharge : log (q:ℝ)≤(2/5:ℝ)*log (numeratorEnd M V:ℝ)

private theorem first_upper : ∀ᶠ N : ℕ in atTop, E (levelBits N 1)≤(3/10:ℝ)*workScale N := by
  filter_upwards [MainRoutedSchedule.levelsApprox,
    NativeLateMainLimits.top.eventually (Iio_mem_nhds (by norm_num : (250/359:ℝ)<7/10)),
    FifthOwnRationalPopulation.workTop.eventually_gt_atTop 0] with N levels top Wp
  have lp := (log_pos (by norm_num : (1:ℝ)<2)).le
  have h := mul_le_mul_of_nonneg_right (levels 1).2 lp
  have cap := ((div_lt_iff₀ Wp).mp top).le
  unfold E at h cap ⊢
  norm_num [MainRoutedSchedule.slope] at h
  linarith only [h,cap,Wp.le]

theorem reached (rh : RiemannHypothesis) {B : ℚ} (lo : (9508/10000:ℝ)≤B) :
    ∀ᶠ N : ℕ in atTop, ∀ e q : ℕ, base N B≤e → e≤topBits N → q.Prime →
      LatePrivateCutoffs.units B N<q → q≤2^levelBits N 1 →
      Geometry N (fieldHeight N) (width N B e) q := by
  have dp : 0<δ := by norm_num [δ,TenScreenSchedule.delta_10]
  obtain ⟨vMin,vPrice⟩ := eventually_atTop.mp primePriceSmall
  let hTop := AuxiliaryFieldGeometry.heightTop δ dp
  have growth := (tendsto_exp_div_pow_atTop 1).comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x:ℝ)) atTop atTop))
  obtain ⟨gMin,vGrow⟩ := eventually_atTop.mp (growth.eventually_ge_atTop 16)
  have qGrow := (tendsto_exp_mul_div_rpow_atTop 2 (94/100) (by norm_num : (0:ℝ)<94/100)).comp timeTop
  let minWidth := max 32 (max vMin gMin)
  filter_upwards [MainMarkedRationalProfileCm.reached lo minWidth,first_upper,meshRanges,
    MainInternalRationalCells.meshLog (by norm_num : (0:ℝ)<1/1000),
    hTop.eventually AuxiliaryFieldGeometry.priceSmall,qGrow.eventually_ge_atTop 32,
    scaleTop.eventually_ge_atTop 10000,timeTop.eventually_ge_atTop 1000,
    FifthOwnRationalPopulation.workTop.eventually_ge_atTop 10000,geometry]
    with N regional qHi meshData smallMesh mPrice qGrowth scale time work geo
  intro e q elo ehi prime cutoff parent
  obtain ⟨small,profile⟩ := regional e q elo ehi cutoff
  let M := fieldHeight N
  let V := width N B e
  let y := rationalCutoff N
  let J := (mesh N:ℝ)
  have M32 : 32≤M := profile.height
  have V32 : 32≤V := (le_max_left _ _).trans small
  have Mp : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)
  have V1 : 1<(V:ℝ) := Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le V32)
  have Vp : 0<(V:ℝ) := zero_lt_one.trans V1
  have Vl : 0<log (V:ℝ) := log_pos V1
  have yp : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr prime.pos
  have Jp : 0<J := Nat.cast_pos.mpr ((by decide : 0<2).trans_le meshData.1)
  have H0 : 0<H N := by linarith only [time]
  have W0 : 0<workScale N := by linarith only [work]
  have Wwide := mul_le_mul_of_nonneg_right scale H0.le
  change (10000:ℝ)*H N≤workScale N at Wwide
  have Mlo := profile.logM
  have Vhi := profile.logVMax
  have yhi := profile.yhi
  change (122/100:ℝ)*workScale N≤log (M:ℝ) at Mlo
  change log (V:ℝ)≤(35/100:ℝ)*workScale N at Vhi
  change log (y:ℝ)≤(1025:ℝ)*H N at yhi
  have qlog : log (q:ℝ)≤(3/10:ℝ)*workScale N :=
    (log_le_log qp (Nat.cast_le.mpr parent)).trans ((show log ((2^levelBits N 1:ℕ):ℝ)≤E (levelBits N 1) by
      simp [E,log_pow]).trans qHi)
  have log2 : log 2≤1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have yM : 2*y≤M := by
    have fit : 2*(y:ℝ)≤M := by
      apply (log_le_log_iff (mul_pos (by norm_num : (0:ℝ)<2) yp) Mp).mp
      rw [log_mul (by norm_num) yp.ne']
      linarith only [log2,yhi,Mlo,Wwide,work]
    exact_mod_cast fit
  have vM : 2*V≤M := by
    have fit : 2*(V:ℝ)≤M := by
      apply (log_le_log_iff (mul_pos (by norm_num : (0:ℝ)<2) Vp) Mp).mp
      rw [log_mul (by norm_num) Vp.ne']
      linarith only [log2,Vhi,Mlo,work]
    exact_mod_cast fit
  have qM : 2*q≤M := by
    have fit : 2*(q:ℝ)≤M := by
      apply (log_le_log_iff (mul_pos (by norm_num : (0:ℝ)<2) qp) Mp).mp
      rw [log_mul (by norm_num) qp.ne']
      linarith only [log2,qlog,Mlo,work]
    exact_mod_cast fit
  have volume : V^2≤M := by
    have fit : (V:ℝ)^2≤M := by
      apply (log_le_log_iff (sq_pos_of_pos Vp) Mp).mp
      rw [log_pow,Nat.cast_ofNat]
      linarith only [Vhi,Mlo,W0]
    exact_mod_cast fit
  have Jcost : 32*J≤(V:ℝ)^(1/4:ℝ) := by
    apply (log_le_log_iff (mul_pos (by norm_num) Jp) (rpow_pos_of_pos Vp _)).mp
    rw [log_mul (by norm_num) Jp.ne',log_rpow Vp]
    linarith only [smallMesh,profile.logV,time,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)]
  have jFit := Jcost.trans ((rpow_le_rpow_of_exponent_le V1.le (by norm_num)).trans_eq (rpow_one _))
  have meshFits : mesh N≤V := Nat.cast_le.mp (show J≤V by linarith only [jFit,Jp])
  have primeV : primePrice V≤(V:ℝ)/(32*J) := by
    apply (vPrice V ((le_max_left _ _).trans ((le_max_right _ _).trans small))).trans
    apply (le_div_iff₀ (mul_pos (by norm_num) Jp)).mpr
    have t := mul_le_mul_of_nonneg_right Jcost (rpow_nonneg Vp.le (3/4:ℝ))
    rw [←rpow_add Vp,show (1/4:ℝ)+3/4=1 by norm_num,rpow_one] at t
    simpa only [mul_comm] using t
  have J1 : (1:ℝ)≤J := Nat.one_le_cast.mpr (Nat.cast_pos.mp Jp)
  have price : primePrice V≤(V:ℝ)/32 := primeV.trans (div_le_div_of_nonneg_left Vp.le
    (by norm_num : (0:ℝ)<32) (by linarith only [J1]))
  have den := denominatorCount rh V32 price
  have ratio : 16≤(V:ℝ)/log (V:ℝ) := by
    have z := vGrow V ((le_max_right _ _).trans ((le_max_right _ _).trans small))
    change (16:ℝ)≤exp (log (V:ℝ))/(log (V:ℝ))^1 at z
    simpa only [pow_one,exp_log Vp] using z
  have two : 2≤(dens V).card := by
    have z := (le_div_iff₀ Vl).mp ratio
    have t := (le_div_iff₀ (mul_pos (by norm_num) Vl)).mpr (show 2*(8*log (V:ℝ))≤V by linarith only [z])
    exact_mod_cast t.trans den
  have qPrice : (32:ℝ)*log (V:ℝ)≤q := by
    have Hwork : workScale N≤(H N)^2 := by
      have a := le_mul_of_one_le_right (show 0≤FifthOwnRationalPopulation.rootScale N by linarith only [scale]) geo.2.1
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right a H0.le
    change 32≤exp ((94/100:ℝ)*H N)/(H N)^(2:ℝ) at qGrowth
    rw [rpow_two] at qGrowth
    have a : log (V:ℝ)≤(H N)^2 := (show log (V:ℝ)≤workScale N by linarith only [Vhi,W0]).trans Hwork
    have b := (le_div_iff₀ (sq_pos_of_pos H0)).mp qGrowth
    exact (mul_le_mul_of_nonneg_left a (by norm_num)).trans (b.trans ((le_log_iff_exp_le qp).mp profile.logq))
  have ex : 0<envSize M := (div_pos (sq_pos_of_pos Mp) (mul_pos (by norm_num)
    (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))))).trans_le (envLower rh M32 mPrice)
  exact ⟨profile,V32,volume,by omega,by omega,by omega,ex,mPrice,primeV,meshFits,den,two,qPrice,
    by linarith only [qlog,profile.logX,W0]⟩

end MainMarkedRationalGeometryCm

#print axioms MainMarkedRationalGeometryCm.reached
