/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctaveNormalizationCm
public import MainMarkedNearPhysicalCm
public import MainMarkedCroppedAxisCm
public import Batteries.Tactic.OpenPrivate
import all MainHybridLevelGapCm

@[expose] public section

/-! Use the corrected Main radius certificate for both the actual
band sites and the scalar anchor used for reciprocal normalization. -/
noncomputable section
namespace MainMarkedOctaveShapeCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open FifthWindowCase (topBits timeBits boxBits)
open FifthHighBoxes (E)
open Wave3GPrivateTenMainInputs (fieldHeight width degree)
open MainRetimedCutRecurrenceCm (stop)
open MainRetimedMarkedReserveCm (step theta)
open MainRetimedMarkedAxisCm (axis)
open Wave3GMainRetimedIdealPair (AxisBounds)
open private time_large from MainHybridLevelGapCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 7300000

theorem reached (rh : RiemannHypothesis) {B : ℚ} (bp : (0:ℝ)<B) :
    ∀ᶠ N : ℕ in atTop,∀ (e q h : ℕ) (fast : Bool) (v : ℕ×ℕ),
      let e' := step N B e fast
      let Y := E e'
      let M := fieldHeight N
      let V := width N B e
      let X := axis N B (degree N) q h v
      stop N < e → e ≤ topBits N → (968/1000:ℝ)*H N ≤ Y → Y ≤ workScale N → Y ≤ log (V:ℝ) →
      0<q → q ≤ 2^e → 0<h → (M:ℝ)*(V:ℝ)/8 ≤ h → h ≤ M*V →
      0<v.2 → v.1 ≤ v.2 → (V:ℝ)/2 ≤ v.2 → v.2 ≤ V →
      h ≤ N ∧ 2 ≤ X ∧ rootScale N/5*Y ≤ log X ∧ log X ≤ (degree N:ℝ)*theta fast*Y ∧ AxisBounds N e e' X := by
  filter_upwards [MainMarkedNearPhysicalCm.continuation bp,MainMarkedPairSpectralCm.lower_axis bp,
    MainRetimedMarkedAxisCm.continuation bp,MainMarkedCroppedAxisCm.cells rh,scaleTop.eventually_ge_atTop 1000000,
    timeTop.eventually_ge_atTop 1000,time_large] with N spectral lower upper cropped scale time large
  intro e q h fast v e' Y M V X later top Ylow Yhigh YV qp qcap hp hLow hHigh den num left right
  have Hp : 0<H N := by linarith only [time]
  have Rp : 0<rootScale N := by linarith only [scale]
  have Yp : 0<Y := by linarith only [Ylow,time]
  have eLog : E e ≤ 7*Y := MainMarkedPairSpectralCm.parent_ratio B e fast later ((by decide : 1000 ≤ 10000).trans large)
  have qLog := (log_le_log (Nat.cast_pos.mpr qp) (Nat.cast_le.mpr qcap)).trans ((show log ((2^e:ℕ):ℝ) ≤ E e by
    simp [E,log_pow]).trans eLog)
  have qV : q ≤ V^2 := by
    have m := FifthWindowCase.widthMargin e (Wave3GPrivateTenMainInputs.base N B)
    have exponent : e ≤ 2*boxBits e (Wave3GPrivateTenMainInputs.base N B) := by omega
    unfold V width
    rw [←pow_mul,Nat.mul_comm _ 2]
    exact qcap.trans (Nat.pow_le_pow_right (by decide) exponent)
  have volume : ((1:ℕ):ℝ)/1 ≤ 8*(V:ℝ)^2/q := by
    have vc : (q:ℝ) ≤ (V:ℝ)^2 := by exact_mod_cast qV
    have r := (one_le_div (Nat.cast_pos.mpr qp)).mpr vc
    rw [Nat.cast_one,one_div_one]
    have expanded : (V:ℝ)^2/q ≤ 8*((V:ℝ)^2/q) :=
      le_mul_of_one_le_left (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
    exact r.trans (expanded.trans_eq (by ring))
  have hN := (spectral (degree N) e q h 1 1 fast 1 rfl later top Ylow YV qp qcap (by decide) (Nat.pow_pos (by decide))
    hp (by decide) (by norm_num) le_rfl hLow hHigh volume v den left right).1
  have xlow := lower (degree N) q h V rfl qp hp hLow v den left right
  change (1915/1000:ℝ)*workScale N+(8179/10000:ℝ)*rootScale N*log (V:ℝ)-log (q:ℝ) ≤ log X at xlow
  have strong := mul_le_mul_of_nonneg_left YV Rp.le
  have big := mul_le_mul_of_nonneg_right scale Yp.le
  have Wp : 0<workScale N := mul_pos Rp Hp
  have ratio : rootScale N/5*Y ≤ log X := by linarith only [xlow,strong,big,qLog,Wp.le,Yp.le]
  obtain ⟨Xp,xhi⟩ := upper (degree N) e q h rfl later qp hp hHigh v den num right fast
  have X2 : 2 ≤ X := (log_le_log_iff (by norm_num) Xp).mp (by
    change log 2 ≤ log X
    linarith only [big,ratio,Ylow,time,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have axes := cropped e e' fast X Xp ((mul_le_mul_of_nonneg_right (by norm_num : (9/10:ℝ) ≤ 968/1000) Hp.le).trans Ylow)
    Yhigh eLog ratio xhi
  exact ⟨hN,X2,ratio,xhi,axes⟩

end MainMarkedOctaveShapeCm

#print axioms MainMarkedOctaveShapeCm.reached
