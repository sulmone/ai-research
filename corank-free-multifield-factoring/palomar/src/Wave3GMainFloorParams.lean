/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorMean

@[expose] public section

noncomputable section
namespace Wave3GMainFloorParams

open Filter Real IntegerInputScales FifthOwnRationalPopulation FifthWindowCase
open AuxiliaryPrintedScales TenScreenSchedule Wave3GMainWidenedRoom
open Wave3GPrivateTenMainInputs (width top)
open MainRoutedSchedule (levelBits)
open scoped Classical Topology

set_option maxRecDepth 15600
set_option maxHeartbeats 4700000

/-- The physical last-active box fits inside the original retimed
coefficient box, and its rational cutoff fits inside the rough range. -/
theorem bounds {B : ℚ} (blo : A_10 ≤ (B:ℝ)) (bhi : (B:ℝ) ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ q : ℕ, LatePrivateCutoffs.units B N < q → log (q:ℝ) ≤ (97/100:ℝ)*H N →
    let δ := delta_10
    let V := alphabet δ (searchWidth (B:ℝ)) N
    let y := alphabet δ 1000 N
    let M := height δ N
    alphabet δ (47/50) N ≤ q ∧ q ≤ 2^topBits N ∧ y ≤ 2^topBits N ∧
    V ≤ width N B (top N) ∧ V ≤ 3*M/4 := by
  let δ := delta_10
  let w := searchWidth (B:ℝ)
  have dp : 0<δ := by norm_num [δ,delta_10]
  have bp : (0:ℝ) < B := (by norm_num [A_10] : 0 < A_10).trans_le blo
  have wp : 0 < w := by unfold w searchWidth; positivity
  have b : (949/1000:ℝ) < B := (by norm_num [A_10] : (949/1000:ℝ) < A_10).trans_le blo
  have wHi : w < 1 := by unfold w searchWidth; linarith only [bhi]
  have Bhi : (B:ℝ) < 9614997/10000000 := bhi.trans_lt (by norm_num)
  filter_upwards [mainRanges,Wave3GMainRetimedSite.routeBounds bp Bhi,
    (LatePrivateCutoffs.units_limit bp).eventually (lt_mem_nhds b),
    (alphabetScale δ (47/50) dp (by norm_num)).eventually (gt_mem_nhds (by norm_num : (47/50:ℝ) < 949/1000)),
    (alphabetScale δ 1000 dp (by norm_num)).eventually (gt_mem_nhds (by norm_num : (1000:ℝ) < 1001)),
    (alphabetScale δ w dp wp).eventually (gt_mem_nhds wHi),
    AuxiliaryFieldGeometry.alphabetPower δ δ w (1/2) dp dp wp (by norm_num),
    (AuxiliaryRationalReference.alphTop δ w dp wp).eventually_ge_atTop 2,
    scaleTop.eventually_ge_atTop 100000,timeTop.eventually_gt_atTop 0]
    with N topR route units lo yhi vhi pow two rBig Hp
  intro q qmin qlog δ' V y M
  have Hb := mul_le_mul_of_nonneg_right rBig Hp.le
  change 100000*H N ≤ workScale N at Hb
  have qpos : 0 < q := (Nat.pow_pos (by decide) : 0 < LatePrivateCutoffs.units B N).trans qmin
  have mark : alphabet δ (47/50) N ≤ q := by
    apply le_trans _ qmin.le
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (log_le_log_iff (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))
      (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))).mp
    exact ((div_lt_iff₀ Hp).mp lo).le.trans ((lt_div_iff₀ Hp).mp units).le
  have topLp : (3/5:ℝ)*workScale N ≤ log (((2^topBits N:ℕ):ℝ)) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,log_pow,FifthHighBoxes.E] using topR.1
  have qT : q ≤ 2^topBits N := (Nat.cast_le (α:=ℝ)).mp
    ((log_le_log_iff (Nat.cast_pos.mpr qpos) (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))).mp
      (by linarith only [qlog,topLp,Hb,Hp]))
  have yL : log (y:ℝ)≤1001*H N := ((div_lt_iff₀ Hp).mp yhi).le
  have yT : y ≤ 2^topBits N := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (log_le_log_iff (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))
      (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))).mp
    change log (y:ℝ)≤log (((2^topBits N:ℕ):ℝ))
    linarith only [yL,topLp,Hb,Hp]
  have vr : Wave3GPrivateTenMainInputs.width N B (levelBits N (Wave3GMainRoute10.route10 (Fin.last 9))) ≤ width N B (top N) :=
    (route (Fin.last 9)).1
  have vL := (route (Fin.last 9)).2.1
  have vAt : V ≤ Wave3GPrivateTenMainInputs.width N B (levelBits N (Wave3GMainRoute10.route10 (Fin.last 9))) := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (log_le_log_iff (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))
      (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))).mp
    have l : log (V:ℝ)≤H N := ((div_lt_one Hp).mp vhi).le
    change log (V:ℝ)≤log (width N B (levelBits N (Wave3GMainRoute10.route10 (Fin.last 9))):ℝ)
    linarith only [l,vL,Hb,Hp]
  have Vfit : V^2 ≤ M := by
    rw [←sqrt_eq_rpow] at pow
    exact_mod_cast (le_sqrt (Nat.cast_nonneg V) (Nat.cast_nonneg M)).mp pow
  have z : 2*V≤V^2 := by simpa only [pow_two] using Nat.mul_le_mul_right V (show 2≤V from two)
  have a : 2*V≤M := z.trans Vfit
  exact ⟨mark,qT,yT,vAt.trans vr,by omega⟩

end Wave3GMainFloorParams

#print axioms Wave3GMainFloorParams.bounds
