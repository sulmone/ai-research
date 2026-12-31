/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedRegularClassificationCm
public import Batteries.Tactic.OpenPrivate
import all MainRetimedPlanRateCm
import all MainHybridLevelGapCm
import all MainMarkedLevelGeometryCm
import all MainRetimedCutRecurrenceCm
import all BitAuxiliaryNumberSchedule

@[expose] public section

/-! The corrected resident plan pays the literal base/report cutoffs
and the width guard at every computed regular Main frame. -/
noncomputable section
namespace MainMarkedRegularNumeralsCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rationalCutoff rationalBits timeTop)
open FifthWindowCase (timeBits)
open MainRoutedSchedule (levelBits)
open MainRetimedMarkedReserveCm (plan level)
open MainRetimedCutRecurrenceCm (base floor_eq)
open BitTape.Private.Entry (Setting)
open private high_big stock_geometry from MainRetimedPlanRateCm
open private time_large from MainHybridLevelGapCm
open private tail_bounds from MainMarkedLevelGeometryCm
open private floor_lt_stop from MainRetimedCutRecurrenceCm
open private ceil_cast from BitAuxiliaryNumberSchedule
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 6100000

private theorem reachesCut {B : ℚ} (bp : 0 < (B:ℝ)) (C : ℕ) :
    ∀ᶠ N : ℕ in atTop, C ≤ LatePrivateCutoffs.units B N := by
  let K := max C 1
  have K0 : 0 < (K:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 1).trans_le (le_max_right _ _))
  filter_upwards [(LatePrivateCutoffs.units_limit bp).eventually
    (Ioi_mem_nhds (show (B:ℝ)/2 < B by linarith only [bp])),
    timeTop.eventually_ge_atTop (max 1 (log (K:ℝ)/((B:ℝ)/2)))] with N most large
  have H0 : 0 < H N := zero_lt_one.trans_le ((le_max_left _ _).trans large)
  have u := ((lt_div_iff₀ H0).mp most).le
  have g := (div_le_iff₀ (by positivity : 0 < (B:ℝ)/2)).mp ((le_max_right _ _).trans large)
  have u0 : 0 < (LatePrivateCutoffs.units B N:ℝ) := by unfold LatePrivateCutoffs.units; positivity
  have bound := (log_le_log_iff K0 u0).mp (by linarith only [u,g])
  exact (le_max_left _ _ : C ≤ K).trans (Nat.cast_le.mp bound)

theorem reached {B : ℚ} (lo : (9508/10000:ℝ) ≤ B) (hi : B ≤ 24/25) (cutoff : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ {k : ℕ} (a : Setting k N) (h j q : ℕ) (s : ZMod q),
      let c := plan N B
      let r := c.later a q s h j
      8 ≤ r.params.base ∧ cutoff ≤ r.params.base ∧ r.params.base ≤ r.params.Y ∧
      cutoff ≤ r.params.y ∧ r.params.live=true ∧ r.params.Y ≤ r.s.V/2 := by
  have bp : 0 < (B:ℝ) := (by norm_num : (0:ℝ)<9508/10000).trans_le lo
  have bl : (9508/10000:ℚ) ≤ B :=
    (Rat.cast_le (K:=ℝ)).mp (by simpa only [Rat.cast_div,Rat.cast_ofNat] using lo)
  have b0 : 0 ≤ B := (by norm_num : (0:ℚ) ≤ 9508/10000).trans bl
  filter_upwards [reachesCut bp (max cutoff 8),reachesCut (B:=1024) (by norm_num) cutoff,
    MainMarkedLevelGeometryCm.numerals bl hi,time_large,high_big,stock_geometry] with
    N basePaid rationalPaid geometry large high stock
  intro k a h j q s c r
  have eqBase : r.params.base=LatePrivateCutoffs.units B N := c.floor_eq
  have Yeq : r.params.Y=2^level N B (j+1) := rfl
  have yEq : r.params.y=LatePrivateCutoffs.units 1024 N := by
    change rationalCutoff N=_
    unfold rationalCutoff rationalBits LatePrivateCutoffs.units
    rw [←ceil_cast,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast]
    norm_num
  have Time : 100 ≤ timeBits N := (by decide : 100 ≤ 10000).trans large
  have bounds : base N B ≤ level N B (j+1) ∧ level N B (j+1) ≤ levelBits N 1 := by
    by_cases early : j+1 ≤ 6
    · rw [level,ite_eq_left early]
      have h := stock.2.2 (j+1) early
      exact ⟨(floor_lt_stop b0 hi Time).le.trans (stock.2.1.trans h.1),h.2 (by omega)⟩
    · have tail := tail_bounds b0 hi Time high stock.2.1 (j+1) (by omega)
      exact ⟨tail.1,tail.2.trans ((stock.2.2 6 (by decide)).2 (by decide))⟩
  have baseY : r.params.base ≤ r.params.Y := by
    change (2^Wave3GPrivateTenMainInputs.base N B:ℕ)≤2^level N B (j+1)
    rw [←floor_eq]
    exact Nat.pow_le_pow_right (by decide) bounds.1
  have live : r.params.live=true := decide_eq_true bounds.2
  exact ⟨eqBase.symm ▸ (le_max_right cutoff 8).trans basePaid,
    eqBase.symm ▸ (le_max_left cutoff 8).trans basePaid,baseY,yEq.symm ▸ rationalPaid,live,geometry.2 j⟩

end MainMarkedRegularNumeralsCm

#print axioms MainMarkedRegularNumeralsCm.reached
