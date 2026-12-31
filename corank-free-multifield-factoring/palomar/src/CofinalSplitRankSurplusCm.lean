/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalColumnVolumeCm
public import CofinalSplitPrivateColumnPlanCm

@[expose] public section

/-! The private quota's strict gap pays all terminal and rational columns
and the lower Narrow columns, without estimating the number of rules. -/
noncomputable section
namespace CofinalSplitRankSurplusCm

open Filter Real BitYBackend IntegerInputScales
open FifthOwnRationalPopulation (timeTop)
open LatePrivateCutoffs (units units_limit)
open AuxiliaryPrintedScales (alphabet alphabetScale)
open CofinalColumnVolumeCm (terminal)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 7000000

private theorem units_rate {X : ℕ→Type} {a : ℚ} (positive : (0:ℝ)<a) :
    Rate (X:=X) (a:ℝ) (fun N _=>units a N) := by
  refine ⟨positive.le,fun ε ep=>?_⟩
  have upper := (units_limit positive).eventually (gt_mem_nhds (lt_add_of_pos_right _ ep))
  filter_upwards [upper,timeTop.eventually_gt_atTop 0] with N paid time
  intro _
  have nz : 0<(units a N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  exact (log_le_iff_le_exp nz).mp ((div_lt_iff₀ time).mp paid).le

theorem alphabet_rate {X : ℕ→Type} {δ : ℝ} {a : ℚ} (degree : 0<δ) (positive : (0:ℝ)<a) :
    Rate (X:=X) (a:ℝ) (fun N _=>alphabet δ a N) := by
  refine ⟨positive.le,fun ε ep=>?_⟩
  have upper := (alphabetScale δ a degree positive).eventually (gt_mem_nhds (lt_add_of_pos_right _ ep))
  filter_upwards [upper,timeTop.eventually_gt_atTop 0] with N paid time
  intro _
  have nz : 0<(alphabet δ a N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  exact (log_le_iff_le_exp nz).mp ((div_lt_iff₀ time).mp paid).le

theorem narrow_rate {X : ℕ→Type} {δ η : ℝ} {a : ℚ} {fields degree actual : Cost X}
    (degreePos : 0<δ) (positive : (0:ℝ)<a)
    (fieldsRate : Rate η fields) (degreeRate : Rate 0 degree)
    (support : ∀ᶠ N : ℕ in atTop,∀ x,actual N x ≤ fields N x*degree N x*alphabet δ a N) :
    Rate (η+(a:ℝ)) actual := by
  have each := alphabet_rate (X:=X) degreePos positive
  have paid := (fieldsRate.mul degreeRate).mul each
  rw [add_zero] at paid
  exact paid.mono support

theorem retained {X : ℕ→Type} {column privateBase : ℚ} {mainDegree wideDegree restRate : ℝ}
    {extra columns rows : Cost X} (positive : (0:ℝ)<column) (gap : (column:ℝ)<privateBase)
    (main : 0 < mainDegree) (wide : 0 < wideDegree)
    (rest : Rate restRate extra) (inside : restRate < (privateBase:ℝ))
    (support : ∀ᶠ N : ℕ in atTop,∀ x,columns N x≤terminal mainDegree column N+
      terminal wideDegree column N + units column N+extra N x)
    (quota : ∀ᶠ N : ℕ in atTop,∀ x,32*units privateBase N≤rows N x) :
    ∀ᶠ N : ℕ in atTop,∀ x,32*columns N x≤rows N x := by
  have known := units_rate (X:=X) positive
  have three := (Rate.c 3).left known
  let upper := max (column:ℝ) restRate
  have room : upper < (privateBase:ℝ) := max_lt gap inside
  have counted := PrivateSurplusRateCm.columns
    ((three.widen (le_max_left _ _)).add (rest.widen (le_max_right _ _))) room
  filter_upwards [Wave3GMainColumnVolume.main_small main positive 1 zero_lt_one,
    Wave3GMainColumnVolume.main_small wide positive 1 zero_lt_one,counted,support,quota]
    with N cm cw total columnsFit rowsFit
  intro x
  have first : terminal mainDegree column N≤units column N := by
    exact_mod_cast (show (terminal mainDegree column N:ℝ)≤(units column N:ℝ) by simpa only [terminal,one_mul] using cm)
  have second : terminal wideDegree column N≤units column N := by
    exact_mod_cast (show (terminal wideDegree column N:ℝ)≤(units column N:ℝ) by simpa only [terminal,one_mul] using cw)
  have bounded : columns N x≤3*units column N+extra N x := by
    have bound := columnsFit x
    omega
  exact (Nat.mul_le_mul_left 32 (bounded.trans (total x))).trans (rowsFit x)

end CofinalSplitRankSurplusCm

#print axioms CofinalSplitRankSurplusCm.narrow_rate
#print axioms CofinalSplitRankSurplusCm.retained
