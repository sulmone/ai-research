/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalSplitPrivateColumnPlanCm
import all RationalBandSpecsCm
import all CofinalExecutablePlanCm

@[expose] public section

/-! Narrow the private slack inside the existing strict clock gap.
The resulting one literal pays an oversampled Main row batch. -/
noncomputable section
namespace CofinalOversampleSelectedPlanCm

open Filter Real Coppersmith
open FixedCofinalParametersCm (Parameters)
open CofinalGeneratedRoomCm (Room)
open CofinalExecutablePlanCm (withSlack)
open CofinalSplitPrivateColumnPlanCm (index literal)
open CofinalScheduledWinsCm (coefficient)
open ScheduledNativeClockCm (gen)
open RationalBandSpecsCm (value encode value_encode)

set_option autoImplicit false
set_option maxRecDepth 37500
set_option maxHeartbeats 7800000

theorem selected (ε : ℝ) (positive : 0<ε) :
    ∃ (target : ℝ) (g : ℕ) (room : Room target g) (column privateRates : Parameters)
      (ζ margin : ℚ) (k padding : ℕ),
      0<(ζ:ℝ) ∧ (ζ:ℝ)≤1/4000 ∧ (ζ:ℝ)/32≤ε/2 ∧
      0<(margin:ℝ) ∧ (margin:ℝ) ≤ room.reserve ∧ 15 ≤ k ∧
      k=index column privateRates margin padding ∧ gen k=g ∧
      value column.base=room.common ∧ value column.slack=ζ ∧ value privateRates.slack=ζ ∧
      (value column.base:ℝ)<value privateRates.base ∧
      2*(value privateRates.base:ℝ)+(ζ:ℝ)<coefficient k ∧
      coefficient k<C_m+ε/4 ∧
      column.descending=room.parameters.descending ∧ column.auxiliaryCount=room.parameters.auxiliaryCount ∧
      column.algebraic=room.parameters.algebraic := by
  obtain ⟨target,g,room,col,priv,z,margin,k,padding,zPos,zSmall,zFit,mPos,mFit,late,oldIndex,oldGen,
    colBase,oldColSlack,oldPrivSlack,separated,roomFits,outer,specs,count,alg⟩ :=
    CofinalSplitPrivateColumnPlanCm.selected ε positive
  have gap : 0<coefficient k-2*(value priv.base:ℝ) := sub_pos.mpr roomFits
  obtain ⟨ζ,pos,bound⟩ := exists_rat_btwn (lt_min zPos gap)
  have narrower := bound.le.trans (min_le_left _ _)
  have ζ0 : 0≤ζ := (Rat.cast_nonneg (K:=ℝ)).mp pos.le
  have ζ1 : ζ≤1 := by exact_mod_cast (narrower.trans (zSmall.trans (by norm_num)) : (ζ:ℝ)≤1)
  let column := withSlack col ζ ζ0 ζ1
  let privateRates := withSlack priv ζ ζ0 ζ1
  have colSlack : value column.slack=ζ := value_encode ζ ζ0 (ζ1.trans (by norm_num))
  have privSlack : value privateRates.slack=ζ := value_encode ζ ζ0 (ζ1.trans (by norm_num))
  obtain ⟨next,⟨pad,literalEq,generation,inner,edge⟩,nextLate⟩ :=
    ((room.cofinal_for (literal column privateRates margin)).and_eventually (eventually_ge_atTop (15:ℕ))).exists
  have genEq : gen next = gen k := generation.trans oldGen.symm
  have same : coefficient next=coefficient k := by
    unfold coefficient
    rw [genEq]
  refine ⟨target,g,room,column,privateRates,ζ,margin,next,pad,pos,narrower.trans zSmall,
    (div_le_div_of_nonneg_right narrower (by norm_num)).trans zFit,mPos,mFit,nextLate,literalEq,generation,
    colBase,colSlack,privSlack,separated,?_,same.trans_lt outer,specs,count,alg⟩
  change 2*(value priv.base:ℝ)+(ζ:ℝ)<coefficient next
  rw [same]
  linarith only [bound.trans_le (min_le_right _ _)]

end CofinalOversampleSelectedPlanCm

#print axioms CofinalOversampleSelectedPlanCm.selected
