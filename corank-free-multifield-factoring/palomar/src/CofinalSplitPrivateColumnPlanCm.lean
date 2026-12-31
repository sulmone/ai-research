/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalSelectedNativePlanCm
public import FixedCofinalParametersCm
import all FixedCofinalParametersCm
import all RationalBandSpecsCm
import all CofinalExecutablePlanCm

public section

/-! Put the private quota and public column cutoff into their separate
fields of one literal plan. The public Wide and Narrow schedule keeps
the smaller coefficient. -/
noncomputable section
namespace CofinalSplitPrivateColumnPlanCm

open BitTape BitXCode Filter Real Coppersmith
open FixedCofinalParametersCm (Parameters privateQuery)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (encode value value_encode)
open ScheduledNativeClockCm (gen)
open CofinalExecutablePlanCm (withSlack)
open private at_most_one from FixedCofinalParametersCm

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 7700000

def withBase (p : Parameters) (B : ℚ) (positive : 0≤B) (bounded : B≤1) : Parameters :=
  { p with
    base := encode B positive (bounded.trans (by norm_num))
    baseBound := at_most_one positive bounded }

@[expose] def mounted (column privateRates : Parameters) (margin : ℚ) (N : ℕ) (pos : 0<N) :=
  let stock := WideEnumeratedCofinalPlanCm.query column margin N pos
  PrivateThenSetupCm.withPrivate (privateQuery privateRates N pos) stock.main.knobs
    stock.main.a stock.main.b stock.main.denominator stock.main.bounded stock.tail

@[expose] def literal (column privateRates : Parameters) (margin : ℚ) : T :=
  PlannedCompactSetupCm.schedulePlan (mounted column privateRates margin 1 (by decide))

@[expose] def index (column privateRates : Parameters) (margin : ℚ) (padding : ℕ) : ℕ :=
  EnumeratedScheduleCm.index (literal column privateRates margin) padding

theorem mounted_plan (column privateRates : Parameters) (margin : ℚ) (N : ℕ) (pos : 0<N) :
    PlannedCompactSetupCm.schedulePlan (mounted column privateRates margin N pos) =
      literal column privateRates margin := by rfl

theorem query_columns (column privateRates : Parameters) (margin : ℚ) (N : ℕ) (pos : 0<N) :
    let stock := (WideEnumeratedCofinalPlanCm.query column margin N pos).main
    let split := mounted column privateRates margin N pos
    split.a=stock.a ∧ split.b=stock.b ∧ split.knobs=stock.knobs ∧
      split.tail.right=stock.tail.right := by exact ⟨rfl,rfl,rfl,rfl⟩

theorem query_private (column privateRates : Parameters) (margin : ℚ) (N : ℕ) (pos : 0<N) :
    (mounted column privateRates margin N pos).tail.left =
      PrivatePlanInputCm.rates (privateQuery privateRates N pos) := by rfl

theorem private_index (column privateRates : Parameters) (margin : ℚ) (padding N : ℕ) (pos : 0<N) :
    let stock := WideEnumeratedCofinalPlanCm.query column margin N pos
    index column privateRates margin padding =
      EnumeratedScheduleCm.index (PlannedPrivateEntryCm.plan (privateQuery privateRates N pos)
        stock.main.knobs.tail (PrivateThenSetupCm.probeCutoff stock.main.a stock.main.b) stock.tail) padding := by rfl

theorem selected (ε : ℝ) (positive : 0<ε) :
    ∃ (target : ℝ) (g : ℕ) (room : Room target g) (column privateRates : Parameters)
      (z margin : ℚ) (k padding : ℕ),
      0<(z:ℝ) ∧ (z:ℝ)≤1/4000 ∧ (z:ℝ)/32≤ε/2 ∧ 0<(margin:ℝ) ∧
      (margin:ℝ)≤room.reserve ∧ 15≤k ∧ k=index column privateRates margin padding ∧ gen k=g ∧
      value column.base=room.common ∧ value column.slack=z ∧ value privateRates.slack=z ∧
      (value column.base:ℝ)<value privateRates.base ∧
      2*(value privateRates.base:ℝ)<(BitYCutoffCm.coefficient (gen k):ℝ) ∧
      (BitYCutoffCm.coefficient (gen k):ℝ)<C_m+ε/4 ∧
      column.descending=room.parameters.descending ∧
      column.auxiliaryCount=room.parameters.auxiliaryCount ∧ column.algebraic=room.parameters.algebraic := by
  obtain ⟨target,g,room,z,margin,z0,z1,_,_,_tp,te,zp,zs,zfit,mp,mr,_,_,_,_,_,_⟩ :=
    CofinalSelectedNativePlanCm.select ε positive
  let column := withSlack room.parameters z z0 z1
  have baseEq : value column.base=room.common := room.baseValue
  have zero : 0<(room.common:ℝ) := (b_copp_pos.trans room.narrowLower).trans room.wider
  have upper : (room.common:ℝ)<1 := room.commonCap.trans_lt (by norm_num)
  have gap : (room.common:ℝ) < (room.common:ℝ)+room.reserve/4 :=
    lt_add_of_pos_right _ (div_pos room.reservePos (by norm_num))
  obtain ⟨B,lower,high⟩ := exists_rat_btwn (lt_min upper gap)
  have B0 : 0≤ B := by exact_mod_cast (zero.trans lower).le
  have B1 : B≤1 := by exact_mod_cast high.le.trans (min_le_left _ _)
  let privateRates := withBase column B B0 B1
  have privateEq : value privateRates.base=B := by
    change value (encode B B0 (B1.trans (by norm_num)))=B
    exact value_encode _ _ _
  have slackEq : value column.slack=z := value_encode z z0 (z1.trans (by norm_num))
  let token := literal column privateRates margin
  obtain ⟨k,⟨pad,literalEq,generation,inner,outer⟩,late⟩ :=
    ((room.cofinal_for token).and_eventually (eventually_ge_atTop (15:ℕ))).exists
  refine ⟨target,g,room,column,privateRates,z,margin,k,pad,zp,zs,zfit,mp,mr,late,
    literalEq,generation,baseEq,slackEq,slackEq,?_,?_,?_,rfl,rfl,rfl⟩
  · rwa [baseEq,privateEq]
  · rw [privateEq]
    have small := high.trans_le (min_le_right _ _)
    change room.workRate < (BitYCutoffCm.coefficient (gen k):ℝ) at inner
    unfold Room.workRate at inner
    linarith only [small,inner,room.reservePos]
  · change (BitYCutoffCm.coefficient (gen k):ℝ) < C_m+target/4 at outer
    linarith only [outer,te]

end CofinalSplitPrivateColumnPlanCm

#print axioms CofinalSplitPrivateColumnPlanCm.mounted_plan
#print axioms CofinalSplitPrivateColumnPlanCm.private_index
#print axioms CofinalSplitPrivateColumnPlanCm.selected
