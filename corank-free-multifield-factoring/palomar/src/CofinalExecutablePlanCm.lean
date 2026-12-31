/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalGeneratedRoomCm
public import WideEnumeratedCofinalPlanCm
public import ScheduledNativeClockCm
public import Batteries.Tactic.OpenPrivate
public import FixedCofinalParametersCm
import all FixedCofinalParametersCm

public section

/-! Choose the precise decoded packet and its executable rate margin
before the integer input is known. -/
noncomputable section
namespace CofinalExecutablePlanCm

open BitTape Filter Coppersmith
open FixedCofinalParametersCm (Parameters)
open RationalBandSpecsCm (encode value value_encode)
open CofinalGeneratedRoomCm (Room)
open private at_most_one from FixedCofinalParametersCm

set_option maxRecDepth 35000
set_option maxHeartbeats 6000000

def withSlack (p : Parameters) (ζ : ℚ) (positive : 0≤ζ) (bounded : ζ≤1) : Parameters :=
  { p with slack := encode ζ positive (bounded.trans (by norm_num)), slackBound := at_most_one positive bounded }

theorem base (p : Parameters) (reserve : ℚ) (N : ℕ) (pos : 0<N) :
    PrivateArrayQuotaMountCm.B (WideEnumeratedCofinalPlanCm.query p reserve N pos).privateQuery=value p.base := by rfl

theorem slack (p : Parameters) (reserve : ℚ) (N : ℕ) (pos : 0<N) :
    PrivateArrayQuotaMountCm.slack (WideEnumeratedCofinalPlanCm.query p reserve N pos).privateQuery=value p.slack := by rfl

theorem selected (slackLimit : ℝ) (positive : 0<slackLimit) :
    ∃ (g : ℕ) (room : Room slackLimit g) (ζ margin : ℚ)
      (hz : 0≤ζ) (bz : ζ≤1) (k padding : ℕ),
      let p := withSlack room.parameters ζ hz bz
      0<(ζ:ℝ) ∧ (ζ:ℝ)/32 ≤ slackLimit/2 ∧ 0<(margin:ℝ) ∧ (margin:ℝ) ≤ room.reserve ∧
      15 ≤ k ∧ k=WideEnumeratedCofinalPlanCm.index p margin padding ∧
      ScheduledNativeClockCm.gen k=g ∧
      room.workRate<(BitYCutoffCm.coefficient (ScheduledNativeClockCm.gen k):ℝ) ∧
      (BitYCutoffCm.coefficient (ScheduledNativeClockCm.gen k):ℝ)<C_m+slackLimit/4 ∧
      ∀ N (pos : 0<N),
        let q := (WideEnumeratedCofinalPlanCm.query p margin N pos).privateQuery
        PrivateArrayQuotaMountCm.B q=room.common ∧ PrivateArrayQuotaMountCm.slack q=ζ := by
  obtain ⟨g,⟨room⟩⟩ := CofinalGeneratedRoomCm.exists_plan slackLimit positive
  obtain ⟨ζ,ζpos,ζsmall⟩ := exists_rat_btwn (show (0:ℝ) < min 1 (slackLimit/16) from
    lt_min zero_lt_one (by positivity))
  obtain ⟨margin,marginPos,marginSmall⟩ := exists_rat_btwn room.reservePos
  have hz : 0≤ζ := by exact_mod_cast ζpos.le
  have bz : ζ≤1 := by exact_mod_cast ζsmall.le.trans (min_le_left _ _)
  let p := withSlack room.parameters ζ hz bz
  let literal := WideEnumeratedCofinalPlanCm.plan p margin
  obtain ⟨k,⟨pad,indexEq,generation,inner,outer⟩,enough⟩ :=
    ((room.cofinal_for literal).and_eventually (eventually_ge_atTop (15:ℕ))).exists
  have loss : (ζ:ℝ)/32 ≤ slackLimit/2 := by
    have h := ζsmall.le.trans (min_le_right _ _)
    linarith only [h,positive]
  refine ⟨g,room,ζ,margin,hz,bz,k,pad,ζpos,loss,marginPos,marginSmall.le,enough,indexEq,generation,inner,outer,?_⟩
  intro N pos
  exact ⟨(base p margin N pos).trans room.baseValue,
    (slack p margin N pos).trans (value_encode ζ hz (bz.trans (by norm_num)))⟩

end CofinalExecutablePlanCm

#print axioms CofinalExecutablePlanCm.selected
