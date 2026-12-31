/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripRationalTranscriptCm
public import BitTapeTrialWidth
public import Batteries.Tactic.OpenPrivate
import all BitTapeTrialWidth
public import BandParentCm

public section

/-! The ordinary rational reader fixes the reached BandParent charge.
Project its accepted bit, consumed prefix and factor receipt to the
original grouped rank step. -/
noncomputable section
namespace NarrowRationalReadStepCm

open BitTape BitXCode
open BitYSource.Rank (Request)
open NarrowGroupedStripRationalTranscriptCm (Step)
open NarrowGroupedStripRationalSoundCm (job)
open NarrowGroupedStripRankReplayCm (answer rankPrice)
open FifthPrintedGateWiring (Report)
open TreeIO (width)
open BandParentCm (openProgram)

set_option autoImplicit false
set_option maxRecDepth 31500
set_option maxHeartbeats 5450000

@[expose] def flags (j : BandParentCm.Job) (rat : Report) :=
  BitPrivatePointInput.acceptTest j.quotient.cutoff j.quotient.cofactor rat.factors

@[expose] def fee (j : BandParentCm.Job) (rat : Report) :=
  TreeIO.bill openProgram j.input j.ready true j.parseCost+1+(BandScreenCm.price j.quotient rat+2+1)

theorem read_step {N : ℕ} {entry ctx : T} {R : Request N} {bulk : Bool}
    {field limit i fuel cap : ℕ} {used left : List Bool} {rat : Report}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (width : i.size ≤ BitYSource.Rank.width R.s) (got : Trial.got R i=true)
    (valid : (job R bulk i).valid=true)
    (read : BitYSource.read rh grh false N R.params.base R.params.y
      (job R bulk i).quotient.cofactor (used++left)=some (rat,left)) :
    let j := job R bulk i
    Step entry ctx bulk R field limit i fuel cap (answer bulk field R i (flags j rat) rat)
      used (rankPrice entry ctx bulk field R i limit fuel cap (flags j rat) rat (fee j rat)) := by
  intro j
  obtain ⟨coins,eq,ran⟩ := BandParentCm.reached rh grh j valid read
  have same : used=coins := List.append_cancel_right eq
  subst coins
  have output : BandScreenCm.result j.quotient rat=BandCandidateArchiveCm.reply (flags j rat) rat := rfl
  rw [output] at ran
  rw [←NarrowGroupedStripRationalSoundCm.const R bulk i] at ran
  exact .report rat (flags j rat) width got valid output ran

theorem report_width {N : ℕ} {R : Request N} {bulk : Bool} {i : ℕ} {used left : List Bool} {rat : Report}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (read : BitYSource.read rh grh false N R.params.base R.params.y
      (job R bulk i).quotient.cofactor (used++left)=some (rat,left)) :
    width (ScreenReport.output rat) ≤ Trial.fs (3*N.size+1)+4 := by
  exact Trial.output_bound (BitYSource.Point.report_ok rh grh false N R.params.base R.params.y
    (job R bulk i).quotient.cofactor rat (used++left) left read)

theorem quotient_bits {N : ℕ} {R : Request N} {bulk : Bool} {i limit : ℕ}
    (sized : R.sized limit) (ordinal : i.size ≤ BitYSource.Rank.width R.s) :
    (job R bulk i).raw.cofactor.size ≤ Request.pointCap true limit ∧
    (job R bulk i).quotient.cofactor.size ≤ Request.pointCap true limit := by
  have raw : (job R bulk i).raw.cofactor.size ≤ Request.pointCap true limit :=
    (R.point_width true sized i ordinal).a
  have small : (job R bulk i).quotient.cofactor≤(job R bulk i).raw.cofactor := Nat.div_le_self _ _
  exact ⟨raw,(Nat.size_le_size small).trans raw⟩

end NarrowRationalReadStepCm

#print axioms NarrowRationalReadStepCm.read_step
#print axioms NarrowRationalReadStepCm.report_width
#print axioms NarrowRationalReadStepCm.quotient_bits
