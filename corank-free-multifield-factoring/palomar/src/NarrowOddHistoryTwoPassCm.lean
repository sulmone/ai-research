/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddHistoryCallbackCm
public import NarrowHistoryTwoPassCm

@[expose] public section

/-! Save the actual first odd-complete certificate log and its latch.
Continue the same history roll with the odd-complete callback. -/
noncomputable section
namespace NarrowOddHistoryTwoPassCm

open BitTape
open NarrowFirstResultHandoffCm (bank ready)
open NarrowHistoryDensePortsCm (History)

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8200000

abbrev Tape := NarrowHistoryTwoPassCm.Tape

def first := (NarrowOddHistoryCallbackCm.fixed true).seq HistoryBandRollCm.closeBlock.draw
def later := NarrowHistoryRollCm.block (NarrowOddHistoryCallbackCm.fixed true)
def block := NarrowHistoryTwoPassCm.block first later

theorem first_rolled (seed : Store CappedPrivateFirstBandCm.Port Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ)
    (j : CorrectedRuntimeBandQueueCm.Job) (js : List CorrectedRuntimeBandQueueCm.Job)
    (past front new : List CorrectedPrivateSurveyCm.Public)
    (firstKeys laterKeys provenance size demands : List Cell) (beforeMiss afterMiss : Bool)
    {coins : List Bool} {work : ℕ}
    (run : (NarrowOddHistoryCallbackCm.fixed true).Exec
      (HistoryDemandEmitCm.surveyState (HistoryOpenedBandCm.state seed c s is j js past front
        firstKeys [] provenance beforeMiss) [] [])
      (HistoryDemandEmitCm.surveyState (HistoryBandRollCm.returned seed c s is j js past front new
        firstKeys laterKeys provenance size demands afterMiss) [] []) coins work) :
    ∃ paid,first.Exec (HistoryDemandEmitCm.surveyState (HistoryOpenedBandCm.state seed c s is j js past front
        firstKeys [] provenance beforeMiss) [] [])
      (NarrowHistoryRollCm.state seed c s is js (past++front) new firstKeys laterKeys
        ((BandProgressTapesCm.tagged size demands).reverse++provenance) afterMiss) coins paid := by
  have close := HistoryBandRollCm.closed seed c s is j js past front new firstKeys laterKeys
    provenance size demands afterMiss
  exact ⟨_,by simpa only [first,NarrowHistoryRollCm.state,List.append_nil] using run.seq close.draw⟩

theorem reached {initial opened done : Store History Cell} {front tail : List Bool}
    {firstWork laterWork : ℕ} {fair : Stream}
    (a : first.Exec initial opened front firstWork) (aFair : Draw.Covers fair 0 front)
    (blank : opened (.inl PrivateSeededPairedBandsCm.firstKeyPort)=[])
    (b : later.Exec (ready opened) done tail laterWork)
    (bFair : Draw.Covers (Fair.drop front.length fair) 0 tail) :
    ∃ work,block.Exec (bank initial [])
        (bank done (opened (.inl PrivateSeededPairedBandsCm.failurePort))) (front++tail) work ∧
      Draw.Covers fair 0 (front++tail) :=
  NarrowHistoryTwoPassCm.reached a aFair blank b bFair

theorem later_reached {seed : Store CappedPrivateFirstBandCm.Port Cell}
    {c : Store AnchorBandBody.Tape Cell} {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
    {firstKeys laterKeys provenance endKeys endProgress : List Cell} {bad endBad : Bool}
    {jobs : List CorrectedRuntimeBandQueueCm.Job}
    {past front pastEnd frontEnd : List CorrectedPrivateSurveyCm.Public}
    {fair : Stream} {coins : List Bool} {work : ℕ}
    (trace : NarrowHistoryRollCm.Trace (NarrowOddHistoryCallbackCm.fixed true) seed c s is firstKeys
      jobs past front laterKeys provenance bad pastEnd frontEnd endKeys endProgress endBad fair coins work) :
    later.Exec (NarrowHistoryRollCm.state seed c s is jobs past front firstKeys laterKeys provenance bad)
      (NarrowHistoryRollCm.state seed c s is [] pastEnd frontEnd firstKeys endKeys endProgress endBad)
      coins (work+1) ∧ Draw.Covers fair 0 coins :=
  NarrowHistoryRollCm.reached trace

end NarrowOddHistoryTwoPassCm

#print axioms NarrowOddHistoryTwoPassCm.first_rolled
#print axioms NarrowOddHistoryTwoPassCm.reached
#print axioms NarrowOddHistoryTwoPassCm.later_reached
