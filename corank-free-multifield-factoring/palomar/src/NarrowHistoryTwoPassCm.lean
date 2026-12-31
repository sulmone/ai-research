/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowHistoryProducerCm
public import NarrowFirstResultHandoffCm

public section

/-! Save the first narrow result and its miss latch before running later bands. -/
noncomputable section
namespace NarrowHistoryTwoPassCm

open BitTape BitXCode
open ExpandedRadixRecoveryCm (injection)
open NarrowHistoryDensePortsCm (History)
open NarrowFirstResultHandoffCm (bank ready firstAt firstMiss)

set_option maxRecDepth 37000
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 155000

abbrev Tape := NarrowFirstResultHandoffCm.Tape
private def onHistory := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)

def block (first later : Draw.Block History) :=
  ((onHistory.drawSub first).seq NarrowFirstResultHandoffCm.block.draw).seq (onHistory.drawSub later)

@[expose] def firstStage := NarrowHistoryProducerCm.callback.seq HistoryBandRollCm.closeBlock.draw

def fixedBlock := block firstStage NarrowHistoryProducerCm.roll

/-- The first public archive becomes the initial frontier of the later
loop before the first certificate and miss tapes are transferred. -/
theorem first_rolled (seed : Store CappedPrivateFirstBandCm.Port Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ)
    (j : CorrectedRuntimeBandQueueCm.Job) (js : List CorrectedRuntimeBandQueueCm.Job)
    (past front new : List CorrectedPrivateSurveyCm.Public)
    (firstKeys laterKeys provenance size demands : List Cell) (beforeMiss afterMiss : Bool)
    {coins : List Bool} {work : ℕ}
    (first : NarrowHistoryProducerCm.callback.Exec
      (HistoryDemandEmitCm.surveyState (HistoryOpenedBandCm.state seed c s is j js past front
        firstKeys [] provenance beforeMiss) [] [])
      (HistoryDemandEmitCm.surveyState (HistoryBandRollCm.returned seed c s is j js past front new
        firstKeys laterKeys provenance size demands afterMiss) [] []) coins work) :
    ∃ paid,firstStage.Exec (HistoryDemandEmitCm.surveyState (HistoryOpenedBandCm.state seed c s is j js past front
      firstKeys [] provenance beforeMiss) [] [])
      (NarrowHistoryRollCm.state seed c s is js (past++front) new firstKeys laterKeys
        ((BandProgressTapesCm.tagged size demands).reverse++provenance) afterMiss) coins paid := by
  have close := HistoryBandRollCm.closed seed c s is j js past front new firstKeys laterKeys
    provenance size demands afterMiss
  exact ⟨_,by simpa only [firstStage,NarrowHistoryRollCm.state,List.append_nil] using first.seq close.draw⟩

@[expose] def laterAt : Tape := .inl (.inl PrivateSeededPairedBandsCm.laterKeyPort)
@[expose] def laterMiss : Tape := .inl (.inl PrivateSeededPairedBandsCm.failurePort)

private theorem preserve {P : Draw.Block History} {m out : Store History Cell} {coins : List Bool} {work : ℕ}
    (ran : P.Exec m out coins work) (saved : List Cell) :
    (onHistory.drawSub P).Exec (bank m saved) (bank out saved) coins work :=
  onHistory.drawRun ran (fun _=>rfl) (fun _=>rfl) (by
    rintro (p|_) off
    · cases (off.symm.trans (onHistory.forward p (.inl p) rfl))
    · rfl)

theorem reached {first later : Draw.Block History} {initial opened done : Store History Cell}
    {coins suffix : List Bool} {front tail : ℕ} {fair : Stream}
    (a : first.Exec initial opened coins front)
    (aFair : Draw.Covers fair 0 coins)
    (blank : opened (.inl PrivateSeededPairedBandsCm.firstKeyPort)=[])
    (b : later.Exec (ready opened) done suffix tail)
    (bFair : Draw.Covers (Fair.drop coins.length fair) 0 suffix) :
    let saved := opened (.inl PrivateSeededPairedBandsCm.failurePort)
    ∃ work, (block first later).Exec (bank initial []) (bank done saved) (coins++suffix) work ∧
      Draw.Covers fair 0 (coins++suffix) := by
  intro saved
  have began := preserve a []
  have mark := NarrowFirstResultHandoffCm.reached opened blank
  have after := preserve b saved
  have fairAfter : Draw.Covers fair (0+coins.length) suffix := by
    simpa only [Nat.zero_add,Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp bFair)
  exact ⟨_,by simpa only [block,List.append_nil] using (began.seq mark.draw).seq after,
    Draw.covers_append.mpr ⟨aFair,fairAfter⟩⟩

end NarrowHistoryTwoPassCm

#print axioms NarrowHistoryTwoPassCm.reached
#print axioms NarrowHistoryTwoPassCm.first_rolled
