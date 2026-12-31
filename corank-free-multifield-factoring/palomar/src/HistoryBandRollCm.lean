/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryOpenedBandCm
public import Batteries.Tactic.OpenPrivate
public import CorrectedRuntimeBandQueueCm
import all CorrectedRuntimeBandQueueCm
import all HistoryDemandEmitCm
import all AnchorBandBody

public section

/-! Roll the actual current frontier exactly once, even though the
demand survey read all earlier archives on copies. -/
noncomputable section
namespace HistoryBandRollCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open CorrectedRuntimeBandQueueCm (Job core input schedule readFee rolledFee)
open BandTargetWindowFramesCm (suffix)
open HistoryDemandEmitCm (surveyState)
open HistoryDemandLiveInputCm (Port Live)
open LaterBandTargetLatchCm (latch missed)
open PairedBandTargetQueueCm (Tag frames)
open private loaded roll rolled from CorrectedRuntimeBandQueueCm

set_option maxRecDepth 34000
set_option maxHeartbeats 4500000

private def runtimeLink : Link CorrectedRuntimeBandQueueCm.Port Port where
  toSlot i := some (.inl (.inl (.inr i)))
  fromSlot | .inl (.inl (.inr i)) => some i | _ => none
  forward := by intro i p h; cases h; rfl
  backward := by rintro (((_|_)|_)|_) i h <;> cases h; rfl

@[expose] def retained (seed : Store CappedPrivateFirstBandCm.Port Cell) (runtime : Store CorrectedRuntimeBandQueueCm.Port Cell)
    (firstKeys laterKeys : List Cell) (bad : Bool) : Store Live Cell :=
  PrivateSeededPairedBandsCm.bank (PrivateSeededRuntimeBandCm.bank seed runtime) [] firstKeys laterKeys (latch bad)

@[expose] def returned (seed : Store CappedPrivateFirstBandCm.Port Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (j : Job) (js : List Job)
    (past front new : List Public) (firstKeys laterKeys provenance size demands : List Cell) (bad : Bool) : Store Live Cell :=
  retained seed (CorrectedRuntimeBandQueueCm.bank
    (core c s is (stream front).reverse (stream new).reverse (tape j.context) (suffix j.band) size demands)
    (schedule js) [.mark] (stream past).reverse provenance) firstKeys laterKeys bad

def openBlock := runtimeLink.subcall CorrectedRuntimeBandQueueCm.readSchedule
def closeBlock := runtimeLink.subcall roll

theorem opened (seed : Store CappedPrivateFirstBandCm.Port Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (j : Job) (js : List Job)
    (past front : List Public) (firstKeys laterKeys provenance : List Cell) (bad : Bool) :
    openBlock.Exec
      (surveyState (retained seed (input c s is (j::js) (stream front).reverse (stream past).reverse provenance)
        firstKeys laterKeys bad) [] [])
      (surveyState (HistoryOpenedBandCm.state seed c s is j js past front firstKeys laterKeys provenance bad) [] [])
      (readFee j) := by
  apply runtimeLink.subrun (loaded c s is j js (stream front).reverse (stream past).reverse provenance)
  · intro i; rfl
  · intro i; rfl
  · rintro (((_|_)|e)|(_|u)) h
    · rfl
    · cases h
    · cases e <;> rfl
    · rfl
    · cases u
      rfl

private theorem stream_append (x y : List Public) : stream (x++y) = stream x ++ stream y := by
  simp [stream, batch, List.flatMap_append]

theorem closed (seed : Store CappedPrivateFirstBandCm.Port Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (j : Job) (js : List Job)
    (past front new : List Public) (firstKeys laterKeys provenance size demands : List Cell) (bad : Bool) :
    closeBlock.Exec
      (surveyState (returned seed c s is j js past front new firstKeys laterKeys provenance size demands bad) [] [])
      (surveyState (retained seed (input c s is js (stream new).reverse (stream (past++front)).reverse
        ((BandProgressTapesCm.tagged size demands).reverse++provenance)) firstKeys laterKeys bad) [] [])
      (rolledFee (stream front).reverse (stream new).reverse (tape j.context) (suffix j.band) size demands) := by
  apply runtimeLink.subrun (rolled c s is js (stream front).reverse (stream new).reverse
    (tape j.context) (suffix j.band) size demands (stream past).reverse provenance)
  · intro i; rfl
  · intro i
    simp only [Link.get, runtimeLink, HistoryDemandEmitCm.surveyState,
      HistoryDemandLiveInputCm.bank, retained, PrivateSeededPairedBandsCm.bank, PrivateSeededRuntimeBandCm.bank,
      stream_append, List.reverse_append, Sum.elim_inr]
  · rintro (((_|_)|e)|(_|u)) h
    · rfl
    · cases h
    · cases e <;> rfl
    · rfl
    · cases u
      rfl

def lap := (openBlock.draw.seq HistoryPairedAcceptCm.block).seq closeBlock.draw

theorem lap_run (seed : Store CappedPrivateFirstBandCm.Port Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (j : Job) (js : List Job)
    (past front new : List Public) (firstKeys laterKeys provenance size demands : List Cell) (bad : Bool)
    (report : List Bool) (tags : List Tag) (coins : List Bool) (work : ℕ)
    (scan :
      let raw := HistoryOpenedBandCm.state seed c s is j js past front firstKeys laterKeys provenance bad
      let got := returned seed c s is j js past front new firstKeys ((frames tags).reverse++laterKeys) provenance
        size demands (bad || missed report)
      HistoryPairedAcceptCm.block.Exec (surveyState raw [] []) (surveyState got [] []) coins work) :
    lap.Exec
      (surveyState (retained seed (input c s is (j::js) (stream front).reverse (stream past).reverse provenance)
        firstKeys laterKeys bad) [] [])
      (surveyState (retained seed (input c s is js (stream new).reverse (stream (past++front)).reverse
        ((BandProgressTapesCm.tagged size demands).reverse++provenance)) firstKeys ((frames tags).reverse++laterKeys)
        (bad || missed report)) [] [])
      coins (readFee j+1+work+1+
        rolledFee (stream front).reverse (stream new).reverse (tape j.context) (suffix j.band) size demands) := by
  have a := opened seed c s is j js past front firstKeys laterKeys provenance bad
  have b := closed seed c s is j js past front new firstKeys ((frames tags).reverse++laterKeys)
    provenance size demands (bad || missed report)
  simpa only [lap, List.nil_append, List.append_nil] using (a.draw.seq scan).seq b.draw

end HistoryBandRollCm

#print axioms HistoryBandRollCm.lap_run
