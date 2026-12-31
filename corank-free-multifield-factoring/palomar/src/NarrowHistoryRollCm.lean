/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryBandRollCm
public import Batteries.Tactic.OpenPrivate
public import CorrectedRuntimeBandQueueCm
import all CorrectedRuntimeBandQueueCm
import all HistoryDemandEmitCm

public section

/-! Each narrower band sees the public ledger after the preceding
band commits its actual archives. -/
noncomputable section
namespace NarrowHistoryRollCm

open BitTape BitXCode
open TreeIO (tape)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open CorrectedRuntimeBandQueueCm (Job input readFee rolledFee)
open HistoryBandRollCm (retained returned openBlock closeBlock)
open HistoryDemandEmitCm (surveyState)
open HistoryDemandLiveInputCm (Port)
open BandTargetWindowFramesCm (suffix)
open LaterBandTargetLatchCm (missed)
open private live from CorrectedRuntimeBandQueueCm

set_option maxRecDepth 34000
set_option maxHeartbeats 5400000

def active : Port := .inl (.inl (.inr live))

@[expose] def lap (search : Draw.Block Port) := (openBlock.draw.seq search).seq closeBlock.draw
def block (search : Draw.Block Port) := (lap search).again active

@[expose] def state (seed : Store CappedPrivateFirstBandCm.Port Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (jobs : List Job)
    (past front : List Public) (firstKeys laterKeys provenance : List Cell) (bad : Bool) : Store Port Cell :=
  surveyState (retained seed (input c s is jobs (stream front).reverse (stream past).reverse provenance)
    firstKeys laterKeys bad) [] []

@[expose] def fee (j : Job) (front new : List Public) (size demands : List Cell) (work : ℕ) :=
  readFee j+1+work+1+
    rolledFee (stream front).reverse (stream new).reverse (tape j.context) (suffix j.band) size demands

theorem once (search : Draw.Block Port)
    (seed : Store CappedPrivateFirstBandCm.Port Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (j : Job) (js : List Job)
    (past front new : List Public) (firstKeys laterKeys extraKeys provenance size demands : List Cell)
    (bad : Bool) (report : List Bool) {coins : List Bool} {work : ℕ}
    (scan : search.Exec
      (surveyState (HistoryOpenedBandCm.state seed c s is j js past front firstKeys laterKeys provenance bad) [] [])
      (surveyState (returned seed c s is j js past front new firstKeys (extraKeys++laterKeys) provenance
        size demands (bad || missed report)) [] []) coins work) :
    (lap search).Exec (state seed c s is (j::js) past front firstKeys laterKeys provenance bad)
      (state seed c s is js (past++front) new firstKeys (extraKeys++laterKeys)
        ((BandProgressTapesCm.tagged size demands).reverse++provenance) (bad || missed report))
      coins (fee j front new size demands work) := by
  have a := HistoryBandRollCm.opened seed c s is j js past front firstKeys laterKeys provenance bad
  have b := HistoryBandRollCm.closed seed c s is j js past front new firstKeys (extraKeys++laterKeys)
    provenance size demands (bad || missed report)
  simpa only [lap,state,fee,List.nil_append,List.append_nil] using (a.draw.seq scan).seq b.draw

inductive Trace (search : Draw.Block Port) (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (firstKeys : List Cell) :
    List Job → List Public → List Public → List Cell → List Cell → Bool →
    List Public → List Public → List Cell → List Cell → Bool → Stream → List Bool → ℕ → Prop
  | done (past front : List Public) (laterKeys provenance : List Cell) (bad : Bool) (w : Stream) :
    Trace search seed c s is firstKeys [] past front laterKeys provenance bad
      past front laterKeys provenance bad w [] 0
  | step {j : Job} {js : List Job} {past front new pastEnd frontEnd : List Public}
      {laterKeys extraKeys provenance size demands endKeys endProgress : List Cell}
      {bad endBad : Bool} {report : List Bool} {coins tail : List Bool} {work later : ℕ} {w : Stream}
      (scan : search.Exec
        (surveyState (HistoryOpenedBandCm.state seed c s is j js past front firstKeys laterKeys provenance bad) [] [])
        (surveyState (returned seed c s is j js past front new firstKeys (extraKeys++laterKeys)
          provenance size demands (bad || missed report)) [] []) coins work)
      (fair : Draw.Covers w 0 coins)
      (following : Trace search seed c s is firstKeys js (past++front) new (extraKeys++laterKeys)
        ((BandProgressTapesCm.tagged size demands).reverse++provenance) (bad || missed report)
        pastEnd frontEnd endKeys endProgress endBad (Fair.drop coins.length w) tail later) :
      Trace search seed c s is firstKeys (j::js) past front laterKeys provenance bad
        pastEnd frontEnd endKeys endProgress endBad w (coins++tail) (fee j front new size demands work+2+later)

theorem reached {search : Draw.Block Port} {seed : Store CappedPrivateFirstBandCm.Port Cell}
    {c : Store AnchorBandBody.Tape Cell} {s : Store FreshSetupEntryCm.Tape Cell} {is : List ℕ}
    {firstKeys laterKeys provenance endKeys endProgress : List Cell} {bad endBad : Bool}
    {jobs : List Job} {past front pastEnd frontEnd : List Public} {w : Stream} {coins : List Bool} {work : ℕ}
    (trace : Trace search seed c s is firstKeys jobs past front laterKeys provenance bad
      pastEnd frontEnd endKeys endProgress endBad w coins work) :
    (block search).Exec (state seed c s is jobs past front firstKeys laterKeys provenance bad)
      (state seed c s is [] pastEnd frontEnd firstKeys endKeys endProgress endBad) coins (work+1) ∧
      Draw.Covers w 0 coins := by
  have walk : (lap search).Travel active (state seed c s is jobs past front firstKeys laterKeys provenance bad)
      (state seed c s is [] pastEnd frontEnd firstKeys endKeys endProgress endBad) coins work ∧ Draw.Covers w 0 coins := by
    induction trace with
    | done => exact ⟨Draw.Runs.refl _ _,by simp [Draw.Covers]⟩
    | @step j js past front new pastEnd frontEnd laterKeys extraKeys provenance size demands endKeys endProgress
        bad endBad report coins tail work later w scan fair next ih =>
      have run := (once search seed c s is j js past front new firstKeys laterKeys extraKeys provenance size demands
        bad report scan).travel (i:=active) (by nofun)
      have suffixFair : Draw.Covers w (0+coins.length) tail := by
        simpa only [Nat.zero_add,Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp ih.2)
      exact ⟨run.trans ih.1,Draw.covers_append.mpr ⟨fair,suffixFair⟩⟩
  exact ⟨walk.1.exit rfl,walk.2⟩

end NarrowHistoryRollCm

#print axioms NarrowHistoryRollCm.reached
