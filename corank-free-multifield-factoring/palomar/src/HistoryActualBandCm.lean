/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryBandRollCm
public import Batteries.Tactic.OpenPrivate
public import CorrectedRuntimeBandQueueCm
import all CorrectedRuntimeBandQueueCm
import all HistoryDemandEmitCm
import all SharedProbeTablesCm

public section

/-! Execute the mixed history callback as a real later-band lap, with
the exact ordinary archive roll and HistoryBandRollCm.retained private receipts. -/
noncomputable section
namespace HistoryActualBandCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape width)
open CappedPrivateDescendantDemandCm (Record)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open CorrectedRuntimeBandQueueCm (Job core input schedule readFee rolledFee)
open BandTargetWindowFramesCm (suffix windows)
open BandDemandTargetMountCm (keys)
open HistoryDemandEmitCm (surveyState install)
open HistoryOpenedBandCm (metadata requests cascade dispatchFee)
open HistoryBandRollCm (returned)
open HistoryDemandLiveInputCm (Port Live)
open LaterBandTargetLatchCm (latch missed)
open PairedBandTargetQueueCm (Tag frames)
open HistoryDemandSurveyCm (mainFrame mainKeys mainFee)
open private widthPort demands from CorrectedRuntimeBandQueueCm

set_option maxRecDepth 36000
set_option maxHeartbeats 6800000

set_option linter.unusedSimpArgs false in
private theorem finish_alias {N : ℕ} (seed : Store CappedPrivateFirstBandCm.Port Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (j : Job) (js : List Job)
    (main : List (Record N)) (past front new : List Public)
    (firstKeys laterKeys added provenance : List Cell) (bad doneBad : Bool) :
    let raw := HistoryOpenedBandCm.state seed c s is j js past front firstKeys laterKeys provenance bad
    let hdr := metadata j main past front
    let req := requests j main past front
    let size := tape (num hdr.u)
    let deps := Emit.stream hdr.u req 0
    let ready := install raw size deps
    let q := BandDemandTargetMountCm.bank (cascade c j main past front)
      (CorrectedBandTargetQueueCm.input s is (windows j.band (keys req)) []) (suffix j.band) [] []
    let t := PairedBandTargetQueueCm.bank (CorrectedBandTargetQueueCm.input s is [] (stream new).reverse)
      [] added (latch doneBad)
    HistoryPairedAcceptCm.withPair (HistoryBandTargetsCm.withQueue (surveyState ready [] []) q) t =
      surveyState (returned seed c s is j js past front new firstKeys added provenance size deps doneBad) [] [] := by
  intro raw hdr req size deps ready q t
  funext p
  rcases p with (((a|((pastPort|(((base|wu)|cu)|(dst|extra))|scratch)|runExtra))|latchPort)|surveyPort)
  all_goals
    try first
    | cases base
    | cases wu
    | cases cu
    | cases extra
    | cases scratch
    | cases runExtra
    | cases latchPort
    | cases surveyPort
  all_goals
    simp [HistoryPairedAcceptCm.withPair, HistoryPairedAcceptCm.pairLink, HistoryBandTargetsCm.withQueue,
      HistoryBandTargetsCm.queueLink, surveyState, HistoryDemandLiveInputCm.bank,
      ready, raw, HistoryOpenedBandCm.state, returned, HistoryBandRollCm.retained, install,
      HistoryDemandEmitCm.widthWire, HistoryDemandEmitCm.demandWire, widthPort, demands, q, t,
      cascade, size, deps, hdr, req, PrivateSeededPairedBandsCm.bank, PrivateSeededRuntimeBandCm.bank,
      CorrectedRuntimeBandQueueCm.bank, CorrectedLedgerNextBandCm.bank, core, BandDemandTargetMountCm.bank,
      BandLowerDependenciesCm.bank, BandLowerDependenciesCm.update, BandRequestFeedCm.bank,
      PairedBandTargetQueueCm.bank, Sum.elim, CascadeTerminalWireCm.resultWidth, CascadeTerminalWireCm.resultRequests]

@[expose] def fee {N : ℕ} (j : Job) (firstLo firstHi M : ℕ) (main : List (Record N))
    (past front new : List Public) (report : List Bool) (work : ℕ) :=
  let hdr := metadata j main past front
  let req := requests j main past front
  readFee j+1+(dispatchFee j firstLo firstHi M main past front+1+(work+2*report.length+1))+1+
    rolledFee (stream front).reverse (stream new).reverse (tape j.context) (suffix j.band)
      (tape (num hdr.u)) (Emit.stream hdr.u req 0)

theorem ran {N : ℕ} (seed : Store CappedPrivateFirstBandCm.Port Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (j : Job) (js : List Job)
    (main : List (Record N)) (past front : List Public)
    (firstKeys laterKeys provenance : List Cell) (bad : Bool) (firstLo firstHi M : ℕ)
    {fair : Stream} {new : List Public} {report : List Bool} {tags : List Tag} {coins : List Bool} {work : ℕ}
    (trace : PairedBandTargetQueueCm.Trace s is fair (windows j.band (keys (requests j main past front)))
      [] new report tags coins work)
    (mainRead : seed CappedPrivateFirstBandCm.ledger = (batch (mainFrame firstLo firstHi) main).reverse)
    (fitsCtx : width (BandLowerDependenciesCm.bounds j.lower j.upper) ≤ M)
    (fitsCount : (main.length+(past++front).length).size ≤ M)
    (fitsMain : ∀ r ∈ main, width (mainFrame firstLo firstHi r) ≤ M ∧
      Survey.wr (mainKeys j.lower j.upper r) ≤ M ∧ mainFee j.lower j.upper r ≤ M)
    (fitsPublic : ∀ r ∈ past++front, width (CorrectedPublicLowerDemandCm.frame r) ≤ M ∧
      Survey.wr (CorrectedPublicLowerDemandCm.labels j.lower j.upper r) ≤ M ∧
      CorrectedPublicLowerDemandCm.quote j.lower j.upper r ≤ M) :
    let hdr := metadata j main past front
    let req := requests j main past front
    let progress := BandProgressTapesCm.tagged (tape (num hdr.u)) (Emit.stream hdr.u req 0)
    Draw.Covers fair 0 coins ∧ HistoryBandRollCm.lap.Exec
      (surveyState (HistoryBandRollCm.retained seed (input c s is (j::js) (stream front).reverse (stream past).reverse provenance)
        firstKeys laterKeys bad) [] [])
      (surveyState (HistoryBandRollCm.retained seed (input c s is js (stream new).reverse (stream (past++front)).reverse
        (progress.reverse++provenance)) firstKeys ((frames tags).reverse++laterKeys) (bad || missed report)) [] [])
      coins (fee j firstLo firstHi M main past front new report work) := by
  intro hdr req progress
  let raw := HistoryOpenedBandCm.state seed c s is j js past front firstKeys laterKeys provenance bad
  let size := tape (num hdr.u)
  let deps := Emit.stream hdr.u req 0
  let ready := install raw size deps
  have spare : ready (.inr .spare) = [] := by
    simp [ready, raw, HistoryOpenedBandCm.state, install, HistoryDemandEmitCm.widthWire, HistoryDemandEmitCm.demandWire,
      PrivateSeededPairedBandsCm.bank]
  have cert : ready PrivateSeededPairedBandsCm.laterKeyPort = laterKeys := by
    simp [ready, raw, HistoryOpenedBandCm.state, install, HistoryDemandEmitCm.widthWire, HistoryDemandEmitCm.demandWire,
      PrivateSeededPairedBandsCm.bank, PrivateSeededPairedBandsCm.laterKeyPort]
  have fail : ready PrivateSeededPairedBandsCm.failurePort = latch bad := by
    simp [ready, raw, HistoryOpenedBandCm.state, install, HistoryDemandEmitCm.widthWire, HistoryDemandEmitCm.demandWire,
      PrivateSeededPairedBandsCm.bank, PrivateSeededPairedBandsCm.failurePort]
  have stage := HistoryOpenedBandCm.run seed c s is j js main past front firstKeys laterKeys provenance bad
    firstLo firstHi M mainRead fitsCtx fitsCount fitsMain fitsPublic
  obtain ⟨covered, scanned⟩ := HistoryPairedAcceptCm.accepted ready (cascade c j main past front) s is j.band req
    laterKeys bad _ trace spare cert fail (surveyState raw [] []) stage
  have exactEnd := finish_alias seed c s is j js main past front new firstKeys laterKeys
    ((frames tags).reverse++laterKeys) provenance bad (bad || missed report)
  change HistoryPairedAcceptCm.block.Exec _ _ _ _ at scanned
  rw [exactEnd] at scanned
  exact ⟨covered, HistoryBandRollCm.lap_run seed c s is j js past front new firstKeys laterKeys provenance size deps
    bad report tags coins _ scanned⟩

end HistoryActualBandCm

#print axioms HistoryActualBandCm.ran
