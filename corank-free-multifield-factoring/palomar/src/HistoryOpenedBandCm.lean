/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryPairedAcceptCm
public import Batteries.Tactic.OpenPrivate
import all CorrectedRuntimeBandQueueCm
import all HistoryDemandEmitCm
import all SharedProbeTablesCm
import all HistoryDemandLiveInputCm

@[expose] public section

/-! A reached numerical band opens the mixed history reader on the
actual schedule-decoder context and the extant corrected ledger. -/
noncomputable section
namespace HistoryOpenedBandCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape width)
open CappedPrivateDescendantDemandCm (Record)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open CorrectedRuntimeBandQueueCm (Job core schedule)
open BandTargetWindowFramesCm (suffix windows)
open BandDemandTargetMountCm (keys)
open HistoryDemandEmitCm (surveyState install)
open HistoryDemandLiveInputCm (Port Live)
open LaterBandTargetLatchCm (latch)
open HistoryDemandSurveyCm (mainFrame mainKeys mainFee)

open private widthPort demands from CorrectedRuntimeBandQueueCm

set_option maxRecDepth 34000
set_option maxHeartbeats 5600000

def state (seed : Store CappedPrivateFirstBandCm.Port Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (j : Job) (js : List Job)
    (past front : List Public) (firstKeys laterKeys provenance : List Cell) (bad : Bool) : Store Live Cell :=
  let staged := CorrectedRuntimeBandQueueCm.bank
    (core c s is (stream front).reverse [] (tape j.context) (suffix j.band) [] [])
    (schedule js) [.mark] (stream past).reverse provenance
  PrivateSeededPairedBandsCm.bank (PrivateSeededRuntimeBandCm.bank seed staged)
    [] firstKeys laterKeys (latch bad)

def metadata {N : ℕ} (j : Job) (main : List (Record N)) (past front : List Public) :=
  HistoryDemandNumberedCm.info j.lower j.upper main (past++front)

def requests {N : ℕ} (j : Job) (main : List (Record N)) (past front : List Public) :=
  HistoryDemandNumberedCm.requests j.lower j.upper main (past++front)

def cascade {N : ℕ} (c : Store AnchorBandBody.Tape Cell) (j : Job)
    (main : List (Record N)) (past front : List Public) : Store BandDemandTargetMountCm.Cascade Cell :=
  let info := metadata j main past front
  BandLowerDependenciesCm.bank c (tape j.context) (tape (num info.u))
    (Emit.stream info.u (requests j main past front) 0)

def dispatchFee {N : ℕ} (j : Job) (firstLo firstHi M : ℕ)
    (main : List (Record N)) (past front : List Public) :=
  let info := metadata j main past front
  let req := requests j main past front
  (HistoryDemandLiveInputCm.setupFee (tape j.context) (batch (mainFrame firstLo firstHi) main)
    (stream past) (stream front) + 1 + HistoryDemandNumberedCm.fee j.lower j.upper M main (past++front)) +
      1 + HistoryDemandEmitCm.fee info req + 1 + BandDemandTargetMountCm.price j.band req

set_option linter.unusedSimpArgs false in
theorem get_queue {N : ℕ} (seed : Store CappedPrivateFirstBandCm.Port Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (j : Job) (js : List Job)
    (main : List (Record N)) (past front : List Public)
    (firstKeys laterKeys provenance : List Cell) (bad : Bool) :
    let raw := state seed c s is j js past front firstKeys laterKeys provenance bad
    let ctl := metadata j main past front
    let req := requests j main past front
    let latest := install raw (tape (num ctl.u)) (Emit.stream ctl.u req 0)
    ∀ p, HistoryBandTargetsCm.queueLink.get (surveyState latest [] []) p =
      BandDemandTargetMountCm.bank (cascade c j main past front)
        (CorrectedBandTargetQueueCm.input s is [] []) (suffix j.band) [] [] p := by
  intro raw ctl req latest p
  rcases p with (((a|u)|v)|(q|k))
  · cases a <;>
      simp [raw, latest, ctl, req, state, cascade, surveyState, HistoryDemandLiveInputCm.bank,
        HistoryDemandEmitCm.install, HistoryDemandEmitCm.widthWire, HistoryDemandEmitCm.demandWire,
        widthPort, demands, CascadeTerminalWireCm.resultWidth, CascadeTerminalWireCm.resultRequests,
        HistoryBandTargetsCm.queueLink, Link.get, BandDemandTargetMountCm.bank,
        PrivateSeededPairedBandsCm.bank, PrivateSeededRuntimeBandCm.bank, CorrectedRuntimeBandQueueCm.bank,
        core, CorrectedLedgerNextBandCm.bank, BandLowerDependenciesCm.bank, BandLowerDependenciesCm.update,
        BandRequestFeedCm.bank, Sum.elim]
  · cases u
    simp [latest, raw, ctl, req, state, cascade, surveyState, HistoryDemandLiveInputCm.bank,
      HistoryDemandEmitCm.install, HistoryDemandEmitCm.widthWire, HistoryDemandEmitCm.demandWire,
      widthPort, demands, CascadeTerminalWireCm.resultWidth, CascadeTerminalWireCm.resultRequests,
      HistoryBandTargetsCm.queueLink, Link.get, BandDemandTargetMountCm.bank, BandLowerDependenciesCm.bank,
      BandRequestFeedCm.bank, Sum.elim]
  · cases v
    simp [latest, raw, state, cascade, surveyState, HistoryDemandLiveInputCm.bank,
      HistoryDemandEmitCm.install, HistoryDemandEmitCm.widthWire, HistoryDemandEmitCm.demandWire, widthPort,
      demands, CascadeTerminalWireCm.resultWidth, CascadeTerminalWireCm.resultRequests,
      HistoryBandTargetsCm.queueLink, Link.get, BandDemandTargetMountCm.bank,
      PrivateSeededPairedBandsCm.bank, PrivateSeededRuntimeBandCm.bank, CorrectedRuntimeBandQueueCm.bank,
      core, CorrectedLedgerNextBandCm.bank, BandLowerDependenciesCm.bank, Sum.elim]
  · simp [latest, raw, state, surveyState, HistoryDemandLiveInputCm.bank,
      HistoryDemandEmitCm.install, HistoryDemandEmitCm.widthWire, HistoryDemandEmitCm.demandWire, widthPort,
      demands, CascadeTerminalWireCm.resultWidth, CascadeTerminalWireCm.resultRequests,
      HistoryBandTargetsCm.queueLink, Link.get, BandDemandTargetMountCm.bank,
      PrivateSeededPairedBandsCm.bank, PrivateSeededRuntimeBandCm.bank, CorrectedRuntimeBandQueueCm.bank,
      core, CorrectedLedgerNextBandCm.bank, Sum.elim]
  · cases k <;>
      simp [latest, raw, state, surveyState, HistoryDemandLiveInputCm.bank,
        HistoryDemandEmitCm.install, HistoryDemandEmitCm.widthWire, HistoryDemandEmitCm.demandWire, widthPort,
        demands, CascadeTerminalWireCm.resultWidth, CascadeTerminalWireCm.resultRequests,
        HistoryBandTargetsCm.queueLink, Link.get, BandDemandTargetMountCm.bank,
        PrivateSeededPairedBandsCm.bank, PrivateSeededRuntimeBandCm.bank, CorrectedRuntimeBandQueueCm.bank,
        core, CorrectedLedgerNextBandCm.bank, Sum.elim]

theorem run {N : ℕ} (seed : Store CappedPrivateFirstBandCm.Port Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (j : Job) (js : List Job)
    (main : List (Record N)) (past front : List Public)
    (firstKeys laterKeys provenance : List Cell) (bad : Bool) (firstLo firstHi M : ℕ)
    (mainRead : seed CappedPrivateFirstBandCm.ledger = (batch (mainFrame firstLo firstHi) main).reverse)
    (fitsCtx : width (BandLowerDependenciesCm.bounds j.lower j.upper) ≤ M)
    (fitsCount : (main.length+(past++front).length).size ≤ M)
    (fitsMain : ∀ r ∈ main, width (mainFrame firstLo firstHi r) ≤ M ∧
      Survey.wr (mainKeys j.lower j.upper r) ≤ M ∧ mainFee j.lower j.upper r ≤ M)
    (fitsPublic : ∀ r ∈ past++front, width (CorrectedPublicLowerDemandCm.frame r) ≤ M ∧
      Survey.wr (CorrectedPublicLowerDemandCm.labels j.lower j.upper r) ≤ M ∧
      CorrectedPublicLowerDemandCm.quote j.lower j.upper r ≤ M) :
    let input := state seed c s is j js past front firstKeys laterKeys provenance bad
    let info := metadata j main past front
    let req := requests j main past front
    let latest := install input (tape (num info.u)) (Emit.stream info.u req 0)
    let q := BandDemandTargetMountCm.bank (cascade c j main past front)
      (CorrectedBandTargetQueueCm.input s is (windows j.band (keys req)) []) (suffix j.band) [] []
    HistoryBandTargetsCm.block.Exec (surveyState input [] [])
      (HistoryBandTargetsCm.withQueue (surveyState latest [] []) q) (dispatchFee j firstLo firstHi M main past front) := by
  intro input info req latest q
  have align : info.u = AnchorBandBody.codeWidth req := by
    change Emit.space (main.length+(past++front).length) (Survey.largest req) =
      Emit.space req.length (Survey.largest req)
    simp [req, requests, HistoryDemandNumberedCm.requests, CorrectedPublicLowerDemandCm.requests]
  apply HistoryBandTargetsCm.mounted input (cascade c j main past front) s is j.band j.lower j.upper
    firstLo firstHi M main past front mainRead rfl rfl rfl rfl rfl fitsCtx fitsCount fitsMain fitsPublic
    (get_queue seed c s is j js main past front firstKeys laterKeys provenance bad)
  · change Emit.stream info.u req 0 = _
    rw [align]
    rfl
  · change tape (num info.u) = _
    rw [align]
    rfl

end HistoryOpenedBandCm

#print axioms HistoryOpenedBandCm.run
