/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryDemandEmitCm
import all HistoryDemandEmitCm

@[expose] public section

/-! Consume the emitted history demands through the ordinary
deterministic target-window materializer. -/
noncomputable section
namespace HistoryBandTargetsCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape width)
open HistoryDemandLiveInputCm (Port Live)
open HistoryDemandEmitCm (surveyState widthWire demandWire install)
open CappedPrivateDescendantDemandCm (Record)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open BandLowerDependenciesCm (bounds)
open BandTargetWindowFramesCm (suffix windows)
open BandDemandTargetMountCm (keys)

set_option maxRecDepth 32000
set_option maxHeartbeats 4600000

abbrev Queue := BandDemandTargetMountCm.Port

def queueLink : Link Queue Port where
  toSlot p := some (.inl (.inl (.inr (.inl (.inr (.inl p))))))
  fromSlot | .inl (.inl (.inr (.inl (.inr (.inl p))))) => some p | _ => none
  forward := by intro p q e; cases e; rfl
  backward := by rintro ((((a|((_ | (q|_)) | _)))|_)|_) p h <;> cases h ; rfl

def withQueue (old : Store Port Cell) (q : Store Queue Cell) : Store Port Cell :=
  fun p => (queueLink.fromSlot p).elim (old p) q

theorem same_queue (m : Store Port Cell) (q : Store Queue Cell) (p : Queue) :
    queueLink.get (withQueue m q) p = q p := by rfl

def block := (HistoryDemandLiveInputCm.block.seq HistoryDemandEmitCm.block).seq
  (queueLink.subcall BandDemandTargetMountCm.prepare)

theorem mounted {N : ℕ} (band : Store Live Cell)
    (c : Store BandDemandTargetMountCm.Cascade Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (w : CompactSourceTemplateCm.Window) (lo hi firstLo firstHi M : ℕ)
    (main : List (Record N)) (past front : List Public)
    (storedMain : band HistoryDemandLiveInputCm.mainLedger =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main).reverse)
    (storedPast : band HistoryDemandLiveInputCm.oldLedger = (stream past).reverse)
    (storedFront : band HistoryDemandLiveInputCm.liveLedger = (stream front).reverse)
    (window : band HistoryDemandLiveInputCm.windowContext = tape (Survey.state (bounds lo hi) 0 0))
    (emptyWidth : band widthWire = []) (emptyDemand : band demandWire = [])
    (fitsCtx : width (bounds lo hi) ≤ M)
    (fitsCount : (main.length+(past++front).length).size ≤ M)
    (fitsMain : ∀ r ∈ main, width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r) ≤ M ∧
      Survey.wr (HistoryDemandSurveyCm.mainKeys lo hi r) ≤ M ∧ HistoryDemandSurveyCm.mainFee lo hi r ≤ M)
    (fitsPublic : ∀ r ∈ past++front, width (CorrectedPublicLowerDemandCm.frame r) ≤ M ∧
      Survey.wr (CorrectedPublicLowerDemandCm.labels lo hi r) ≤ M ∧ CorrectedPublicLowerDemandCm.quote lo hi r ≤ M) :
    let info := HistoryDemandNumberedCm.info lo hi main (past++front)
    let req := HistoryDemandNumberedCm.requests lo hi main (past++front)
    let latest := install band (tape (num info.u)) (Emit.stream info.u req 0)
    let startQ := BandDemandTargetMountCm.bank c (CorrectedBandTargetQueueCm.input s is [] [])
      (suffix w) [] []
    let nextQ := BandDemandTargetMountCm.bank c (CorrectedBandTargetQueueCm.input s is (windows w (keys req)) [])
      (suffix w) [] []
    (∀ p, queueLink.get (surveyState latest [] []) p = startQ p) →
    c CascadeTerminalWireCm.resultRequests = Emit.stream (AnchorBandBody.codeWidth req) req 0 →
    c CascadeTerminalWireCm.resultWidth = tape (num (AnchorBandBody.codeWidth req)) →
    block.Exec (surveyState band [] []) (withQueue (surveyState latest [] []) nextQ)
      ((HistoryDemandLiveInputCm.setupFee (tape (Survey.state (bounds lo hi) 0 0))
        (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main) (stream past) (stream front) + 1 +
        HistoryDemandNumberedCm.fee lo hi M main (past++front)) + 1 +
        HistoryDemandEmitCm.fee info req + 1 + BandDemandTargetMountCm.price w req) := by
  intro info req latest startQ nextQ physical read sized
  have survey := HistoryDemandLiveInputCm.surveyed band lo hi firstLo firstHi M main past front
    storedMain storedPast storedFront window fitsCtx fitsCount fitsMain fitsPublic
  have count : info.i = req.length := by simp [info, req, HistoryDemandNumberedCm.info,
    HistoryDemandNumberedCm.requests, CorrectedPublicLowerDemandCm.requests]
  have emitted := HistoryDemandEmitCm.emit_to_live band info req count rfl emptyWidth emptyDemand
  have ready := BandDemandTargetMountCm.prepare_run c s is w req [] read sized
  have queue := queueLink.subrun ready (m:=surveyState latest [] []) (s:=withQueue (surveyState latest [] []) nextQ)
    (fun p => (physical p).symm) (fun p => (same_queue _ _ p).symm)
    (by intro p h; simp [withQueue, h])
  exact (survey.seq emitted).seq queue

end HistoryBandTargetsCm

#print axioms HistoryBandTargetsCm.mounted
