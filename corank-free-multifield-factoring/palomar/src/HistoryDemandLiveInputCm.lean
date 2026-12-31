/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryDemandNumberedCm
public import PrivateSeededPairedBandsCm
public import Batteries.Tactic.OpenPrivate
public import CorrectedRuntimeBandQueueCm
import all CorrectedRuntimeBandQueueCm

public section

/-! Mount the sealed Main descendant receipts and the whole reached
public history on copies. The numerical band state comes from the
actual schedule decoder's live context slot. -/
noncomputable section
namespace HistoryDemandLiveInputCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open CappedPrivateDescendantDemandCm (Record)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open BandLowerDependenciesCm (bounds)
open HistoryDemandSurveyCm (mainFrame mainKeys mainFee)
open private context history prior from CorrectedRuntimeBandQueueCm

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

abbrev Live := PrivateSeededPairedBandsCm.Port
abbrev Port := Live ⊕ (HistoryDemandNumberedCm.Port ⊕ Unit)

local instance : DecidableEq Port := Classical.decEq _

@[expose] def mainLedger : Live := .inl (.inl CappedPrivateFirstBandCm.ledger)
def oldLedger : Live := .inl (.inr history)
def liveLedger : Live := .inl (.inr prior)
def windowContext : Live := .inl (.inr context)

@[expose] def bank (band : Store Live Cell) (survey : Store HistoryDemandNumberedCm.Port Cell) (tmp : List Cell) : Store Port Cell
  | .inl p => band p
  | .inr (.inl p) => survey p
  | .inr (.inr ()) => tmp

private def scratch : Port := .inr (.inr ())
private def inputWire : Port := .inr (.inl (.inl .x))
private def mainWire : Port := .inr (.inl (.inl .out))
private def publicWire : Port := .inr (.inl (.inr .out))

private def surveyLink : Link HistoryDemandNumberedCm.Port Port where
  toSlot i := some (.inr (.inl i))
  fromSlot | .inr (.inl i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|(_|_)) i h <;> cases h; rfl

private def flushLink (isMain : Bool) : Link Bool Port where
  toSlot | false => some scratch | true => some (if isMain then mainWire else publicWire)
  fromSlot
    | .inr (.inr ()) => some false
    | .inr (.inl (.inl .out)) => if isMain then some true else none
    | .inr (.inl (.inr .out)) => if isMain then none else some true
    | _ => none
  forward := by intro i j h; cases isMain <;> cases i <;> cases h <;> rfl
  backward := by
    rintro (_|((p|p)|u)) i h
    · cases h
    · cases p <;> cases isMain <;> cases h; rfl
    · cases p <;> cases isMain <;> cases h; rfl
    · cases u
      cases h
      rfl

private def copy (p : Live) := Block.copy (.inl p : Port) scratch (by nofun)
private def flush (isMain : Bool) := (flushLink isMain).subcall PrivateRowChronologyCm.flush
private def orient (p : Live) (isMain : Bool) := (copy p).seq (flush isMain)
private def loadCtx := Block.copy (.inl windowContext : Port) inputWire (by nofun)

def mount := (((orient liveLedger false).seq (orient oldLedger false)).seq (orient mainLedger true)).seq loadCtx

def block := mount.seq (surveyLink.subcall HistoryDemandNumberedCm.block)

@[expose] def view (band : Store Live Cell) (ctx main archives spare : List Cell) :=
  bank band (HistoryDemandNumberedCm.bank (Once.bank ctx main) (Once.bank [] archives)) spare

private theorem copied (band : Store Live Cell) (p : Live) (ctx main archives data : List Cell)
    (stored : band p = data.reverse) :
    (copy p).Exec (view band ctx main archives []) (view band ctx main archives data.reverse)
      (3*data.length+4) := by
  have read := Block.copy_exec (.inl p : Port) scratch (by nofun)
    (m:=view band ctx main archives []) (s:=view band ctx main archives data.reverse)
    stored rfl rfl (by rintro (_|(_|u)) h; rfl; rfl; cases u; exact (h rfl).elim)
  simpa only [copy, List.length_reverse] using read

private theorem oriented (isMain : Bool) (band : Store Live Cell) (ctx main archives data : List Cell) :
    (flush isMain).Exec (view band ctx main archives data.reverse)
      (view band ctx (if isMain then data++main else main) (if isMain then archives else data++archives) [])
      (data.length+1) := by
  cases isMain
  · apply (flushLink false).subrun (PrivateRowChronologyCm.flush_exec data archives)
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (_|((p|p)|u)) h
      · rfl
      · cases p <;> rfl
      · cases p <;> first | rfl | cases h
      · cases u
        cases h
  · apply (flushLink true).subrun (PrivateRowChronologyCm.flush_exec data main)
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (_|((p|p)|u)) h
      · rfl
      · cases p <;> first | rfl | cases h
      · cases p <;> rfl
      · cases u
        cases h

@[expose] def setupFee (ctx main past front : List Cell) :=
  (((3*front.length+4 + 1 + (front.length+1)) + 1 +
     (3*past.length+4 + 1 + (past.length+1))) + 1 +
     (3*main.length+4 + 1 + (main.length+1))) + 1 + (3*ctx.length+4)

theorem prepared {N : ℕ} (band : Store Live Cell) (lo hi firstLo firstHi : ℕ)
    (main : List (Record N)) (past front : List Public)
    (storedMain : band mainLedger = (batch (mainFrame firstLo firstHi) main).reverse)
    (storedPast : band oldLedger = (stream past).reverse)
    (storedFront : band liveLedger = (stream front).reverse)
    (window : band windowContext = tape (Survey.state (bounds lo hi) 0 0)) :
    let ctx := tape (Survey.state (bounds lo hi) 0 0)
    let m := batch (mainFrame firstLo firstHi) main
    mount.Exec (view band [] [] [] []) (view band ctx m (stream (past++front)) [])
      (setupFee ctx m (stream past) (stream front)) := by
  intro ctx m
  let f := stream front
  let h := stream past
  have a := (copied band liveLedger [] [] [] f storedFront).seq (oriented false band [] [] [] f)
  have b := (copied band oldLedger [] [] (f++[]) h storedPast).seq
    (oriented false band [] [] (f++[]) h)
  have c := (copied band mainLedger [] [] (h++(f++[])) m storedMain).seq
    (oriented true band [] [] (h++(f++[])) m)
  have contextCopy := Block.copy_exec (.inl windowContext : Port) inputWire (by nofun)
    (m:=view band [] (m++[]) (h++(f++[])) []) (s:=view band ctx (m++[]) (h++(f++[])) [])
    window rfl rfl (by
      rintro (_|((p|p)|u)) changed
      · rfl
      · cases p <;> first | rfl | exact (changed rfl).elim
      · rfl
      · cases u
        rfl)
  have raw := ((a.seq b).seq c).seq contextCopy
  simpa only [mount, orient, loadCtx, setupFee, Bool.false_eq_true, ite_false, ite_true,
    List.append_nil, f, h, stream, batch, List.map_append, List.flatMap_append] using raw

theorem surveyed {N : ℕ} (band : Store Live Cell) (lo hi firstLo firstHi M : ℕ)
    (main : List (Record N)) (past front : List Public)
    (storedMain : band mainLedger = (batch (mainFrame firstLo firstHi) main).reverse)
    (storedPast : band oldLedger = (stream past).reverse)
    (storedFront : band liveLedger = (stream front).reverse)
    (window : band windowContext = tape (Survey.state (bounds lo hi) 0 0))
    (fitsCtx : TreeIO.width (bounds lo hi) ≤ M)
    (fitsCount : (main.length+(past++front).length).size ≤ M)
    (fitsMain : ∀ r ∈ main, TreeIO.width (mainFrame firstLo firstHi r) ≤ M ∧
      Survey.wr (mainKeys lo hi r) ≤ M ∧ mainFee lo hi r ≤ M)
    (fitsPublic : ∀ r ∈ past++front, TreeIO.width (CorrectedPublicLowerDemandCm.frame r) ≤ M ∧
      Survey.wr (CorrectedPublicLowerDemandCm.labels lo hi r) ≤ M ∧ CorrectedPublicLowerDemandCm.quote lo hi r ≤ M) :
    let hdr := HistoryDemandNumberedCm.info lo hi main (past++front)
    let req := HistoryDemandNumberedCm.requests lo hi main (past++front)
    block.Exec (view band [] [] [] [])
      (bank band (HistoryDemandNumberedCm.bank (Once.bank [] [])
        (Once.bank (tape hdr.h) (Survey.records req 0))) [])
      (setupFee (tape (Survey.state (bounds lo hi) 0 0)) (batch (mainFrame firstLo firstHi) main)
        (stream past) (stream front) + 1 + HistoryDemandNumberedCm.fee lo hi M main (past++front)) := by
  intro hdr req
  have initial := prepared band lo hi firstLo firstHi main past front storedMain storedPast storedFront window
  have run := surveyLink.subrun
    (HistoryDemandNumberedCm.run lo hi firstLo firstHi M main (past++front) fitsCtx fitsCount fitsMain fitsPublic)
    (m:=view band (tape (Survey.state (bounds lo hi) 0 0)) (batch (mainFrame firstLo firstHi) main)
      (stream (past++front)) [])
    (s:=bank band (HistoryDemandNumberedCm.bank (Once.bank [] [])
      (Once.bank (tape hdr.h) (Survey.records req 0))) [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|(_|u)) h; rfl; cases h; cases u; rfl)
  exact initial.seq run

end HistoryDemandLiveInputCm

#print axioms HistoryDemandLiveInputCm.surveyed
