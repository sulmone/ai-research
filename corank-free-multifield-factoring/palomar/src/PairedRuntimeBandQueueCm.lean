/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedBandTargetQueueCm
public import CorrectedRuntimeBandQueueCm
public import CorrectedBandHandoffCm
import all CorrectedRuntimeBandQueueCm

public section

/-! Build each later band's requests from its predecessor's actual
paired public frontier. Accumulate the paired certificates and the
same physical exhaustion mark across the numerical schedule. -/
noncomputable section
namespace PairedRuntimeBandQueueCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape width)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open CorrectedRuntimeBandQueueCm (Job core input schedule readFee rolledFee)
open BandTargetWindowFramesCm (suffix windows)
open BandDemandTargetMountCm (keys)
open BandLowerDependenciesCm (bounds)
open LaterBandTargetLatchCm (latch missed missed_append)
open PairedBandTargetQueueCm (Tag frames frames_append)
open private coreLink loaded roll rolled live archives_append from CorrectedRuntimeBandQueueCm

set_option maxHeartbeats 4200000
set_option maxRecDepth 35000

abbrev Local := CorrectedRuntimeBandQueueCm.Port
abbrev Port := Local ⊕ (Unit ⊕ (Unit ⊕ Unit))

@[expose] def bank (m : Store Local Cell) (spare certs failed : List Cell) : Store Port Cell
  | .inl i => m i
  | .inr (.inl ()) => spare
  | .inr (.inr (.inl ())) => certs
  | .inr (.inr (.inr ())) => failed

@[expose] def failure : Port := .inr (.inr (.inr ()))

private def localLink : Link Local Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def targetLink : Link PairedBandTargetQueueCm.Port Port where
  toSlot
    | .inl i => some (.inl (.inl (.inr (.inl (.inr (.inl i))))))
    | .inr e => some (.inr e)
  fromSlot
    | .inl (.inl (.inr (.inl (.inr (.inl i))))) => some (.inl i)
    | .inr e => some (.inr e)
    | _ => none
  forward := by rintro (_ | _) j h <;> cases h <;> rfl
  backward := by rintro (((_ | ((_ | (_ | _)) | _)) | _) | _) j h <;> cases h <;> rfl

private def opening := (localLink.subcall CorrectedRuntimeBandQueueCm.readSchedule).draw
private def handoff := (localLink.subcall (coreLink.subcall CorrectedBandHandoffCm.block)).draw
private def accept := targetLink.drawSub (PairedBandTargetQueueCm.block true)
private def advance := (localLink.subcall roll).draw

def lap := ((opening.seq handoff).seq accept).seq advance

def block := lap.again (.inl live)

private def queued (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (j : Job) (js : List Job) (old : List Public) (hist log : List Cell) : Store Local Cell :=
  let req := j.requests old
  let dst := CorrectedBandTargetQueueCm.input s is (windows j.band (keys req)) []
  let next := BandDemandTargetMountCm.bank (CorrectedLedgerNextBandCm.generated c j.lower j.upper old)
    dst (suffix j.band) [] []
  CorrectedRuntimeBandQueueCm.bank
    (CorrectedLedgerNextBandCm.bank (CorrectedBandTargetQueueCm.input s is [] (stream old).reverse) next [])
    (schedule js) [.mark] hist log

structure ReachedBand (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (w : Stream)
    (j : Job) (old new : List Public) (report : List Bool) (certified : List Tag)
    (coins : List Bool) (work limit : ℕ) : Prop where
  contextFits : width (bounds j.lower j.upper) ≤ limit
  countFits : old.length.size ≤ limit
  localFits : ∀ r ∈ old, width (CorrectedPublicLowerDemandCm.frame r) ≤ limit ∧
    Survey.wr (CorrectedPublicLowerDemandCm.labels j.lower j.upper r) ≤ limit ∧
    CorrectedPublicLowerDemandCm.quote j.lower j.upper r ≤ limit
  bandTrace : PairedBandTargetQueueCm.Trace s is w (windows j.band (keys (j.requests old))) [] new report certified coins work

@[expose] def fee (j : Job) (limit : ℕ) (old new : List Public) (work : ℕ) (report : List Bool) :=
  let req := j.requests old
  let w := AnchorBandBody.codeWidth req
  readFee j + 1 + CorrectedBandHandoffCm.fee j.band j.lower j.upper limit old + 1 +
    (work + 2 * report.length + 1) + 1 +
    rolledFee (stream old).reverse (stream new).reverse
      (tape (CorrectedPublicLowerDemandCm.info j.lower j.upper old).h) (suffix j.band)
      (tape (num w)) (Emit.stream w req 0)

private theorem lap_run (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (j : Job) (js : List Job) (old new : List Public) (hist log certs : List Cell)
    (bad : Bool) {w : Stream} {report coins : List Bool} {certified : List Tag} {work limit : ℕ}
    (ready : ReachedBand s is w j old new report certified coins work limit) :
    Draw.Covers w 0 coins ∧
      lap.Exec (bank (input c s is (j :: js) (stream old).reverse hist log) [] certs (latch bad))
        (bank (input c s is js (stream new).reverse ((stream old).reverse ++ hist)
          ((j.tagged old).reverse ++ log)) [] ((frames certified).reverse ++ certs) (latch (bad || missed report)))
        coins (fee j limit old new work report) := by
  let previous := (stream old).reverse
  let current := (stream new).reverse
  let rs := j.requests old
  let wcode := AnchorBandBody.codeWidth rs
  let geometry := suffix j.band
  let measured := tape (CorrectedPublicLowerDemandCm.info j.lower j.upper old).h
  let markedWidth := tape (num wcode)
  let demands := Emit.stream wcode rs 0
  let raw := CorrectedRuntimeBandQueueCm.bank (core c s is previous [] (tape j.context) geometry [] [])
    (schedule js) [.mark] hist log
  let readyQueue := queued c s is j js old hist log
  let finished := CorrectedRuntimeBandQueueCm.bank (core c s is previous current measured geometry markedWidth demands)
    (schedule js) [.mark] hist log
  let logged := (frames certified).reverse ++ certs
  let failed := latch (bad || missed report)
  have openRaw := localLink.subrun (loaded c s is j js previous hist log)
    (m := bank (input c s is (j :: js) previous hist log) [] certs (latch bad))
    (s := bank raw [] certs (latch bad))
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | (u | (v | k))) h; cases h; cases u; rfl; cases v; rfl; cases k; rfl)
  have built := CorrectedBandHandoffCm.ready (CorrectedBandTargetQueueCm.input s is [] previous) c s is
    j.band j.lower j.upper limit old [] rfl ready.contextFits ready.countFits ready.localFits
  have mount := coreLink.subrun built (m := raw) (s := readyQueue) (fun _ => rfl) (fun _ => rfl) (by
    rintro (_ | e) h
    · cases h
    · cases e <;> rfl)
  have staged := localLink.subrun mount (m := bank raw [] certs (latch bad)) (s := bank readyQueue [] certs (latch bad))
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | (u | (v | k))) h; cases h; cases u; rfl; cases v; rfl; cases k; rfl)
  obtain ⟨count, fair, scanned⟩ := PairedBandTargetQueueCm.reached s is true bad ready.bandTrace certs
  simp only [Bool.true_and] at scanned
  have ran := targetLink.drawRun scanned (m := bank readyQueue [] certs (latch bad))
    (s := bank finished [] logged failed)
    (by rintro (_ | (u | (v | k))); rfl; cases u; rfl; cases v; rfl; cases k; rfl)
    (by rintro (_ | (u | (v | k))); rfl; cases u; rfl; cases v; rfl; cases k; rfl) (by
      rintro (((_ | ((p | (q | e)) | u)) | f) | _) h
      · rfl
      · rfl
      · cases h
      · cases e <;> rfl
      · cases u; rfl
      · cases f <;> rfl
      · cases h)
  have promoted := rolled c s is js previous current measured geometry markedWidth demands hist log
  have moved := localLink.subrun promoted (m := bank finished [] logged failed)
    (s := bank (input c s is js current (previous ++ hist) ((j.tagged old).reverse ++ log)) [] logged failed)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | (u | (v | k))) h; cases h; cases u; rfl; cases v; rfl; cases k; rfl)
  have all := ((openRaw.draw.seq staged.draw).seq ran).seq moved.draw
  rw [← count] at all
  exact ⟨fair, by simpa only [lap, opening, handoff, accept, advance, fee, List.nil_append, List.append_nil,
    previous, current, measured, geometry, markedWidth, demands, rs, wcode, logged, failed] using all⟩

inductive Trace (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) :
    Stream → List Job → List Public → List Public → List Public → List Cell → List Bool →
      List Tag → List Bool → ℕ → Prop
  | done (w : Stream) (rows : List Public) : Trace s is w [] rows rows [] [] [] [] [] 0
  | next {w j js first middle last older tags report rest certs laterCerts coins tail work later limit}
      (band : ReachedBand s is w j first middle report certs coins work limit)
      (following : Trace s is (Fair.drop coins.length w) js middle last older tags rest laterCerts tail later) :
      Trace s is w (j :: js) first last (first ++ older) (j.tagged first ++ tags)
        (report ++ rest) (certs ++ laterCerts) (coins ++ tail) (fee j limit first middle work report + 2 + later)

theorem reached (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) {w : Stream} {js : List Job} {old final earlier : List Public}
    {tags : List Cell} {report : List Bool} {certified : List Tag} {coins : List Bool} {work : ℕ}
    (trace : Trace s is w js old final earlier tags report certified coins work)
    (hist log certs : List Cell) (bad : Bool) :
    Draw.Covers w 0 coins ∧ block.Exec
      (bank (input c s is js (stream old).reverse hist log) [] certs (latch bad))
      (bank (input c s is [] (stream final).reverse ((stream earlier).reverse ++ hist)
        (tags.reverse ++ log)) [] ((frames certified).reverse ++ certs) (latch (bad || missed report)))
      coins (work + 1) := by
  suffices h : Draw.Covers w 0 coins ∧ lap.Travel (.inl live)
      (bank (input c s is js (stream old).reverse hist log) [] certs (latch bad))
      (bank (input c s is [] (stream final).reverse ((stream earlier).reverse ++ hist)
        (tags.reverse ++ log)) [] ((frames certified).reverse ++ certs) (latch (bad || missed report)))
      coins work by
    exact ⟨h.1, h.2.exit rfl⟩
  induction trace generalizing hist log certs bad with
  | done w old =>
    cases bad <;> exact ⟨trivial, Draw.Runs.refl _ _⟩
  | @next w j js first middle last older tags report rest paired laterPairs coins tail work later limit band following ih =>
    obtain ⟨fair, ran⟩ := lap_run c s is j js first middle hist log certs bad band
    have active : bank (input c s is (j :: js) (stream first).reverse hist log) [] certs (latch bad) (.inl live) ≠ [] := by
      change [Cell.mark] ≠ []
      simp
    have a := ran.travel active
    have b := ih ((stream first).reverse ++ hist) ((j.tagged first).reverse ++ log)
      ((frames paired).reverse ++ certs) (bad || missed report)
    have covered := (Fair.covers_drop _ _ _ _).mp b.1
    refine ⟨Draw.covers_append.mpr ⟨fair, by simpa only [Nat.zero_add, Nat.add_zero] using covered⟩, ?_⟩
    simpa only [archives_append, frames_append, missed_append, Bool.or_assoc, List.reverse_append,
      List.append_assoc] using a.trans b.2

end PairedRuntimeBandQueueCm

#print axioms PairedRuntimeBandQueueCm.reached
