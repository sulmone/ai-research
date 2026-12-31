/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedLedgerNextBandCm
public import BandProgressTapesCm
public import Batteries.Tactic.OpenPrivate
import all CorrectedLedgerNextBandCm
import all BandProgressTapesCm
import all CorrectedBandTargetQueueCm
import all AnchorBandBody

public section

/-! Run the completed-band handoff repeatedly on a runtime numerical
schedule, using the same resident field pool. Keep the active frontier
and the older archives on separate tapes. -/
noncomputable section
namespace CorrectedRuntimeBandQueueCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape width)
open CompactSourceTemplateCm (Window)
open CorrectedPrivateSurveyCm (Public)
open BandTargetWindowFramesCm (suffix windows)
open BandDemandTargetMountCm (keys)
open BandLowerDependenciesCm (bounds)

set_option maxHeartbeats 4500000
set_option maxRecDepth 34000

structure Job where
  lower : ℕ
  upper : ℕ
  band : Window

def Job.context (j : Job) : T := Survey.state (bounds j.lower j.upper) 0 0

def Job.frame (j : Job) : List Cell :=
  Packing.segment j.context ++ Packing.segment j.band.tree.right

def schedule (js : List Job) : List Cell := js.flatMap Job.frame

inductive Extra where
  | pending | live | history | provenance
  deriving DecidableEq

instance : Fintype Extra := ⟨{.pending, .live, .history, .provenance}, by
  intro i; cases i <;> simp⟩

abbrev Core := CorrectedLedgerNextBandCm.Port
abbrev Port := Core ⊕ Extra

def bank (core : Store Core Cell) (pending live history provenance : List Cell) : Store Port Cell
  | .inl i => core i
  | .inr .pending => pending
  | .inr .live => live
  | .inr .history => history
  | .inr .provenance => provenance

def core (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (prior current ctx window wd demand : List Cell) : Store Core Cell :=
  CorrectedLedgerNextBandCm.bank (CorrectedBandTargetQueueCm.input s is [] prior)
    (BandDemandTargetMountCm.bank (BandLowerDependenciesCm.bank c ctx wd demand)
      (CorrectedBandTargetQueueCm.input s is [] current) window [] []) []

def input (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (js : List Job) (prior history provenance : List Cell) : Store Port Cell :=
  bank (core c s is prior [] [] [] [] []) (schedule js)
    (if js.isEmpty then [] else [.mark]) history provenance

private def pending : Port := .inr .pending
private def live : Port := .inr .live
private def history : Port := .inr .history
private def provenance : Port := .inr .provenance
private def prior : Port := .inl (.inl CorrectedLedgerNextBandCm.previousLedger)
private def current : Port := .inl (.inr (.inl (.inr (.inl (.inl (.inr ()))))))
private def context : Port := .inl (.inr (.inl (.inl (.inr ()))))
private def window : Port := .inl (.inr (.inl (.inr (.inr .band))))
private def widthPort : Port := .inl (.inr (.inl (.inl CascadeTerminalWireCm.resultWidth)))
private def demands : Port := .inl (.inr (.inl (.inl CascadeTerminalWireCm.resultRequests)))

private def coreLink : Link Core Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def headerLink (win : Bool) : Link RelaxedTerminalQueueCm.Header.Tape Port where
  toSlot
    | .pending => some pending
    | .address => some (if win then window else context)
    | .reverse => none
  fromSlot
    | .inr .pending => some .pending
    | .inl (.inr (.inl (.inl (.inr ())))) => if win then none else some .address
    | .inl (.inr (.inl (.inr (.inr .band)))) => if win then some .address else none
    | _ => none
  forward := by intro i j h; cases win <;> cases i <;> cases h <;> rfl
  backward := by
    rintro ((a | (((b | u) | (q | p)) | v)) | e) j h
    · cases h
    · cases h
    · cases u; cases win <;> cases h; rfl
    · cases h
    · cases p <;> cases win <;> cases h; rfl
    · cases h
    · cases e <;> cases h; rfl

private def read (win : Bool) :=
  (headerLink win).call RelaxedTerminalQueueCm.Header.rule .take .done RelaxedTerminalQueueCm.Header.stopped

private theorem read_frame (win : Bool) (x : T) (rest : List Cell) {m out : Store Port Cell}
    (start : m pending = Packing.segment x ++ rest)
    (vacant : m (if win then window else context) = [])
    (tail : out pending = rest) (taken : out (if win then window else context) = tape x)
    (other : ∀ p, p ≠ pending → p ≠ (if win then window else context) → m p = out p) :
    (read win).Exec m out (2 * width x + 2) := by
  have clean : Cell.last ∉ tape x := by simp [tape, bits]
  have first := RelaxedTerminalQueueCm.Header.take (tape x) rest [] clean
  have second := RelaxedTerminalQueueCm.Header.back rest [] (tape x).reverse
  rw [List.append_nil, TreeIO.tape_len] at first
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, TreeIO.tape_len] at second
  apply (headerLink win).invoke RelaxedTerminalQueueCm.Header.stopped
    ((first.trans second).mono (show _ ≤ 2 * width x + 2 by omega))
  · intro i
    cases i with
    | pending =>
      change tape x ++ .last :: rest = m pending
      rw [start, Packing.segment, List.append_assoc, List.singleton_append]
    | address => exact vacant.symm
    | reverse => rfl
  · intro i
    cases i with
    | pending => exact tail.symm
    | address => exact taken.symm
    | reverse => rfl
  · intro p h
    apply other p
    · intro e
      rw [e] at h
      contradiction
    · intro e
      have mark := (headerLink win).forward .address p (congrArg some e.symm)
      rw [mark] at h
      contradiction

def readSchedule := (read false).seq (read true)

def readFee (j : Job) := (2 * width j.context + 2) + 1 + (2 * width j.band.tree.right + 2)

private theorem loaded (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (j : Job) (js : List Job) (rows history provenance : List Cell) :
    readSchedule.Exec (input c s is (j :: js) rows history provenance)
      (bank (core c s is rows [] (tape j.context) (suffix j.band) [] [])
        (schedule js) [.mark] history provenance) (readFee j) := by
  let before := input c s is (j :: js) rows history provenance
  let middle := bank (core c s is rows [] (tape j.context) [] [] [])
    (Packing.segment j.band.tree.right ++ schedule js) [.mark] history provenance
  let after := bank (core c s is rows [] (tape j.context) (suffix j.band) [] [])
    (schedule js) [.mark] history provenance
  have a : (read false).Exec before middle (2 * width j.context + 2) := by
    apply read_frame (rest := Packing.segment j.band.tree.right ++ schedule js)
    · change (j.frame ++ schedule js) = _
      simp [Job.frame, List.append_assoc]
    · rfl
    · rfl
    · rfl
    · rintro ((k | (((p | u) | maybe) | v)) | e) n m
      · rfl
      · rfl
      · cases u
        exact (m rfl).elim
      · rcases maybe with (_ | e)
        · rfl
        · cases e <;> rfl
      · rfl
      · cases e <;> first | rfl | exact (n rfl).elim
  have b : (read true).Exec middle after (2 * width j.band.tree.right + 2) := by
    apply read_frame (rest := schedule js)
    · rfl
    · rfl
    · rfl
    · rfl
    · rintro ((k | (((p | u) | (t | q)) | v)) | e) n m
      · rfl
      · rfl
      · cases u; rfl
      · rfl
      · cases q <;> first | rfl | exact (m rfl).elim
      · rfl
      · cases e <;> first | rfl | exact (n rfl).elim
  exact a.seq b

private def progressLink : Link BandProgressTapesCm.Port Port where
  toSlot
    | .prior => some prior
    | .current => some current
    | .history => some history
    | .context => some context
    | .window => some window
    | .width => some widthPort
    | .demands => some demands
    | .provenance => some provenance
  fromSlot
    | .inl (.inl (.inl (.inr ()))) => some .prior
    | .inl (.inr (.inl (.inr (.inl (.inl (.inr ())))))) => some .current
    | .inr .history => some .history
    | .inl (.inr (.inl (.inl (.inr ())))) => some .context
    | .inl (.inr (.inl (.inr (.inr .band)))) => some .window
    | .inl (.inr (.inl (.inl (.inl (.inr ()))))) => some .width
    | .inl (.inr (.inl (.inl (.inl (.inl .requests))))) => some .demands
    | .inr .provenance => some .provenance
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((((p | ledger) | e) | ((((a | w) | x) | (((q | currentLedger) | z) | v)) | u)) | r) j h
    · cases h
    · cases ledger; cases h; rfl
    · cases e <;> cases h
    · cases a <;> cases h; rfl
    · cases w; cases h; rfl
    · cases x; cases h; rfl
    · cases h
    · cases currentLedger; cases h; rfl
    · cases z <;> cases h
    · cases v <;> cases h; rfl
    · cases u; cases h
    · cases r <;> cases h <;> rfl

private def advanceStep (v : View Port Cell) : Port → Cmd Cell
  | .inr .live => if (v pending).isSome then .stay else .pop
  | _ => .stay

private def advance := Order.Control.one advanceStep

private def roll := (progressLink.subcall BandProgressTapesCm.block).seq advance

def rolledFee (prior current ctx band wd req : List Cell) :=
  BandProgressTapesCm.fee prior current ctx band wd req + 1 + 1

private theorem rolled (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (js : List Job) (old new ctx band wd req hist log : List Cell) :
    roll.Exec (bank (core c s is old new ctx band wd req) (schedule js) [.mark] hist log)
      (input c s is js new (old ++ hist) ((BandProgressTapesCm.tagged wd req).reverse ++ log))
      (rolledFee old new ctx band wd req) := by
  let before := bank (core c s is old new ctx band wd req) (schedule js) [.mark] hist log
  let logged := (BandProgressTapesCm.tagged wd req).reverse ++ log
  let after := bank (core c s is new [] [] [] [] []) (schedule js) [.mark] (old ++ hist) logged
  have commit := progressLink.subrun (BandProgressTapesCm.run old new hist ctx band wd req log)
    (m := before) (s := after) (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((((p | ledger) | e) | ((((a | w) | x) | (((q | currentLedger) | z) | v)) | u)) | r) j
      · rfl
      · cases ledger; cases j
      · cases e <;> rfl
      · cases a <;> first | rfl | cases j
      · cases w; cases j
      · cases x; cases j
      · rfl
      · cases currentLedger; cases j
      · cases z <;> rfl
      · cases v <;> first | rfl | cases j
      · cases u; rfl
      · cases r <;> first | rfl | cases j)
  have markedNext : advance.Exec after (input c s is js new (old ++ hist) logged) 1 := by
    apply Order.Control.exec
    rintro (_ | e)
    · rfl
    · cases e with
      | pending => rfl
      | history => rfl
      | provenance => rfl
      | live =>
        change (if (schedule js).head?.isSome then Cmd.stay else Cmd.pop).act [Cell.mark] =
          if js.isEmpty then [] else [Cell.mark]
        cases js <;> simp [schedule, Job.frame, Packing.segment, Cmd.act]
  exact commit.seq markedNext

def lap := (readSchedule.draw.seq (coreLink.drawSub CorrectedLedgerNextBandCm.block)).seq roll.draw

def block := lap.again live

@[expose] def Job.requests (j : Job) (rows : List Public) := CorrectedPublicLowerDemandCm.requests j.lower j.upper rows

@[expose] def Job.tagged (j : Job) (rows : List Public) : List Cell :=
  let next := j.requests rows
  let w := AnchorBandBody.codeWidth next
  BandProgressTapesCm.tagged (tape (num w)) (Emit.stream w next 0)

def lapFee (j : Job) (limit : ℕ) (old new : List Public) (work : ℕ) :=
  let next := j.requests old
  let w := AnchorBandBody.codeWidth next
  readFee j + 1 + CorrectedLedgerNextBandCm.fee j.band j.lower j.upper limit old work + 1 +
    rolledFee (CorrectedArchiveLedgerAppendCm.stream old).reverse (CorrectedArchiveLedgerAppendCm.stream new).reverse
      (tape (CorrectedPublicLowerDemandCm.info j.lower j.upper old).h) (suffix j.band)
      (tape (num w)) (Emit.stream w next 0)

structure ReachedBand (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (w : Stream)
    (j : Job) (old new : List Public) (coins : List Bool) (work limit : ℕ) : Prop where
  contextFits : width (bounds j.lower j.upper) ≤ limit
  countFits : old.length.size ≤ limit
  localFits : ∀ r ∈ old, width (CorrectedPublicLowerDemandCm.frame r) ≤ limit ∧
    Survey.wr (CorrectedPublicLowerDemandCm.labels j.lower j.upper r) ≤ limit ∧
    CorrectedPublicLowerDemandCm.quote j.lower j.upper r ≤ limit
  bandTrace : ∃ report, CorrectedBandAllLabelsCm.Trace s is w (windows j.band (keys (j.requests old)))
    [] new report coins work

private theorem lap_run (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (j : Job) (js : List Job) (old new : List Public) (hist log : List Cell)
    {w : Stream} {coins : List Bool} {work limit : ℕ}
    (ran : ReachedBand s is w j old new coins work limit) :
    Draw.Covers w 0 coins ∧ lap.Exec
      (input c s is (j :: js) (CorrectedArchiveLedgerAppendCm.stream old).reverse hist log)
      (input c s is js (CorrectedArchiveLedgerAppendCm.stream new).reverse
        ((CorrectedArchiveLedgerAppendCm.stream old).reverse ++ hist) ((j.tagged old).reverse ++ log))
      coins (lapFee j limit old new work) := by
  let prev := (CorrectedArchiveLedgerAppendCm.stream old).reverse
  let now := (CorrectedArchiveLedgerAppendCm.stream new).reverse
  let todo := j.requests old
  let reqWidth := AnchorBandBody.codeWidth todo
  let nextCtx := tape (CorrectedPublicLowerDemandCm.info j.lower j.upper old).h
  let nextWidth := tape (num reqWidth)
  let nextDemand := Emit.stream reqWidth todo 0
  let nextBand := suffix j.band
  let before := bank (core c s is prev [] (tape j.context) nextBand [] []) (schedule js) [.mark] hist log
  let after := bank (core c s is prev now nextCtx nextBand nextWidth nextDemand) (schedule js) [.mark] hist log
  obtain ⟨_, trace⟩ := ran.bandTrace
  obtain ⟨_, fair, reached⟩ := CorrectedLedgerNextBandCm.continued
    (CorrectedBandTargetQueueCm.input s is [] prev) c s is j.band j.lower j.upper limit old
    rfl ran.contextFits ran.countFits ran.localFits trace
  have done := coreLink.drawRun reached (m := before) (s := after) (fun _ => rfl) (fun _ => rfl)
    (by rintro (_ | e) h; cases h; cases e <;> rfl)
  have last := rolled c s is js prev now nextCtx nextBand nextWidth nextDemand hist log
  exact ⟨fair, by simpa only [lap, lapFee, Job.tagged, List.nil_append, List.append_nil] using
    (((loaded c s is j js prev hist log).draw.seq done).seq last.draw)⟩

/-- Each reached stage inherits the previous band's actual public
frontier and the fair suffix remaining after its draws. -/
inductive Trace (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) :
    Stream → List Job → List Public → List Public → List Public → List Cell → List Bool → ℕ → Prop
  | done (w : Stream) (rows : List Public) : Trace s is w [] rows rows [] [] [] 0
  | next {w j js first middle last older tags coins tail work later limit}
      (band : ReachedBand s is w j first middle coins work limit)
      (following : Trace s is (Fair.drop coins.length w) js middle last older tags tail later) :
      Trace s is w (j :: js) first last (first ++ older) (j.tagged first ++ tags)
        (coins ++ tail) (lapFee j limit first middle work + 2 + later)

private theorem archives_append (a b : List Public) :
    CorrectedArchiveLedgerAppendCm.stream (a ++ b) =
      CorrectedArchiveLedgerAppendCm.stream a ++ CorrectedArchiveLedgerAppendCm.stream b := by
  simp [CorrectedArchiveLedgerAppendCm.stream, batch, List.flatMap_append]

/-- Complete the actual finite schedule. The retained archives and
demand provenance are in reverse chronological order on their tapes,
and the sum of charged work includes every schedule-loop transition. -/
theorem reached (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) {w : Stream} {js : List Job} {old final earlier : List Public}
    {tags : List Cell} {coins : List Bool} {work : ℕ}
    (trace : Trace s is w js old final earlier tags coins work) (hist log : List Cell) :
    Draw.Covers w 0 coins ∧ block.Exec
      (input c s is js (CorrectedArchiveLedgerAppendCm.stream old).reverse hist log)
      (input c s is [] (CorrectedArchiveLedgerAppendCm.stream final).reverse
        ((CorrectedArchiveLedgerAppendCm.stream earlier).reverse ++ hist) (tags.reverse ++ log))
      coins (work + 1) := by
  suffices h : Draw.Covers w 0 coins ∧ lap.Travel live
      (input c s is js (CorrectedArchiveLedgerAppendCm.stream old).reverse hist log)
      (input c s is [] (CorrectedArchiveLedgerAppendCm.stream final).reverse
        ((CorrectedArchiveLedgerAppendCm.stream earlier).reverse ++ hist) (tags.reverse ++ log)) coins work by
    exact ⟨h.1, h.2.exit rfl⟩
  induction trace generalizing hist log with
  | done w rows =>
    exact ⟨trivial, Draw.Runs.refl _ _⟩
  | @next w j js first middle last older tags coins tail work later limit band following ih =>
    obtain ⟨fair, ran⟩ := lap_run c s is j js first middle hist log band
    have a := ran.travel (i := live) (show [Cell.mark] ≠ [] by simp)
    have b := ih ((CorrectedArchiveLedgerAppendCm.stream first).reverse ++ hist)
      ((j.tagged first).reverse ++ log)
    have chronological : Draw.Covers w 0 (coins ++ tail) := Draw.covers_append.mpr
      ⟨fair, by simpa only [Nat.zero_add, Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp b.1⟩
    refine ⟨chronological, ?_⟩
    simpa only [archives_append, List.reverse_append, List.append_assoc] using a.trans b.2

end CorrectedRuntimeBandQueueCm

#print axioms CorrectedRuntimeBandQueueCm.reached
