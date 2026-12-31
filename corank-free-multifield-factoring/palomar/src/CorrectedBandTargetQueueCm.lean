/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedIndexedPublicScanCm
public import RelaxedTerminalQueueCm
import all CompactIndexedSourceScanCm
import all RelaxedTerminalQueueCm

public section

/-! Read the numerical targets in their supplied order. At each target,
run the completed occurrence scan with the same field pool. Keep the
corrected public ledger, and skip exhausted targets. -/
noncomputable section
namespace CorrectedBandTargetQueueCm

open BitTape BitXCode
open TreeIO (tape width)
open CompactSourceTemplateCm (Window)
open CorrectedPrivateSurveyCm (Public)
open CompactIndexedSourceScanCm (records)
open CorrectedArchiveFrameCm (Request request)


set_option maxHeartbeats 2900000
set_option maxRecDepth 29000

inductive Extra where
  | targets | fields | live
  deriving DecidableEq

instance : Fintype Extra := ⟨{.targets, .fields, .live}, by intro i; cases i <;> simp⟩

abbrev Port := CorrectedIndexedPublicScanCm.Port ⊕ Extra

local instance : DecidableEq Port := Classical.decEq _

def queue (targets : List Window) : List Cell := Packing.batch Window.tree targets

private def mark {α : Type} (xs : List α) : List Cell := if xs.isEmpty then [] else [.mark]

private def targets : Port := .inr .targets
private def fields : Port := .inr .fields
private def live : Port := .inr .live
private def window : Port := .inl (.inl (.inr .resident))
private def indexQueue : Port := .inl (.inl (.inr .pending))
private def indexLatch : Port := .inl (.inl (.inr .more))
private def status : Port := .inl (.inl (.inl (.inr .second)))

def store (localState : Store CorrectedIndexedPublicScanCm.Port Cell) (pending pool active : List Cell) : Store Port Cell
  | .inl i => localState i
  | .inr .targets => pending
  | .inr .fields => pool
  | .inr .live => active

def scratch (s : Store FreshSetupEntryCm.Tape Cell) (ledger pending win latch flag : List Cell) :
    Store CorrectedIndexedPublicScanCm.Port Cell :=
  CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.store (CompactSourcePlanCm.bank s [] [] [] flag) pending win latch) ledger

def input (s : Store FreshSetupEntryCm.Tape Cell) (indices : List ℕ) (ts : List Window)
    (ledger : List Cell) : Store Port Cell :=
  store (scratch s ledger [] [] [] []) (queue ts) (records indices) (mark ts)

private def headerLink : Link RelaxedTerminalQueueCm.Header.Tape Port where
  toSlot | .pending => some targets | .address => some window | .reverse => none
  fromSlot | .inr .targets => some .pending | .inl (.inl (.inr .resident)) => some .address | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (((a | e) | u) | p) j h
    · cases h
    · cases e <;> cases h; rfl
    · cases h
    · cases p <;> cases h; rfl

private def scanLink : Link CorrectedIndexedPublicScanCm.Port Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def read := headerLink.call RelaxedTerminalQueueCm.Header.rule .take .done RelaxedTerminalQueueCm.Header.stopped
private def copy := Block.copy fields indexQueue (by nofun)

private def armStep (v : View Port Cell) : Port → Cmd Cell
  | .inl (.inl (.inr .more)) => if (v indexQueue).isSome then .push .mark else .stay
  | _ => .stay

private def arm := Order.Control.one armStep

def load := (read.seq copy).seq arm

@[expose] def loadFee (w : Window) (is : List ℕ) := 2 * width w.tree + 2 + 1 + (3 * (records is).length + 4) + 1 + 1

private theorem read_window (s : Store FreshSetupEntryCm.Tape Cell) (ledger : List Cell)
    (w : Window) (ws : List Window) (is : List ℕ) :
    read.Exec (input s is (w :: ws) ledger)
      (store (scratch s ledger [] (tape w.tree) [] []) (queue ws) (records is) [.mark])
      (2 * width w.tree + 2) := by
  have clean : Cell.last ∉ tape w.tree := by simp [tape, bits]
  have a := RelaxedTerminalQueueCm.Header.take (tape w.tree) (queue ws) [] clean
  have b := RelaxedTerminalQueueCm.Header.back (queue ws) [] (tape w.tree).reverse
  rw [List.append_nil] at a b
  rw [List.reverse_reverse, List.length_reverse, TreeIO.tape_len] at b
  rw [TreeIO.tape_len] at a
  apply headerLink.invoke RelaxedTerminalQueueCm.Header.stopped ((a.trans b).mono (show _ ≤ 2 * width w.tree + 2 by omega))
  · intro i
    cases i with
    | pending =>
      change tape w.tree ++ .last :: queue ws = queue (w :: ws)
      simp [queue, Packing.batch, Packing.segment, List.append_assoc]
    | address => rfl
    | reverse => rfl
  · intro i; cases i <;> rfl
  · rintro (((base | e) | u) | p) h
    · rfl
    · cases e <;> first | rfl | cases h
    · cases u; rfl
    · cases p <;> first | rfl | cases h

theorem load_run (s : Store FreshSetupEntryCm.Tape Cell) (ledger : List Cell)
    (w : Window) (ws : List Window) (is : List ℕ) :
    load.Exec (input s is (w :: ws) ledger)
      (store (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.input s w is) ledger) (queue ws) (records is) [.mark])
      (loadFee w is) := by
  let copyIn := store (scratch s ledger [] (tape w.tree) [] []) (queue ws) (records is) [.mark]
  let copied := store (scratch s ledger (records is) (tape w.tree) [] []) (queue ws) (records is) [.mark]
  have duplicate : copy.Exec copyIn copied (3 * (records is).length + 4) :=
    Block.copy_exec fields indexQueue (by nofun) rfl rfl rfl (by
      rintro (((base | e) | u) | p) h
      · rfl
      · cases e <;> first | rfl | exact (h rfl).elim
      · cases u; rfl
      · cases p <;> rfl)
  have armed : arm.Exec copied
      (store (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.input s w is) ledger) (queue ws) (records is) [.mark]) 1 := by
    apply Order.Control.exec
    rintro (((base | e) | u) | p)
    · rfl
    · cases e with
      | pending => rfl
      | resident => rfl
      | more =>
        change (if (records is).head?.isSome then Cmd.push Cell.mark else Cmd.stay).act [] = mark is
        cases is <;> simp [records, Packing.segment, mark, Cmd.act]
    · cases u; rfl
    · cases p <;> rfl
  exact ((read_window s ledger w ws is).seq duplicate).seq armed

def returned (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (rest : List ℕ)
    (ledger : List Cell) (retained : Bool) : Store CorrectedIndexedPublicScanCm.Port Cell :=
  scratch s ledger (records rest) (tape w.tree) [] (Compact.bin retained.toNat)

private def nextStep (v : View Port Cell) : Port → Cmd Cell
  | .inr .live => if (v targets).isSome then .stay else .pop
  | _ => .stay

private def next := Order.Control.one nextStep
private def eraseIndex := Block.clear indexQueue
private def eraseWindow := Block.clear window
private def eraseStatus := Block.clear status
private def reset := ((eraseIndex.seq eraseWindow).seq eraseStatus).seq next

@[expose] def resetFee (w : Window) (rest : List ℕ) (retained : Bool) :=
  ((records rest).length + 2) + 1 + (width w.tree + 2) + 1 +
    ((Compact.bin retained.toNat).length + 2) + 1 + 1

private theorem reset_run (s : Store FreshSetupEntryCm.Tape Cell) (w : Window)
    (ws : List Window) (is rest : List ℕ) (ledger : List Cell) (retained : Bool) :
    reset.Exec (store (returned s w rest ledger retained) (queue ws) (records is) [.mark])
      (input s is ws ledger) (resetFee w rest retained) := by
  let flag := Compact.bin retained.toNat
  let middle (ip win f : List Cell) :=
    store (scratch s ledger ip win [] f) (queue ws) (records is) [.mark]
  have a : eraseIndex.Exec (middle (records rest) (tape w.tree) flag)
      (middle [] (tape w.tree) flag) ((records rest).length + 2) :=
    Block.clear_exec indexQueue rfl rfl (by
      rintro (((base | e) | u) | p) h
      · rfl
      · cases e <;> first | rfl | exact (h rfl).elim
      · cases u; rfl
      · cases p <;> rfl)
  have b : eraseWindow.Exec (middle [] (tape w.tree) flag)
      (middle [] [] flag) ((tape w.tree).length + 2) :=
    Block.clear_exec window rfl rfl (by
      rintro (((base | e) | u) | p) h
      · rfl
      · cases e <;> first | rfl | exact (h rfl).elim
      · cases u; rfl
      · cases p <;> rfl)
  have c : eraseStatus.Exec (middle [] [] flag) (middle [] [] []) (flag.length + 2) :=
    Block.clear_exec status rfl rfl (by
      rintro ((((base | q) | e) | u) | p) h
      · rfl
      · cases q <;> first | rfl | exact (h rfl).elim
      · cases e <;> rfl
      · cases u; rfl
      · cases p <;> rfl)
  have d : next.Exec (middle [] [] []) (input s is ws ledger) 1 := by
    apply Order.Control.exec
    rintro (p | e)
    · rfl
    · cases e with
      | targets => rfl
      | fields => rfl
      | live =>
        change (if (queue ws).head?.isSome then Cmd.stay else Cmd.pop).act [.mark] = mark ws
        cases ws <;> simp [queue, Packing.batch, Packing.segment, mark, Cmd.act]
  rw [TreeIO.tape_len] at b
  exact ((a.seq b).seq c).seq d

def lap := (load.draw.seq (scanLink.drawSub CorrectedIndexedPublicScanCm.block)).seq reset.draw

def block := lap.again live

@[expose] def lapFee (w : Window) (is rest : List ℕ) (retained : Bool) (work : ℕ) :=
  loadFee w is + 1 + work + 1 + resetFee w rest retained

theorem lap_run (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (ws : List Window)
    (is rest : List ℕ) (old new : List Cell) (retained : Bool)
    {coins : List Bool} {work : ℕ}
    (reached : CorrectedIndexedPublicScanCm.block.Exec (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.input s w is) old)
      (returned s w rest new retained) coins work) :
    lap.Exec (input s is (w :: ws) old) (input s is ws new) coins (lapFee w is rest retained work) := by
  have ran := scanLink.drawRun reached
    (m := store (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.input s w is) old) (queue ws) (records is) [.mark])
    (s := store (returned s w rest new retained) (queue ws) (records is) [.mark])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | e) h
      · cases h
      · cases e <;> rfl)
  simpa only [lap, lapFee, List.nil_append, List.append_nil] using
    ((load_run s old w ws is).draw.seq ran).seq (reset_run s w ws is rest new retained).draw

/-- A target either contributes the precise reached public row or is
explicitly skipped after the field scan reports no surviving archive. -/
inductive Completed (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (is : List ℕ)
    (old : List Public) : List Public → List ℕ → Bool → List Bool → ℕ → Prop
  | hit (r : Request) (unread : T) (bound : ℕ)
      (fit : ∀ pe ∈ Wave3GCRTParityRow.entries (request r),
        (Wave3GCRTParityLabels.code pe.1).size ≤ bound)
      (resident : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook r))
      {scanned rest : List ℕ} {coins : List Bool} {work : ℕ}
      (ran : CompactIndexedSourceScanCm.Reached CompactIndexedShellScanCm.attempt s w is scanned rest
        (tape (.pair r.archive.tree unread)) coins work) :
      Completed s w is old (old ++ [.archive (request r) bound fit]) rest true coins
        (work + 1 + 1 + (CorrectedShellLedgerCm.fee s r unread + 2))
  | exhausted {scanned rest : List ℕ} {coins : List Bool} {work : ℕ}
      (ran : CompactIndexedSourceScanCm.Reached CompactIndexedShellScanCm.attempt s w is scanned rest [] coins work) :
      Completed s w is old old rest false coins (work + 1 + 1 + (1 + 2))

theorem completed (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (ws : List Window)
    (is : List ℕ) (old : List Public) {new : List Public} {rest : List ℕ} {retained : Bool}
    {coins : List Bool} {work : ℕ} (h : Completed s w is old new rest retained coins work) :
    lap.Exec (input s is (w :: ws) (CorrectedArchiveLedgerAppendCm.stream old).reverse)
      (input s is ws (CorrectedArchiveLedgerAppendCm.stream new).reverse) coins (lapFee w is rest retained work) := by
  apply lap_run s w ws is rest _ _ retained
  cases h with
  | hit r unread bound fit resident ran => exact (CorrectedIndexedPublicScanCm.hit s w r unread old bound fit resident ran).2
  | exhausted ran => exact (CorrectedIndexedPublicScanCm.exhausted s w (CorrectedArchiveLedgerAppendCm.stream old).reverse ran).2

/-- The second target uses the fair stream immediately after the first
target's actual draws, including draws made by an exhausted attempt. -/
inductive Trace (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) :
    Stream → List Window → List Public → List Public → List Bool → List Bool → ℕ → Prop
  | done (stream : Stream) (old : List Public) : Trace s is stream [] old old [] [] 0
  | next {stream w ws old mid new rest retained coins tail report work later}
      (reached : Completed s w is old mid rest retained coins work)
      (fair : Draw.Covers stream 0 coins)
      (remaining : Trace s is (Fair.drop coins.length stream) ws mid new report tail later) :
      Trace s is stream (w :: ws) old new (retained :: report) (coins ++ tail)
        (lapFee w is rest retained work + 2 + later)

/-- Every queued target completes in order. The loop preserves every
committed frame and pays the sum of target charges plus the final exit. -/
theorem reached (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ)
    {stream : Stream} {ws : List Window} {old new : List Public} {report coins : List Bool} {work : ℕ}
    (trace : Trace s is stream ws old new report coins work) :
    report.length = ws.length ∧ Draw.Covers stream 0 coins ∧
      block.Exec (input s is ws (CorrectedArchiveLedgerAppendCm.stream old).reverse)
        (input s is [] (CorrectedArchiveLedgerAppendCm.stream new).reverse) coins (work + 1) := by
  suffices h : report.length = ws.length ∧ Draw.Covers stream 0 coins ∧
      lap.Travel live (input s is ws (CorrectedArchiveLedgerAppendCm.stream old).reverse)
        (input s is [] (CorrectedArchiveLedgerAppendCm.stream new).reverse) coins work by
    exact ⟨h.1, h.2.1, h.2.2.exit rfl⟩
  induction trace with
  | done stream old =>
    exact ⟨rfl, trivial, Draw.Runs.refl _ _⟩
  | @next stream w ws old mid new rest retained coins tail report work later target active remaining ih =>
    have a := (completed s w ws is old target).travel (i := live) (show [Cell.mark] ≠ [] by simp)
    have b := (Fair.covers_drop _ _ _ _).mp ih.2.1
    have both : Draw.Covers stream 0 (coins ++ tail) := Draw.covers_append.mpr
      ⟨active, by simpa only [Nat.zero_add, Nat.add_zero] using b⟩
    exact ⟨congrArg Nat.succ ih.1, both, a.trans ih.2.2⟩

end CorrectedBandTargetQueueCm

#print axioms CorrectedBandTargetQueueCm.load_run
#print axioms CorrectedBandTargetQueueCm.completed
#print axioms CorrectedBandTargetQueueCm.reached
