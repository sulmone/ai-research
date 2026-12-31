/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactIndexedSourcePlanCm
public import BitTapePackQueueRead
public import BitTapeDFSLoop
public import BitTapeOrderControl
import all BitTapePackQueueRead
import all BitTapeDFSLoop
import all BitTapeOrderControl

public section

/-! Read each occurrence ordinal from a bounded tape. Reuse the resident
window and setup on each lap. A completed attempt either leaves an empty
result register or stops the scan with its result on that register. -/
noncomputable section
namespace CompactIndexedSourceScanCm

open BitTape BitXCode BitYCost
open BitTape.Packing.Queue (Reg)
open TreeIO (state tape width)
open CompactSourceTemplateCm (Window)
open CompactIndexedArchivePlanCm (indexWindow)
open CompactSourcePlanCm (bank)

set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

inductive Extra where
  | pending | resident | more
  deriving DecidableEq

instance : Fintype Extra := ⟨{.pending, .resident, .more}, by intro i; cases i <;> simp⟩

abbrev Base := CompactSourcePlanCm.Tape
abbrev Port := Base ⊕ Extra

local instance : DecidableEq Port := Classical.decEq _

private def pending : Port := .inr .pending
private def resident : Port := .inr .resident
private def more : Port := .inr .more
private def value : Port := .inl (.inr .x)
private def window : Port := .inl (.inr .first)
private def flag : Port := .inl (.inr .second)

@[expose] def records (is : List ℕ) : List Cell :=
  is.flatMap fun i => Packing.segment (num i)

private def mark (is : List ℕ) : List Cell := if is.isEmpty then [] else [.mark]

def store (localTape : Store Base Cell) (queue windowTape latch : List Cell) : Store Port Cell
  | .inl i => localTape i
  | .inr .pending => queue
  | .inr .resident => windowTape
  | .inr .more => latch

def input (setup : Store FreshSetupEntryCm.Tape Cell) (w : Window) (is : List ℕ) :
    Store Port Cell :=
  store (bank setup [] [] [] []) (records is) (tape w.tree) (mark is)

@[expose] def poolOrdinals (m : ℕ) : List ℕ := List.range (m + 1)

theorem pool_ordinal {m : ℕ} (i : NativeMixedLedger.FieldSlot m) :
    NativeMixedLedger.slotID i ∈ poolOrdinals m :=
  List.mem_range.mpr (CompactIndexedSourcePlanCm.ordinal_lt i)

def final (setup : Store FreshSetupEntryCm.Tape Cell) (w : Window) (is : List ℕ)
    (payload : List Cell) : Store Port Cell :=
  store (bank setup payload [] [] []) (records is) (tape w.tree) []

private def readLink : Link Reg Port where
  toSlot
    | .src => some pending
    | .ctx => some resident
    | .flag => some flag
    | .arg => some value
    | _ => none
  fromSlot
    | .inr .pending => some .src
    | .inr .resident => some .ctx
    | .inl (.inr .second) => some .flag
    | .inl (.inr .x) => some .arg
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((i | p) | e) j h
    · cases h
    · cases p <;> cases h <;> rfl
    · cases e <;> cases h <;> rfl

private def pairLink : Link Pair.Port Port where
  toSlot i := some (.inl (.inr i))
  fromSlot
    | .inl (.inr i) => some i
    | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro ((i | p) | e) j h <;> cases h
    rfl

private def localLink : Link Base Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (i | e) j h <;> cases h
    rfl

private def swap : T :=
  .pair (T.mk (T.mk T.arg.snd T.arg.fst) (.literal (.bit false))) .nil

private def moveWindow := Block.move value window (by nofun)
def load : Block Port :=
  ((readLink.subcall Packing.Queue.Read.block).seq (pairLink.subcall (TreeIO.body swap))).seq moveWindow

@[expose] def start (setup : Store FreshSetupEntryCm.Tape Cell) (i : ℕ) (w : Window) : Store Base Cell :=
  bank setup [] [] (tape (indexWindow i w)) []

def loadFee (i : ℕ) (w : Window) : ℕ :=
  2 * width (num i) + 2 * width w.tree + 4 + 1 +
    TreeIO.bill swap (.pair w.tree (num i)) (indexWindow i w) false 10 + 1 +
    (4 * width (indexWindow i w) + 7)

theorem load_run (setup : Store FreshSetupEntryCm.Tape Cell) (i : ℕ) (w : Window) (is : List ℕ) :
    load.Exec (input setup w (i :: is))
      (store (start setup i w) (records is) (tape w.tree) [.mark]) (loadFee i w) := by
  let before := store (bank setup (tape (.pair w.tree (num i))) [] [] [.bit true])
    (records is) (tape w.tree) [.mark]
  let swapped := store (bank setup (tape (indexWindow i w)) [] [] [])
    (records is) (tape w.tree) [.mark]
  have read := readLink.subrun (Packing.Queue.Read.exec w.tree (num i) (records is) [])
    (m := input setup w (i :: is)) (s := before)
    (by intro p; cases p <;> rfl)
    (by intro p; cases p <;> rfl)
    (by
      rintro ((p | q) | e) h
      · rfl
      · cases q <;> first | rfl | cases h
      · cases e <;> first | rfl | cases h)
  have code : Call swap (.pair w.tree (num i)) (.pair (indexWindow i w) (.bit false)) 10 :=
    Call.body (((Within.arg.right.mk Within.arg.left).mk Within.literal).mono (by decide))
  have rearrange := pairLink.subrun (TreeIO.one code) (m := before) (s := swapped)
    (fun _ => rfl) (fun _ => rfl)
    (by
      rintro ((p | q) | e) h
      · rfl
      · cases h
      · cases e <;> rfl)
  have move := Block.move_exec value window (by nofun) (m := swapped)
    (s := store (start setup i w) (records is) (tape w.tree) [.mark])
    (a := tape (indexWindow i w)) rfl rfl rfl rfl (by
      rintro ((p | q) | e) a b
      · rfl
      · cases q <;> first | rfl | cases (a rfl) | cases (b rfl)
      · cases e <;> rfl)
  rw [TreeIO.tape_len] at move
  exact (read.seq rearrange).seq move

private def update (v : View Port Cell) (i : Port) : Cmd Cell :=
  match i with
  | .inr .more => if (v value).isNone && (v pending).isSome then .stay else .pop
  | _ => .stay

private def control : Block Port := Order.Control.one update

def lap (attempt : Draw.Block Base) : Draw.Block Port :=
  (load.draw.seq (localLink.drawSub attempt)).seq control.draw

def block (attempt : Draw.Block Base) : Draw.Block Port := (lap attempt).again more

def lapFee (i : ℕ) (w : Window) (work : ℕ) : ℕ :=
  loadFee i w + 1 + work + 1 + 1

def after (setup : Store FreshSetupEntryCm.Tape Cell) (w : Window) (is : List ℕ)
    (payload : List Cell) : Store Port Cell :=
  store (bank setup payload [] [] []) (records is) (tape w.tree)
    (if payload.isEmpty then mark is else [])

theorem lap_run {attempt : Draw.Block Base} (setup : Store FreshSetupEntryCm.Tape Cell)
    (i : ℕ) (w : Window) (is : List ℕ) {coins : List Bool} {work : ℕ} {payload : List Cell}
    (ran : attempt.Exec (start setup i w) (bank setup payload [] [] []) coins work) :
    (lap attempt).Exec (input setup w (i :: is)) (after setup w is payload) coins
      (lapFee i w work) := by
  let mid := store (bank setup payload [] [] []) (records is) (tape w.tree) [.mark]
  have tested := localLink.drawRun ran (m := store (start setup i w) (records is) (tape w.tree) [.mark])
    (s := mid) (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | e) h
      · cases h
      · cases e <;> rfl)
  have ended : control.Exec mid (after setup w is payload) 1 := by
    apply Order.Control.exec
    rintro (p | e)
    · rfl
    · cases e
      · rfl
      · rfl
      · change (if payload.head?.isNone && (records is).head?.isSome then Cmd.stay else Cmd.pop).act
            [.mark] = if payload.isEmpty then mark is else []
        cases payload <;> cases is <;> simp [mark, records, Packing.segment, Cmd.act]
  simpa only [lap, lapFee, List.nil_append, List.append_nil] using
    ((load_run setup i w is).draw.seq tested).seq ended.draw

/-- A reached scan records exactly the accepted archive occurrence prefix
that the physical loop read, including the last ordinal on success. -/
inductive Reached (attempt : Draw.Block Base) (setup : Store FreshSetupEntryCm.Tape Cell) (w : Window) :
    List ℕ → List ℕ → List ℕ → List Cell → List Bool → ℕ → Prop
  | empty : Reached attempt setup w [] [] [] [] [] 0
  | hit {i is payload bits work} (nonempty : payload ≠ [])
      (ran : attempt.Exec (start setup i w) (bank setup payload [] [] []) bits work) :
      Reached attempt setup w (i :: is) [i] is payload bits (lapFee i w work + 2)
  | miss {i is done rest payload bits tail work total}
      (ran : attempt.Exec (start setup i w) (bank setup [] [] [] []) bits work)
      (later : Reached attempt setup w is done rest payload tail total) :
      Reached attempt setup w (i :: is) (i :: done) rest payload (bits ++ tail)
        (lapFee i w work + 2 + total)

theorem ran {attempt : Draw.Block Base} {setup : Store FreshSetupEntryCm.Tape Cell} {w : Window}
    {is done rest : List ℕ} {payload : List Cell} {coins : List Bool} {total : ℕ}
    (reached : Reached attempt setup w is done rest payload coins total) :
    is = done ++ rest ∧ (block attempt).Exec (input setup w is)
      (final setup w rest payload) coins (total + 1) := by
  suffices h : is = done ++ rest ∧ (lap attempt).Travel more (input setup w is)
      (final setup w rest payload) coins total by
    exact ⟨h.1, h.2.exit rfl⟩
  induction reached with
  | empty => exact ⟨rfl, Draw.Runs.refl _ _⟩
  | @hit i is result bits work present attemptRun =>
    have step := (lap_run setup i w is attemptRun).travel (i := more)
      (show [Cell.mark] ≠ [] by simp)
    rw [show after setup w is result = final setup w is result by
      cases result <;> simp_all [after, final]] at step
    exact ⟨rfl, step⟩
  | @miss i is done rest result bits tail work total attemptRun later ih =>
    have step := (lap_run setup i w is attemptRun).travel (i := more)
      (show [Cell.mark] ≠ [] by simp)
    change (lap attempt).Travel more (input setup w (i :: is)) (input setup w is) bits _ at step
    exact ⟨congrArg (i :: ·) ih.1, step.trans ih.2⟩

end CompactIndexedSourceScanCm

#print axioms CompactIndexedSourceScanCm.load_run
#print axioms CompactIndexedSourceScanCm.ran
