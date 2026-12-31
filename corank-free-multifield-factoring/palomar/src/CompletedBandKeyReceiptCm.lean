/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NewestPublicFrameCm
public import CorrectedBandAllLabelsCm
public import PrivateCompletionDictionaryCm
public import Batteries.Tactic.OpenPrivate
public import PrivateRowChronologyCm
import all PrivateRowChronologyCm
import all CompactIndexedSourceScanCm
import all CompactSourceTemplateCm

public section

/-! Record the original numerical target together with the genuinely
accepted divided archive. Read only the newly appended public frame,
and keep the field occurrence in the original archive metadata. -/
noncomputable section
namespace CompletedBandKeyReceiptCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (tape width state)
open CompactSourceTemplateCm (Window)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveFrameCm (Request request)
open CorrectedArchiveLedgerAppendCm (stream)
open PrivateCompletionMaskCm (Certificate)
open private transfer transferExec finish from PrivateRowChronologyCm

set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

@[expose] def certificate (w : Window) (r : Request) : Certificate := (w.prime, r.archive.tree)

theorem occurrence (w : Window) (r : Request) :
    (PrivateCompletionDictionaryCm.record (certificate w r)).right.left.left = num r.archive.field := by rfl

/-- The certificate identifies a reached band witness. Completion of
the archive's remaining algebraic and rational descendants is separate. -/
inductive ReachedKey : ℕ → T → Prop
  | hit (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (r : Request) (unread : T)
      {indices scanned rest : List ℕ} {coins : List Bool} {work : ℕ}
      (ran : CompactIndexedSourceScanCm.Reached CompactIndexedShellAllLabelsCm.attempt s w indices scanned rest
        (tape (.pair r.archive.tree unread)) coins work) :
      ReachedKey w.prime r.archive.tree

abbrev Scan := CorrectedIndexedPublicScanCm.Port
abbrev Port := Scan ⊕ Unit

local instance : DecidableEq Port := Classical.decEq _

def bank (s : Store Scan Cell) (ledger : List Cell) : Store Port Cell := Sum.elim s (fun _ => ledger)

private def ledger : Port := .inl (.inr ())
private def window : Port := .inl (.inl (.inr .resident))
private def pair (p : Pair.Port) : Port := .inl (.inl (.inl (.inr p)))
private def log : Port := .inr ()

private def readLink : Link NewestPublicFrameCm.Port Port where
  toSlot | .ledger => some ledger | .store => some (pair .arg) | .frame => some (pair .x)
  fromSlot
    | .inl (.inr ()) => some .ledger
    | .inl (.inl (.inl (.inr .arg))) => some .store
    | .inl (.inl (.inl (.inr .x))) => some .frame
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((((_ | p) | _) | u) | v) i h
    · cases h
    · cases p <;> cases h <;> rfl
    · cases h
    · cases u; cases h; rfl
    · cases v; cases h

private def pairLink : Link Pair.Port Port where
  toSlot p := some (pair p)
  fromSlot | .inl (.inl (.inl (.inr p))) => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro ((((_ | _) | _) | _) | _) i h <;> cases h; rfl

private def stackLink : Link Once.Port Port where
  toSlot | .x => some (pair .arg) | .out => some (pair .x)
  fromSlot | .inl (.inl (.inl (.inr .arg))) => some .x | .inl (.inl (.inl (.inr .x))) => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((((_ | p) | _) | _) | _) i h
    · cases h
    · cases p <;> cases h <;> rfl
    · cases h
    · cases h
    · cases h

private def logLink : Link Bool Port where
  toSlot | false => some (pair .x) | true => some log
  fromSlot | .inl (.inl (.inl (.inr .x))) => some false | .inr () => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((((_ | p) | _) | _) | u) i h
    · cases h
    · cases p <;> cases h; rfl
    · cases h
    · cases h
    · cases u; cases h; rfl

private def peekFrame := readLink.subcall NewestPublicFrameCm.block
private def copyWindow := Block.copy window (pair .arg) (by nofun)
private def pairWindow := stackLink.subcall Wire.Cat.block
private def openPair := Order.Control.one (fun (_ : View Port Cell) j =>
  match j with | .inl (.inl (.inl (.inr .x))) => .push (.bit false) | _ => .stay)

private def encode : T :=
  .pair (.mk (.mk T.arg.fst.fst T.arg.snd.snd.snd.fst) (.literal (.bit true))) .nil

private def select := pairLink.subcall (TreeIO.body encode)

private def append := logLink.subcall (transfer (some .last))

def block := ((((peekFrame.seq copyWindow).seq pairWindow).seq openPair).seq select).seq append

def price (w : Window) (x : T) (record : Certificate) :=
  NewestPublicFrameCm.fee x + 1 + (3 * width w.tree + 4) + 1 + (2 * width w.tree + 2) + 1 + 1 + 1 +
    TreeIO.bill encode (.pair w.tree x) (PrivateCompletionDictionaryCm.record record) true 24 + 1 +
      (width (PrivateCompletionDictionaryCm.record record) + 1)

private theorem boundary (rs : List Public) (b : Bool) : (stream rs).reverse.head? ≠ some (.bit b) := by
  induction rs with
  | nil => simp [stream, batch]
  | cons r rs ih =>
    cases rs with
    | nil => simp [stream, batch, Packing.segment, List.reverse_append]
    | cons a rs =>
      have nonempty : (stream (a :: rs)).reverse ≠ [] := by
        intro empty
        have extra : (stream (a :: rs)).length = 0 := by simpa using congrArg List.length empty
        simp [stream, batch, Packing.segment] at extra
      have order : (stream (r :: a :: rs)).reverse =
          (stream (a :: rs)).reverse ++ (Packing.segment (CorrectedPrivateSurveyCm.input (.inr r))).reverse := by
        simp [stream, batch, List.reverse_append]
      rw [order, List.head?_append]
      cases h : (stream (a :: rs)).reverse with
      | nil => exact (nonempty h).elim
      | cons x tail => simpa [h] using ih

/-- A genuinely appended archive frame and the resident target window
become a certificate in the prime-keyed dictionary's existing format. -/
theorem recorded (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (r : Request)
    (rest : List ℕ) (prior : List Public) (bound : ℕ)
    (fits : ∀ pe ∈ Wave3GCRTParityRow.entries (request r),
      (Wave3GCRTParityLabels.code pe.1).size ≤ bound) (log : List Cell) :
    let frame := CorrectedPrivateSurveyCm.input (.inr (.archive (request r) bound fits))
    let rs := prior ++ [.archive (request r) bound fits]
    let origin := CorrectedIndexedPublicScanCm.success s w rest (stream rs).reverse
    block.Exec (bank origin log)
      (bank origin ((Packing.segment (PrivateCompletionDictionaryCm.record (certificate w r))).reverse ++ log))
      (price w frame (certificate w r)) := by
  intro frame rs origin
  let priorTape := (stream prior).reverse
  let ledgerTape := (stream rs).reverse
  let windowTape := tape w.tree
  let viewed (x arg : List Cell) := CorrectedIndexedPublicScanCm.bank
    (CompactIndexedSourceScanCm.store (CompactSourcePlanCm.bank s x arg [] [.bit true])
      (CompactIndexedSourceScanCm.records rest) windowTape []) ledgerTape
  have newest : ledgerTape = (Packing.segment frame).reverse ++ priorTape := by
    simp [ledgerTape, rs, frame, priorTape, stream, batch, List.flatMap_append, List.reverse_append]
  have a := readLink.subrun (NewestPublicFrameCm.copied frame priorTape (boundary prior))
    (m := bank origin log) (s := bank (viewed (tape frame) []) log)
    (by intro j; cases j <;> first | rfl | exact newest.symm)
    (by intro j; cases j <;> first | rfl | exact newest.symm)
    (by
      rintro ((((_ | p) | e) | u) | v) h
      · rfl
      · cases p <;> first | rfl | cases h
      · cases e <;> rfl
      · cases u; cases h
      · cases v; rfl)
  have b := Block.copy_exec window (pair .arg) (by nofun) (m := bank (viewed (tape frame) []) log)
    (s := bank (viewed (tape frame) windowTape) log) (a := windowTape) rfl rfl rfl (by
      rintro ((((_ | p) | e) | u) | v) h
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases e <;> rfl
      · cases u; rfl
      · cases v; rfl)
  have c := stackLink.subrun (Wire.Cat.exec windowTape (tape frame))
    (m := bank (viewed (tape frame) windowTape) log) (s := bank (viewed (windowTape ++ tape frame) []) log)
    (by intro j; cases j <;> rfl) (by intro j; cases j <;> rfl) (by
      rintro ((((_ | p) | e) | u) | v) h
      · rfl
      · cases p <;> first | rfl | cases h
      · cases e <;> rfl
      · cases u; rfl
      · cases v; rfl)
  let input := T.pair w.tree frame
  have arm : openPair.Exec (bank (viewed (windowTape ++ tape frame) []) log)
      (bank (viewed (tape input) []) log) 1 := by
    apply Order.Control.exec
    rintro ((((_ | p) | e) | u) | v)
    · rfl
    · cases p with
      | x => exact (Walk.pair_tape w.tree frame).symm
      | arg => rfl
      | first => rfl
      | second => rfl
    · cases e <;> rfl
    · cases u; rfl
    · cases v; rfl
  let record := PrivateCompletionDictionaryCm.record (certificate w r)
  have encoded : Call encode input (.pair record (.bit true)) 24 := by
    apply Call.body
    have arg : Within .arg (TreeIO.frame encode.left input .nil) input 2 := Within.arg
    exact ((arg.left.left.mk arg.right.right.right.left).mk Within.literal).mono (by decide)
  have d := pairLink.subrun (TreeIO.one encoded)
    (m := bank (viewed (tape input) []) log) (s := bank (viewed (tape record) []) log)
    (by intro j; cases j <;> rfl) (by intro j; cases j <;> rfl) (by
      rintro ((((_ | p) | e) | u) | v) h
      · rfl
      · cases h
      · cases e <;> rfl
      · cases u; rfl
      · cases v; rfl)
  have stored := transferExec (some .last) (tape record) log
  have canonical : finish (some .last) ((tape record).reverse ++ log) =
      (Packing.segment record).reverse ++ log := by
    rw [Packing.segment, List.reverse_append, List.reverse_singleton]
    rfl
  rw [canonical, TreeIO.tape_len] at stored
  have e := logLink.subrun stored (m := bank (viewed (tape record) []) log)
    (s := bank origin ((Packing.segment record).reverse ++ log))
    (by intro j; cases j <;> rfl) (by intro j; cases j <;> rfl) (by
      rintro ((((_ | p) | e) | u) | v) h
      · rfl
      · cases p <;> first | rfl | cases h
      · cases e <;> rfl
      · cases u; rfl
      · cases v; cases h)
  simpa only [block, peekFrame, copyWindow, pairWindow, select, append, price, record, input, windowTape, TreeIO.tape_len]
    using (((((a.seq b).seq c).seq arm).seq d).seq e)

end CompletedBandKeyReceiptCm

#print axioms CompletedBandKeyReceiptCm.recorded
