/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddCertificateSurveyCm
public import TreeTapePairCm
public import ExpandedRadixRecoveryCm
public import Batteries.Tactic.OpenPrivate
public import PrivateRowChronologyCm
import all PrivateRowChronologyCm
public import NarrowOddLiveCommitCm
import all NarrowOddLiveCommitCm

public section

/-! Commit a reached multiarchive certificate to the reverse key journal
and append the very same source-first archives to the corrected ledger.
The absent-marker branch leaves both resident ledgers in place. -/
noncomputable section
namespace NarrowOddLedgerCommitCm

open BitTape BitXCode BitTape.Packing
open BitTape.Packing.Walk (cells)
open TreeIO (tape width)
open PrivateCompletionMaskCm (Certificate)
open PrivateCompletionDictionaryCm (record)
open NarrowOddCertificateSurveyCm (Item archives rows display)
open CorrectedArchiveLedgerAppendCm (stream)
open BandArchiveRationalParityCm (Archive)
open ExpandedRadixRecoveryCm (injection)
open private transfer transferExec finish from PrivateRowChronologyCm
open private evaluate evaluated from NarrowOddLiveCommitCm

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 8500000

inductive Extra where
  | saved | book | ledger | keys
  deriving DecidableEq

@[expose] instance : Fintype Extra :=
  ⟨{.saved,.book,.ledger,.keys},by intro e; cases e <;> simp⟩

abbrev Tape := Walk.Port⊕Extra

@[expose] def bank (w : Store Walk.Port Cell) (saved book ledger keys : List Cell) : Store Tape Cell
  | .inl i => w i
  | .inr .saved => saved
  | .inr .book => book
  | .inr .ledger => ledger
  | .inr .keys => keys

@[expose] def ctx : Tape := .inl .ctx
@[expose] def savedPort : Tape := .inr .saved
@[expose] def bookPort : Tape := .inr .book
@[expose] def ledgerPort : Tape := .inr .ledger
@[expose] def keyPort : Tape := .inr .keys

private def walkLink : Link Walk.Port Tape :=
  injection Sum.inl (fun _ _ h=>Sum.inl.inj h)

private def logLink : Link Bool Tape :=
  injection (fun | false=>ctx | true=>keyPort) (by
    intro i j h
    cases i <;> cases j <;> first | rfl | cases h)

private def access (i j : Tape) (ne : i≠j) : Link Once.Port Tape :=
  injection (fun | .x=>i | .out=>j) (by
    intro a b h
    cases a <;> cases b <;> first | rfl | exact (ne h).elim | exact (ne h.symm).elim)

private def keyWrite := logLink.subcall (transfer (some .last))
private def save := Block.copy ctx savedPort (by decide)
private def bookCopy := Block.copy bookPort ctx (by decide)
private def pack := (access savedPort ctx (by decide)).subcall TreeTapePairCm.block
private def format := walkLink.subcall (evaluate NarrowOddCertificateSurveyCm.program)
private def emit := walkLink.subcall Walk.emit
private def appendLedger := (access (.inl .out) ledgerPort (by decide)).subcall Wire.Cat.block

private def commit := (((((save.seq keyWrite).seq bookCopy).seq pack).seq format).seq emit).seq appendLedger

private def present (v : View Tape Cell) := v ctx == some (.bit false)

def block := Rational.Branch.choose present commit (Block.clear ctx)

@[expose] def state (value : T) (book : T) (ledger keys : List Cell) :=
  bank (Walk.place [] value []) [] (tape book) ledger keys

@[expose] def price (c : Certificate) (book : T) (xs : List Item) :=
  4*width (record c)+3*width book+TreeTapePairCm.fee (record c)+
    TreeIO.bill NarrowOddCertificateSurveyCm.program (.pair (record c) book)
      (.pair (cells (display xs)) .nil) false (NarrowOddCertificateSurveyCm.visits xs)+
    12*(display xs).length+26

theorem written (c : Certificate) (book : T) (xs : List Item)
    (exactArchives : c.2=BitYPrivate.listTree Archive.tree (archives xs))
    (resident : ∀ it∈xs,book=CorrectedArchiveBookMountCm.savedBook it.job)
    (ledger keys : List Cell) :
    block.Exec (state (record c) book ledger keys)
      (state .nil book ((display xs).reverse++ledger) ((segment (record c)).reverse++keys))
      (price c book xs) := by
  let raw := tape (record c)
  let keys' := (segment (record c)).reverse++keys
  let view (word out saved log ledger : List Cell) :=
    bank (Walk.bank [] word out [] []) saved (tape book) ledger log
  have a : save.Exec (state (record c) book ledger keys)
      (view raw [] raw keys ledger) (3*raw.length+4) := by
    apply Block.copy_exec ctx savedPort _ rfl rfl rfl
    rintro (_|e) h
    · rfl
    · cases e <;> first | rfl | exact (h rfl).elim
  have written := transferExec (some .last) raw keys
  have shape : finish (some .last) (raw.reverse++keys)=keys' := by
    rw [show keys'=(raw++[Cell.last]).reverse++keys from rfl,List.reverse_append,List.reverse_singleton]
    rfl
  rw [shape] at written
  have b := logLink.subrun written (m:=view raw [] raw keys ledger)
    (s:=view [] [] raw keys' ledger)
    (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl)
    (by
      intro i h
      rcases i with i|i
      · cases i <;> first | rfl | exact (by change logLink.fromSlot ctx=none at h; have bad := logLink.forward false ctx rfl; rw [h] at bad; cases bad)
      · cases i <;> first | rfl | exact (by change logLink.fromSlot keyPort=none at h; have bad := logLink.forward true keyPort rfl; rw [h] at bad; cases bad))
  have copyBook : bookCopy.Exec (view [] [] raw keys' ledger)
      (view (tape book) [] raw keys' ledger) (3*(tape book).length+4) := by
    apply Block.copy_exec bookPort ctx _ rfl rfl rfl
    rintro (i|j) h
    · cases i <;> first | rfl | exact (h rfl).elim
    · cases j <;> rfl
  have packed := (access savedPort ctx (by decide)).subrun (TreeTapePairCm.exec (record c) book)
    (m:=view (tape book) [] raw keys' ledger) (s:=view (tape (.pair (record c) book)) [] [] keys' ledger)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      intro i h
      rcases i with i|i
      · cases i <;> first | rfl | exact (by
          change (access savedPort ctx (by decide)).fromSlot ctx=none at h
          have bad := (access savedPort ctx (by decide)).forward .out ctx rfl
          rw [h] at bad
          cases bad)
      · cases i <;> first | rfl | exact (by
          change (access savedPort ctx (by decide)).fromSlot savedPort=none at h
          have bad := (access savedPort ctx (by decide)).forward .x savedPort rfl
          rw [h] at bad
          cases bad))
  let emitted := T.pair (cells (display xs)) .nil
  have formatted := walkLink.subrun
    (evaluated []
      (NarrowOddCertificateSurveyCm.counted c book xs exactArchives resident))
    (m:=view (tape (.pair (record c) book)) [] [] keys' ledger) (s:=view (tape emitted) [] [] keys' ledger)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|i) h
      · have bad := walkLink.forward i (.inl i) rfl
        rw [h] at bad
        cases bad
      · cases i <;> rfl)
  have unpacked := walkLink.subrun (Walk.emit_exec (display xs) [] [] .nil)
    (m:=view (tape emitted) [] [] keys' ledger) (s:=view (tape .nil) (display xs).reverse [] keys' ledger)
    (fun _=>rfl)
    (by intro i; cases i <;> first | rfl | exact List.append_nil _)
    (by
      rintro (i|i) h
      · have bad := walkLink.forward i (.inl i) rfl
        rw [h] at bad
        cases bad
      · cases i <;> rfl)
  have appended := (access (.inl .out) ledgerPort (by decide)).subrun
    (Wire.Cat.exec (display xs).reverse ledger)
    (m:=view (tape .nil) (display xs).reverse [] keys' ledger)
    (s:=state .nil book ((display xs).reverse++ledger) keys')
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      intro i h
      rcases i with i|i
      · cases i <;> first | rfl | exact (by
          have bad := (access (.inl .out) ledgerPort (by decide)).forward .x (.inl .out) rfl
          rw [h] at bad
          cases bad)
      · cases i <;> first | rfl | exact (by
          change (access (.inl .out) ledgerPort (by decide)).fromSlot ledgerPort=none at h
          have bad := (access (.inl .out) ledgerPort (by decide)).forward .out ledgerPort rfl
          rw [h] at bad
          cases bad))
  have executed := ((((a.seq b).seq copyBook).seq packed).seq formatted).seq unpacked
  have good : present (peek (state (record c) book ledger keys))=true := rfl
  exact (Rational.Branch.choose_yes (D:=Block.clear ctx) good (executed.seq appended)).mono (by
    simp only [price,raw,TreeIO.tape_len,List.length_reverse]
    omega)

theorem missed (book : T) (ledger keys : List Cell) :
    block.Exec (state .nil book ledger keys)
      (bank (Walk.bank [] [] [] [] []) [] (tape book) ledger keys) 5 := by
  have erase : (Block.clear ctx).Exec (state .nil book ledger keys)
      (bank (Walk.bank [] [] [] [] []) [] (tape book) ledger keys) 3 := by
    apply Block.clear_exec ctx rfl rfl
    rintro (i|j) h
    · cases i <;> first | rfl | exact (h rfl).elim
    · cases j <;> rfl
  exact Rational.Branch.choose_no (P:=commit)
    (show present (peek (state .nil book ledger keys))=false from rfl) erase

theorem committed (source : Archive) (bulk : List Archive) (xs : List Item) (book : T)
    (same : archives xs=source::bulk)
    (resident : ∀ it∈xs,book=CorrectedArchiveBookMountCm.savedBook it.job)
    (old : List CorrectedPrivateSurveyCm.Public) (keys : List Cell) :
    let c := NarrowOddCertificateCommitCm.certificate source bulk
    block.Exec (state (record c) book (stream old).reverse keys)
      (state .nil book (stream (old++rows xs)).reverse ((segment (record c)).reverse++keys))
      (price c book xs) := by
  intro c
  have ran := written c book xs (NarrowOddCertificateSurveyCm.archive_provenance source bulk xs same)
    resident (stream old).reverse keys
  have next : stream (old++rows xs)=stream old++display xs := by
    simp only [stream,display,NarrowOddCertificateSurveyCm.rows,batch,List.map_append,List.flatMap_append]
  rw [next,List.reverse_append]
  exact ran

end NarrowOddLedgerCommitCm

#print axioms NarrowOddLedgerCommitCm.written
#print axioms NarrowOddLedgerCommitCm.missed
#print axioms NarrowOddLedgerCommitCm.committed
