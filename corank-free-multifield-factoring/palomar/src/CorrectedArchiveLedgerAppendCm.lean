/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedArchiveBookMountCm
public import PrivateRowChronologyCm
public import Batteries.Tactic.OpenPrivate
import all PrivateRowChronologyCm

public section

/-! Append the actual public archive frame to a reverse chronological
ledger. Only the new frame is transferred. Its field and divided
rational report are the same ones read from the reached archive. -/
noncomputable section
namespace CorrectedArchiveLedgerAppendCm

open BitTape BitXCode
open TreeIO (tape width)
open CorrectedArchiveFrameCm (Request frame request)
open private transfer transferExec finish from PrivateRowChronologyCm

abbrev Local := CompactSourcePlanCm.Tape
abbrev Tape := Local ⊕ Unit

@[expose] def bank (localState : Store Local Cell) (ledger : List Cell) : Store Tape Cell
  | .inl i => localState i
  | .inr () => ledger

private def localLink : Link Local Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def ledgerLink : Link Bool Tape where
  toSlot | false => some (.inl (.inr .x)) | true => some (.inr ())
  fromSlot | .inl (.inr .x) => some false | .inr () => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((i | p) | u) j h
    · cases h
    · cases p <;> cases h; rfl
    · cases u
      cases h
      rfl

private def write := ledgerLink.subcall (transfer (some .last))
private def idle := Order.Control.one (fun (_ : View Tape Cell) _ => .stay)
private def keep (view : View Tape Cell) := view (.inl (.inr .second)) == some (.bit true)

def block :=
  (localLink.subcall CorrectedArchiveBookMountCm.block).seq
    (Rational.Branch.choose keep write idle)

@[expose] def fee (s : Store FreshSetupEntryCm.Tape Cell) (r : Request) :=
  CorrectedArchiveBookMountCm.mountFee s
    (TreeIO.bill CorrectedArchiveBookMountCm.program
      (CorrectedArchiveBookMountCm.input (CorrectedArchiveBookMountCm.savedBook r) r.archive)
      (frame r) true (CorrectedArchiveBookMountCm.visits r)) + 1 +
    (width (frame r) + 1 + 2)

private theorem written (s : Store FreshSetupEntryCm.Tape Cell) (out : T) (ledger : List Cell) :
    write.Exec (bank (CompactSourcePlanCm.bank s (tape out) [] [] [.bit true]) ledger)
      (bank (CompactSourcePlanCm.bank s [] [] [] [.bit true])
        ((Packing.segment out).reverse ++ ledger)) (width out + 1) := by
  have ran := transferExec (some .last) (tape out) ledger
  have ordered : finish (some .last) ((tape out).reverse ++ ledger) =
      (Packing.segment out).reverse ++ ledger := by
    rw [Packing.segment, List.reverse_append, List.reverse_singleton]
    rfl
  rw [ordered, TreeIO.tape_len] at ran
  exact ledgerLink.subrun ran (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
    rintro ((i | p) | u) h
    · rfl
    · cases p <;> first | rfl | cases h
    · cases u
      cases h)

theorem appended (s : Store FreshSetupEntryCm.Tape Cell) (r : Request) (ledger : List Cell)
    (resident : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook r)) :
    block.Exec (bank (CompactSourcePlanCm.bank s (tape r.archive.tree) [] [] []) ledger)
      (bank (CompactSourcePlanCm.bank s [] [] [] [.bit true])
        ((Packing.segment (frame r)).reverse ++ ledger)) (fee s r) := by
  let middle := bank (CompactSourcePlanCm.bank s (tape (frame r)) [] [] [.bit true]) ledger
  have mounted := localLink.subrun (CorrectedArchiveBookMountCm.physical r s resident)
    (m := bank (CompactSourcePlanCm.bank s (tape r.archive.tree) [] [] []) ledger)
    (s := middle) (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | u) h
      · cases h
      · cases u
        rfl)
  have stored := Rational.Branch.choose_yes (D := idle) (show keep (peek middle) = true from rfl)
    (written s (frame r) ledger)
  exact mounted.seq stored

@[expose] def stream (records : List CorrectedPrivateSurveyCm.Public) :=
  Packing.batch CorrectedPrivateSurveyCm.input (records.map Sum.inr)

theorem appended_archive (s : Store FreshSetupEntryCm.Tape Cell) (r : Request)
    (records : List CorrectedPrivateSurveyCm.Public) (bound : ℕ)
    (fit : ∀ pe ∈ Wave3GCRTParityRow.entries (request r),
      (Wave3GCRTParityLabels.code pe.1).size ≤ bound)
    (resident : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook r)) :
    block.Exec (bank (CompactSourcePlanCm.bank s (tape r.archive.tree) [] [] []) (stream records).reverse)
      (bank (CompactSourcePlanCm.bank s [] [] [] [.bit true])
        (stream (records ++ [.archive (request r) bound fit])).reverse) (fee s r) := by
  have canonical : (stream (records ++ [.archive (request r) bound fit])).reverse =
      (Packing.segment (frame r)).reverse ++ (stream records).reverse := by
    simp only [stream, List.map_append, List.map_cons, List.map_nil, Packing.batch, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.reverse_append,
      CorrectedArchiveFrameCm.survey_input r bound fit]
  rw [canonical]
  exact appended s r _ resident

end CorrectedArchiveLedgerAppendCm

#print axioms CorrectedArchiveLedgerAppendCm.appended_archive
