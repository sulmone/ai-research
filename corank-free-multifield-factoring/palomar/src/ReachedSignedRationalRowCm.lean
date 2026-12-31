/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedSignedViewRowCm
public import ReachedSignedEvaluatorCm
public import Batteries.Tactic.OpenPrivate
import all ReachedSignedViewRowCm

public section

/-! Read the rational word of the actual signed row and write one
native picker record in the same ordinal position. -/
noncomputable section
namespace ReachedSignedRationalRowCm

open BitTape BitXCode BitYCost
open PostPeelSignedArchiveCm (SignedRow)
open ExpandedRadixRecoveryCm (injection)
open ReachedSignedViewRowCm (Tape bank start frame)
open private reader read_exec treeLink from ReachedSignedViewRowCm

set_option maxRecDepth 28500
set_option maxHeartbeats 4500000

@[expose] def source (r : SignedRow) := ReachedSignedEvaluatorCm.Source.signed (ExpandedSignedSplitCm.rationalPart r.entries)
@[expose] def view (r : SignedRow) := ReachedSignedEvaluatorCm.fragment (source r)
@[expose] def encoded (r : SignedRow) := SignedViewPayloadCm.frame (view r)

private def projection : T :=
  let split := T.app (.literal ExpandedSignedSplitCm.program) T.arg
  let rational := split.fst.snd.fst
  ((T.literal (.bit false)).mk ((T.literal (.bit false)).mk rational)).mk (.literal (.bit true))

def code : T := T.pair projection .nil
@[expose] def projectFee (r : SignedRow) := ExpandedSignedSplitCm.fee r.entries+40

theorem projects (r : SignedRow) :
    Call code (PostPeelSignedArchiveCm.frame r) (.pair (ReachedSignedEvaluatorCm.tree (source r)) (.bit true))
      (projectFee r) := by
  apply Call.body
  let ρ := TreeIO.frame projection (PostPeelSignedArchiveCm.frame r) .nil
  have x : Within .arg ρ (PostPeelSignedArchiveCm.frame r) 2 := Within.arg
  have parts := (ExpandedSignedSplitCm.counted r).run Within.literal x
  exact ((Within.literal.mk (Within.literal.mk parts.left.right.left)).mk Within.literal).mono
    (by unfold projectFee; omega)

private def project := treeLink.subcall (TreeIO.body code)
private def stamp (_ : View Tape Cell) : Tape → Cmd Cell
  | .inl .x => .push (.bit false)
  | _ => .stay
private def consCell := Order.Control.one stamp
private def encodeLink : Link Bool Tape where
  toSlot | false => some (.inl .x) | true => some (.inr .views)
  fromSlot | .inl .x => some false | .inr .views => some true | _ => none
  forward := by rintro (_|_) i h <;> cases h <;> rfl
  backward := by rintro (p|i) j h; cases p <;> cases h; rfl; cases i <;> cases h; rfl

private def encode := encodeLink.subcall SignedViewPayloadCm.block
def block := ((reader.seq project).seq consCell).seq encode

def price (r : SignedRow) :=
  ReachedSignedViewRowCm.readPrice r+1+
    TreeIO.bill code (PostPeelSignedArchiveCm.frame r) (ReachedSignedEvaluatorCm.tree (source r)) true
      (projectFee r)+1+1+1+(3*(view r).length+2)

theorem reached (field : ℕ) (r : SignedRow) (rest prior : List Cell) :
    block.Exec (start (TreeIO.tape (num field)) (frame r++rest) prior)
      (start (TreeIO.tape (num field)) rest ((encoded r).reverse++prior)) (price r) := by
  let key := TreeIO.tape (num field)
  let tree := ReachedSignedEvaluatorCm.tree (source r)
  let s (pair : Store Pair.Port Cell) (out : List Cell) := bank pair key rest [] [] [] out
  let row := s (TreeIO.state (PostPeelSignedArchiveCm.frame r) true) prior
  let projected := s (TreeIO.state tree true) prior
  let staged := s (Pair.setup (view r) [] [] [.bit true]) prior
  let done := start key rest ((encoded r).reverse++prior)
  have a := read_exec field r rest prior
  have b := treeLink.subrun (TreeIO.one (projects r)) (m:=row) (s:=projected)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|i) h; cases h; cases i <;> rfl)
  have c : consCell.Exec projected staged 1 := by
    apply Order.Control.exec
    rintro (p|i)
    · cases p <;> rfl
    · cases i <;> rfl
  have d := encodeLink.subrun (SignedViewPayloadCm.exec (view r) prior) (m:=staged) (s:=done)
    (by intro flag; cases flag <;> rfl) (by intro flag; cases flag <;> rfl) (by
      rintro (p|i) h
      · cases p <;> first | rfl | cases h
      · cases i <;> first | rfl | cases h)
  exact (((a.seq b).seq c).seq d).mono (by unfold price; omega)

end ReachedSignedRationalRowCm

#print axioms ReachedSignedRationalRowCm.reached
