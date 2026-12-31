/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SignedOccurrencePointCm
public import PrivateRowChronologyCm
public import ExpandedRadixRecoveryCm

public section

/-! Compile the reached unsigned coordinate tapes into the actual
Brown field point stream. Keep the separately reached sign on tape. -/
noncomputable section
namespace SignedPointStreamCm

open BitTape BitTape.Order BitTape.Order.Stream
open ExpandedRadixRecoveryCm (injection)
open ExpandedSignedFieldPacketCm (Occurrence)
open SignedFieldOccurrenceExpandCm (tree)
open MainInternalRequestLoop (Atom)

set_option maxHeartbeats 1000000
set_option maxRecDepth 29000

abbrev Point := SignedOccurrencePointCm.Tape
abbrev Tape := Point ⊕ Bool

@[expose] def bank (p : Store Point Cell) (reverse out : List Cell) : Store Tape Cell
  | .inl i => p i
  | .inr false => reverse
  | .inr true => out

@[expose] def signSlot : Tape := .inl (.inr true)
@[expose] def pointsSlot : Tape := .inr true

private def pointLink : Link Point Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl p => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (_|_) i h <;> cases h
    rfl

private def coordPort (first : Bool) : Pair.Port := if first then .first else .second

private def coordSlots (first : Bool) : Bool → Tape
  | false => .inl (.inl (coordPort first))
  | true => .inr false

private def coordLink (first : Bool) := injection (coordSlots first) (by
  intro i j h; cases i <;> cases j <;> first | rfl | cases h)

private def flushLink := injection (J := Tape) Sum.inr (fun _ _ => Sum.inr.inj)

private def push (c : Cell) := Order.Control.one (fun (_ : View Tape Cell) i =>
  match i with | .inr false => .push c | _ => .stay)

private def signed (first : Bool) := ((push (.bit false)).seq
  ((coordLink first).subcall PrivateRowChronologyCm.flush)).seq (push .last)

private def stage := ((signed true).seq (signed false)).seq
  (flushLink.subcall PrivateRowChronologyCm.flush)

def block := (pointLink.subcall SignedOccurrencePointCm.physical).seq stage

@[expose] def measured (u v : ℕ) :=
  ((Compact.bin u).length + 5) + 1 + ((Compact.bin v).length+5) + 1 +
    ((Compact.bin u).length+(Compact.bin v).length+4+1)

@[expose] def saved (o : Occurrence) (u v : List Cell) :=
  SignedOccurrencePointCm.bank (Pair.setup (TreeIO.tape (tree o)) [] u v)
    (Compact.bin o.2.toNat) [.bit o.2]

private theorem push_exec (c : Cell) (s : Store Point Cell) (rev out : List Cell) :
    (push c).Exec (bank s rev out) (bank s (c::rev) out) 1 :=
  Order.Control.exec _ _ _ (by rintro (_|b); rfl; cases b <;> rfl)

private theorem coordinate (o : Occurrence) (u v rev out : List Cell) (first : Bool) :
    let s := if first then u else v
    let p := saved o (if first then [] else u) (if first then v else [])
    (signed first).Exec (bank (saved o u v) rev out)
      (bank p (.last::(s.reverse ++ .bit false::rev)) out) (s.length+5) := by
  intro s p
  have h := PrivateRowChronologyCm.flush_exec s.reverse (.bit false::rev)
  rw [List.reverse_reverse, List.length_reverse] at h
  have touched (flag b : Bool) :
      (coordLink flag).fromSlot (coordSlots flag b) ≠ none := by
    have yes := (coordLink flag).forward b (coordSlots flag b) rfl
    rw [yes]
    nofun
  have turn := (coordLink first).subrun h
    (m := bank (saved o u v) (.bit false::rev) out) (s := bank p (s.reverse ++ .bit false::rev) out)
    (by intro b; cases b <;> cases first <;> rfl)
    (by intro b; cases b <;> cases first <;> rfl)
    (by
      rintro ((i|b)|b) passed
      · cases i <;> cases first <;> first | rfl | exact ((touched _ false) passed).elim
      · cases b <;> rfl
      · cases b
        · exact ((touched first true) passed).elim
        · rfl)
  have run := ((push_exec (.bit false) (saved o u v) rev out).seq turn).seq
    (push_exec .last p (s.reverse ++ .bit false::rev) out)
  exact run.mono (by omega)

private theorem unsigned_record (n : ℕ) :
    record (n : ℤ) = .bit false :: (Compact.bin n ++ [.last]) := by
  simp [record, Add.term, Rect.Signed.tape, Rect.Signed.sign, Rect.nat, Compact.bin]

theorem produce (o : Occurrence) (tail : List Atom) :
    let input := bank (SignedOccurrencePointCm.bank (Pair.setup (TreeIO.tape (tree o)) [] [] []) [] [])
      [] (Field.points tail)
    let output := bank (saved o [] []) [] (Field.points (o.1.atom::tail))
    block.Exec input output
      (SignedOccurrencePointCm.pointFee o+1+SignedOccurrencePointCm.signFee o+1+1+1+
        measured o.1.atom.point.1 o.1.atom.point.2) ∧
      output signSlot = [.bit o.2] ∧ output pointsSlot = Field.points (o.1.atom::tail) := by
  intro input output
  let u := Compact.bin o.1.atom.point.1
  let v := Compact.bin o.1.atom.point.2
  let rest := Field.points tail
  let ru := .last::(u.reverse ++ [.bit false])
  let rv := .last::(v.reverse ++ .bit false::ru)
  have read := pointLink.subrun (SignedOccurrencePointCm.exec o) (m := input)
    (s := bank (saved o u v) [] rest)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|b) h; cases h; cases b <;> rfl)
  have first := coordinate o u v [] rest true
  have second := coordinate o [] v ru rest false
  have packed : rv.reverse ++ rest = Field.points (o.1.atom::tail) := by
    rw [Field.points_cons]
    simp only [unsigned_record, rv, ru, List.reverse_cons, List.reverse_append,
      List.reverse_reverse, List.reverse_nil, List.cons_append, List.nil_append,
      List.append_assoc]
    rfl
  have size : rv.length = u.length+v.length+4 := by
    simp only [rv, ru, List.length_cons, List.length_append, List.length_reverse, List.length_nil]
    omega
  have flush := PrivateRowChronologyCm.flush_exec rv.reverse rest
  rw [List.reverse_reverse, List.length_reverse, packed, size] at flush
  have last := flushLink.subrun flush (m := bank (saved o [] []) rv rest) (s := output)
    (by intro b; cases b <;> rfl) (by intro b; cases b <;> rfl) (by
      rintro (_|b) h
      · rfl
      · have yes := flushLink.forward b (.inr b) rfl
        rw [yes] at h
        cases h)
  exact ⟨read.seq ((first.seq second).seq last), rfl, rfl⟩

end SignedPointStreamCm

#print axioms SignedPointStreamCm.produce
