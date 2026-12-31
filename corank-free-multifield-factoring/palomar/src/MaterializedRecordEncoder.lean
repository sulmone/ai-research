module

public import BitTapePackEmitRun
public import BitTapePackWire
public import SparseRecordEncoder
import all BitTapePackEmitRun
import all BitTapePackWire

public section

namespace MaterializedRecordEncoder

noncomputable section

open BitTape BitTape.Packing
open BitXCode (num)
open BitTape.TreeIO (tape)

abbrev Tape := Option SparseRecordEncoder.Tape

@[expose] def bank {A : Type} (header forward backward count : A) : Tape → A
  | none => header
  | some i => SparseRecordEncoder.bank forward backward count i

private def emitLink : Link Once.Port Tape where
  toSlot | .x => some none | .out => some (some .forward)
  fromSlot | none => some .x | some .forward => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    intro j i h
    cases j with
    | none => cases h; rfl
    | some j => cases j <;> cases h; rfl

private def encoderLink : Link SparseRecordEncoder.Tape Tape where
  toSlot i := some (some i)
  fromSlot := id
  forward := by intro i j h; cases h; rfl
  backward := by
    intro j i h
    cases j with
    | none => cases h
    | some j => cases h; rfl

/-- Scan the materialized row records, assign dense column identifiers,
and leave both orientations ready for the sparse solver. -/
noncomputable def block : Block Tape :=
  (emitLink.subcall (Wire.walk Emit.fast.code)).seq
    (encoderLink.subcall SparseRecordEncoder.encoder)

@[expose] def width (rows : List (List ℕ)) := Emit.space rows.length (Survey.largest rows)

@[expose] def price (rows : List (List ℕ)) : ℕ :=
  let w := width rows
  let es := Emit.pairs rows 0
  let f := Rank.withRank es
  Walk.price Emit.fast.code (Emit.fast.fee (Emit.cap w)) rows.length + 1 +
    (Rank.price w es.length + 1 + SparseRecordEncoder.sortFee w (SparseRecordEncoder.edgeRows w f) + 1 +
      (f.length * (7 * w + 11) + 3) + 1 +
      SparseRecordEncoder.sortFee w (SparseRecordEncoder.edgeRows w (f.map Prod.swap)))

theorem encode_records (rows : List (List ℕ))
    (sorted : ∀ row ∈ rows, row.Pairwise (fun a b => a < b)) :
    let w := width rows
    let es := Emit.pairs rows 0
    block.Exec (bank (tape (num w)) (Survey.records rows 0) [] (Rank.zeros w))
      (bank (tape (num w)) (SparseRecordEncoder.forward w es) (SparseRecordEncoder.backward w es)
        (Compact.bin (Rank.order es).length)) (price rows) := by
  intro w es
  have emitted := Wire.walk_run (Emit.compiled rows)
  have first := emitLink.subrun emitted
    (m := bank (tape (num w)) (Survey.records rows 0) [] (Rank.zeros w))
    (s := bank (tape (num w)) (Emit.stream w rows 0) [] (Rank.zeros w))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      intro i h
      cases i with
      | none => cases h
      | some i => cases i <;> first | rfl | cases h)
  have esRoom : es.length < 2^w := by
    have h := Emit.room rows
    exact lt_of_le_of_lt (Nat.le_add_left _ _) h
  have prepared := SparseRecordEncoder.encoder_exec (Emit.fits rows) esRoom (Emit.ordered rows 0 sorted)
  have second := encoderLink.subrun prepared
    (m := bank (tape (num w)) (Emit.stream w rows 0) [] (Rank.zeros w))
    (s := bank (tape (num w)) (SparseRecordEncoder.forward w es) (SparseRecordEncoder.backward w es)
      (Compact.bin (Rank.order es).length))
    (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl)
    (by
      intro i h
      cases i with
      | none => rfl
      | some _ => cases h)
  exact first.seq second

end

end MaterializedRecordEncoder

#print axioms MaterializedRecordEncoder.encode_records
