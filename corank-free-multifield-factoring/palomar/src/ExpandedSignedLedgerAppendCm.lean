module

public import ExpandedSignedParityCm
public import PrivateRowChronologyCm
public import Batteries.Tactic.OpenPrivate
import all PrivateRowChronologyCm

public section

/-! Append each actual expanded parity frame to the reverse ledger.
The same frames enter the expanded survey in chronological order. -/
noncomputable section
namespace ExpandedSignedLedgerAppendCm

open BitTape BitTape.Packing BitXCode
open PhysicalSignedPeelingCm (Row StampedAtom)
open ExpandedLedgerSurveyCm (Record frame)
open private transfer transferExec finish from PrivateRowChronologyCm

set_option maxRecDepth 27000
set_option maxHeartbeats 650000

abbrev Tape := ExpandedLedgerSurveyCm.Tape ⊕ (Pair.Port ⊕ Unit)

@[expose] def bank (survey : Store ExpandedLedgerSurveyCm.Tape Cell) (row : Store Pair.Port Cell)
    (ledger : List Cell) : Store Tape Cell
  | .inl i => survey i
  | .inr (.inl i) => row i
  | .inr (.inr _) => ledger

private def rowLink : Link Pair.Port Tape where
  toSlot i := some (.inr (.inl i))
  fromSlot | .inr (.inl i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|(_|_)) i h <;> cases h; rfl

private def appendLink : Link Bool Tape where
  toSlot | false => some (.inr (.inl .x)) | true => some (.inr (.inr ()))
  fromSlot | .inr (.inl .x) => some false | .inr (.inr ()) => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_|(i|u)) j h
    · cases h
    · cases i <;> cases h
      rfl
    · cases u
      cases h
      rfl

@[expose] def forward : Tape := .inl (.inl (some .forward))

private def orientLink : Link Bool Tape where
  toSlot | false => some (.inr (.inr ())) | true => some forward
  fromSlot | .inr (.inr ()) => some false | .inl (.inl (some .forward)) => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (((_|p)|_)|(_|u)) i h
    · cases h
    · cases p <;> cases h
      rfl
    · cases h
    · cases h
    · cases u
      cases h
      rfl

private def surveyLink : Link ExpandedLedgerSurveyCm.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

@[expose] def stream (rs : List Record) := batch frame rs

def append := (rowLink.subcall ExpandedSignedParityCm.block).seq (appendLink.subcall (transfer (some .last)))

def materialize := (orientLink.subcall PrivateRowChronologyCm.flush).seq
  (surveyLink.subcall ExpandedLedgerSurveyCm.block)

theorem appended (survey : Store ExpandedLedgerSurveyCm.Tape Cell) (prior : List Record)
    (r : Row StampedAtom) (original : T) (retained : Bool)
    (field : List (SparseParityRuns.Entry ℕ)) (positive : ∀ e ∈ field, 0 < e.1)
    (bound : ℕ) (fit : ∀ e ∈ (ExpandedSignedParityCm.expanded r original retained field positive).terms, e.1.size ≤ bound) :
    let next : Record := ⟨ExpandedSignedParityCm.expanded r original retained field positive, bound, fit⟩
    let input := ExpandedSignedParityCm.frameInput r original retained field
    append.Exec (bank survey (TreeIO.state input true) (stream prior).reverse)
      (bank survey (Pair.setup [] [] [] [.bit true]) (stream (prior++[next])).reverse)
      (TreeIO.bill ExpandedSignedParityCm.program input (frame next) true (ExpandedSignedParityCm.fee r)
        +1+(TreeIO.width (frame next)+1)) := by
  intro next input
  let ready := bank survey (TreeIO.state (frame next) true) (stream prior).reverse
  have packed := rowLink.subrun (ExpandedSignedParityCm.physical r original retained field positive bound fit)
    (m := bank survey (TreeIO.state input true) (stream prior).reverse) (s := ready)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|(_|u)) h; rfl; cases h; cases u; rfl)
  have copied := transferExec (some .last) (TreeIO.tape (frame next)) (stream prior).reverse
  have identity : finish (some .last) ((TreeIO.tape (frame next)).reverse ++ (stream prior).reverse) =
      (stream (prior++[next])).reverse := by
    simp only [stream, batch, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.reverse_append, Packing.segment, List.reverse_singleton, List.singleton_append]
    rfl
  rw [identity, TreeIO.tape_len] at copied
  have stored := appendLink.subrun copied (m := ready)
    (s := bank survey (Pair.setup [] [] [] [.bit true]) (stream (prior++[next])).reverse)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (_|(p|u)) h
      · rfl
      · cases p <;> first | rfl | cases h
      · cases u; cases h)
  exact packed.seq stored

theorem materialized (rs : List Record) (limit : ℕ) (positive : 0 < limit) (count : rs.length.size ≤ limit)
    (bounds : ∀ r ∈ rs, TreeIO.width (frame r) ≤ limit ∧ Survey.wr (ExpandedLedgerSurveyCm.row r) ≤ limit ∧
      ExpandedLedgerSurveyCm.cost r ≤ limit) (pair : Store Pair.Port Cell) :
    let w := MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows rs)
    let es := Emit.pairs (ExpandedLedgerSurveyCm.rows rs) 0
    materialize.Exec (bank (ExpandedLedgerSurveyCm.bank (TreeIO.tape (Survey.state .nil 0 0))
      (MaterializedRecordEncoder.bank [] [] [] [])) pair (stream rs).reverse)
      (bank (ExpandedLedgerSurveyCm.bank (TreeIO.tape (ExpandedLedgerSurveyCm.info rs).h)
        (MaterializedRecordEncoder.bank (TreeIO.tape (num w)) (SparseRecordEncoder.forward w es)
          (SparseRecordEncoder.backward w es) (Compact.bin (Rank.order es).length))) pair [])
      ((stream rs).length+1+1+ExpandedLedgerSurveyCm.price rs limit) := by
  intro w es
  let source := ExpandedLedgerSurveyCm.bank (TreeIO.tape (Survey.state .nil 0 0))
    (MaterializedRecordEncoder.bank [] [] [] [])
  let forward := ExpandedLedgerSurveyCm.bank (TreeIO.tape (Survey.state .nil 0 0))
    (MaterializedRecordEncoder.bank [] (stream rs) [] [])
  let out := ExpandedLedgerSurveyCm.bank (TreeIO.tape (ExpandedLedgerSurveyCm.info rs).h)
    (MaterializedRecordEncoder.bank (TreeIO.tape (num w)) (SparseRecordEncoder.forward w es)
      (SparseRecordEncoder.backward w es) (Compact.bin (Rank.order es).length))
  have oriented := orientLink.subrun (PrivateRowChronologyCm.flush_exec (stream rs) [])
    (m := bank source pair (stream rs).reverse) (s := bank forward pair [])
    (by intro i; cases i <;> rfl)
    (by intro i; cases i; rfl; change stream rs ++ [] = stream rs; exact List.append_nil _)
    (by
      rintro (((_|p)|_)|(_|u)) h
      · rfl
      · cases p <;> first | rfl | cases h
      · rfl
      · rfl
      · cases u
        cases h)
  have matrix := surveyLink.subrun (ExpandedLedgerSurveyCm.physical rs limit positive count bounds)
    (m := bank forward pair []) (s := bank out pair [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|(_|_)) h <;> first | rfl | cases h)
  exact oriented.seq matrix

end ExpandedSignedLedgerAppendCm

#print axioms ExpandedSignedLedgerAppendCm.appended
#print axioms ExpandedSignedLedgerAppendCm.materialized
