/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedPrivateSurveyCm
public import PreparedPrefixSolverCm

public section

/-! The book-backed parity writer and private-prefix solver share
the physical sparse orientations. No second row encoding is needed. -/
noncomputable section
namespace CorrectedPrefixSolveCm

open BitTape BitXCode BitTape.PreHit.Main
open BitTape.Packing
open BitSparseCost (canonical front)
open SparseSolverField (width)
open CorrectedPrivateSurveyCm (Record rows cost info input row)

set_option maxRecDepth 36000
set_option maxHeartbeats 4600000

abbrev Tape := (BandArchiveParityBatchCm.Tape ⊕ Pipeline.Stack) ⊕ Bool

@[expose] def bank (archive : Store BandArchiveParityBatchCm.Tape Cell) (trial : Store Pipeline.Stack Cell)
    (retained ledger : List Cell) : Store Tape Cell
  | .inl (.inl i) => archive i
  | .inl (.inr i) => trial i
  | .inr false => retained
  | .inr true => ledger

private def archives : Link BandArchiveParityBatchCm.Tape Tape where
  toSlot i := some (.inl (.inl i))
  fromSlot | .inl (.inl i) => some i | _ => none
  forward := by intro i port eq; cases eq; rfl
  backward := by rintro ((_ | _) | _) i eq <;> cases eq; rfl

private def solver : Link PrivatePrefixSparseCm.Tape Tape where
  toSlot
    | none => some (.inr false)
    | some (.inl none) => some (.inr true)
    | some (.inl (some i)) => some (.inl (.inl (.inl i)))
    | some (.inr i) => some (.inl (.inr i))
  fromSlot
    | .inr false => some none
    | .inr true => some (some (.inl none))
    | .inl (.inl (.inl i)) => some (some (.inl (some i)))
    | .inl (.inr i) => some (some (.inr i))
    | _ => none
  forward := by rintro (_ | ((_ | _) | _)) i h <;> cases h <;> rfl
  backward := by
    rintro (((_ | _) | _) | b) i h
    · cases h; rfl
    · cases h
    · cases h; rfl
    · cases b <;> cases h <;> rfl

def block :=
  (archives.subcall CorrectedPrivateSurveyCm.block).draw.seq
    (solver.drawSub PreparedPrefixSolverCm.block)


@[expose] def answer : Tape := .inl (.inr (.inl (.inr .ans)))
@[expose] def status : Tape := .inl (.inr (.inl (.inr .status)))

theorem run (rs : List Record) (limit retained : ℕ)
    (positive : 0 < retained) (fit : retained ≤ (rows rs).length)
    (context : 0 < limit) (count : rs.length.size ≤ limit)
    (localFits : ∀ req ∈ rs, TreeIO.width (input req) ≤ limit ∧
      Survey.wr (row req) ≤ limit ∧ cost req ≤ limit)
    (stream : Stream) (cursor : ℕ) :
    let table := rows rs
    let w := MaterializedRecordEncoder.width table
    let n := Fintype.card (Fin table.length)
    let cols := Fintype.card (Fin (LatePublicSparseErasure.keys id table).length)
    let before := CorrectedPrivateSurveyCm.bank (TreeIO.tape (Survey.state .nil 0 0))
      (MaterializedRecordEncoder.bank [] (Packing.batch input rs) [] [])
    let t := Packet.sample retained.log2 n cols (width n) stream cursor
    let P := LedgerWiedemannCm.rowPattern table (CorrectedPrivateSurveyCm.sortedRows rs)
    let mark := PrivatePrefixSparseCm.mark P positive fit t.1
    let seed := AutoField.seed mark
    let coins := Law.seeds seed P ((),t.2)
    let ans := (canonical seed P mark coins).reply
    ∃ after work,
      block.Exec (bank before (Mark.raw n cols w 0 [])
        (Compact.bin retained) []) after (LiteralSparsePacket.write t) work ∧
      Draw.Covers stream cursor (LiteralSparsePacket.write t) ∧
      after answer = Validate.binary w ans ∧
      after status = [.bit ans.isSome] := by
  intro table w n cols before t P mark seed coins ans
  let es := Emit.pairs table 0
  let ready := MaterializedRecordEncoder.bank (TreeIO.tape (num w))
    (SparseRecordEncoder.forward w es) (SparseRecordEncoder.backward w es)
    (Compact.bin (Rank.order es).length)
  let encoded := CorrectedPrivateSurveyCm.bank (TreeIO.tape (info rs).h) ready
  let old := Mark.raw n cols w 0 []
  let new := Pipeline.after seed P mark coins w
  have hm : Fintype.card (Fin table.length) ≤ 2^w := by simpa using (LedgerWiedemannCm.rowPattern_fit table).1
  have hn : Fintype.card (Fin (LatePublicSparseErasure.keys id table).length) ≤ 2^w := by
    simpa using (LedgerWiedemannCm.rowPattern_fit table).2
  have ⟨solved, cover⟩ := PreparedPrefixSolverCm.run P positive fit table
    (LedgerWiedemannCm.rowPattern_edges table (CorrectedPrivateSurveyCm.sortedRows rs)) hm hn stream cursor
  have read := archives.subrun (CorrectedPrivateSurveyCm.physical rs limit context count localFits)
    (m := bank before old (Compact.bin retained) [])
    (s := bank encoded old (Compact.bin retained) [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((_ | _) | b) h
      · cases h
      · rfl
      · cases b <;> rfl)
  have run := solver.drawRun solved
    (m := bank encoded old (Compact.bin retained) [])
    (s := bank encoded new [] [])
    (by rintro (_ | ((_ | _) | _)) <;> rfl)
    (by rintro (_ | ((_ | _) | _)) <;> rfl)
    (by
      rintro (((i | judge) | j) | b) off
      · cases off
      · cases judge; rfl
      · cases off
      · cases b <;> cases off)
  have joined := read.draw.seq run
  rw [List.nil_append] at joined
  exact ⟨_, _, joined, cover, rfl, rfl⟩

end CorrectedPrefixSolveCm

#print axioms CorrectedPrefixSolveCm.run
