module

public import BandArchiveBookSurveyCm
public import PreparedPrefixSolverCm

public section

/-! The book-backed parity writer and private-prefix solver share
the physical sparse orientations. No second row encoding is needed. -/
noncomputable section
namespace ArchivePrefixSolveCm

open BitTape BitXCode BitTape.PreHit.Main
open BitTape.Packing
open BitSparseCost (front)
open SparseSolverField (width)
open BandArchiveBookSurveyCm (Request rows localFee info input book row)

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
  (archives.subcall BandArchiveBookSurveyCm.block).draw.seq
    (solver.drawSub PreparedPrefixSolverCm.block)


set_option linter.constructorNameAsVariable false in
theorem run (residentBook : T) (rs : List Request) (limit retained : ℕ)
    (positive : 0 < retained) (fit : retained ≤ (rows rs).length)
    (context : TreeIO.width residentBook ≤ limit) (count : rs.length.size ≤ limit)
    (sameBook : ∀ req ∈ rs, book req = residentBook)
    (localFits : ∀ req ∈ rs, TreeIO.width (input req) ≤ limit ∧
      Survey.wr (row req) ≤ limit ∧ localFee req ≤ limit)
    (stream : Stream) (cursor : ℕ) :
    let table := rows rs
    let w := MaterializedRecordEncoder.width table
    let columns := (LatePublicSparseErasure.keys id table).length
    let prepared := Mark.raw (Fintype.card (Fin table.length)) (Fintype.card (Fin columns)) w 0 []
    ∃ final coins work,
      block.Exec (bank (BandArchiveBookSurveyCm.bank (TreeIO.tape (Survey.state residentBook 0 0))
        (MaterializedRecordEncoder.bank [] (Packing.batch input rs) [] []))
        prepared (Compact.bin retained) []) final coins work ∧ Draw.Covers stream cursor coins := by
  intro table w columns trial
  let sorted := BandArchiveBookSurveyCm.rows_sorted rs
  let P := LedgerWiedemannCm.rowPattern table sorted
  have encoding := BandArchiveBookSurveyCm.physical residentBook rs limit context count sameBook localFits
  let es := Emit.pairs table 0
  let ready := MaterializedRecordEncoder.bank (TreeIO.tape (num w))
    (SparseRecordEncoder.forward w es) (SparseRecordEncoder.backward w es)
    (Compact.bin (Rank.order es).length)
  let before := BandArchiveBookSurveyCm.bank (TreeIO.tape (Survey.state residentBook 0 0))
    (MaterializedRecordEncoder.bank [] (Packing.batch input rs) [] [])
  let done := BandArchiveBookSurveyCm.bank (TreeIO.tape (info residentBook rs).h) ready
  have fitRows := LedgerWiedemannCm.rowPattern_fit table
  have hm : Fintype.card (Fin table.length) ≤ 2 ^ w := by simpa using fitRows.1
  have hn : Fintype.card (Fin columns) ≤ 2 ^ w := by simpa using fitRows.2
  have ⟨solved, covered⟩ := PreparedPrefixSolverCm.run P positive fit table
    (LedgerWiedemannCm.rowPattern_edges table sorted) hm hn stream cursor
  let fragment := Packet.sample retained.log2 (Fintype.card (Fin table.length))
    (Fintype.card (Fin columns)) (SparseSolverField.width (Fintype.card (Fin table.length))) stream cursor
  let mark := PrivatePrefixSparseCm.mark P positive fit fragment.1
  let final := Pipeline.after (AutoField.seed mark) P mark
    (Law.seeds (AutoField.seed mark) P ((),fragment.2)) w
  have archiveExec := archives.subrun encoding
    (m := bank before trial (Compact.bin retained) []) (s := bank done trial (Compact.bin retained) [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((_ | _) | b) h
      · cases h
      · rfl
      · cases b <;> rfl)
  have solveExec := solver.drawRun solved
    (m := bank done trial (Compact.bin retained) []) (s := bank done final [] [])
    (by rintro (_ | ((_ | _) | _)) <;> rfl)
    (by rintro (_ | ((_ | _) | _)) <;> rfl)
    (by
      rintro (((i | judge) | j) | b) off
      · cases off
      · cases judge; rfl
      · cases off
      · cases b <;> cases off)
  have chained := archiveExec.draw.seq solveExec
  rw [List.nil_append] at chained
  exact ⟨_, _, _, chained, covered⟩

end ArchivePrefixSolveCm

#print axioms ArchivePrefixSolveCm.run
