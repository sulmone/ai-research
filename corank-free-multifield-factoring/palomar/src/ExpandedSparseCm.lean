/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExpandedLedgerSurveyCm
public import SparseDimensionMountCm
public import Batteries.Tactic.OpenPrivate
public import CorrectedPrefixSolveCm
import all CorrectedPrefixSolveCm

public section

/-! Read the actual materialized dimensions of the expanded rows and
mark only the retained private prefix. -/
noncomputable section
namespace ExpandedSparseCm

open BitTape BitTape.PreHit.Main BitTape.Packing BitXCode
open SparseSolverField (width)
open BitSparseCost (canonical)
open ExpandedLedgerSurveyCm (Record rows frame row cost info sortedRows)
open private archives solver from CorrectedPrefixSolveCm

set_option maxHeartbeats 6500000
set_option maxRecDepth 38000

abbrev Base := CorrectedPrefixSolveCm.Tape
abbrev Tape := SparseDimensionMountCm.Tape
abbrev bank := SparseDimensionMountCm.bank

private def baseLink : Link Base Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i p h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

def block :=
  ((baseLink.subcall (archives.subcall ExpandedLedgerSurveyCm.block)).seq
    SparseDimensionMountCm.block).draw.seq (baseLink.drawSub (solver.drawSub PreparedPrefixSolverCm.block))

@[expose] def inputBase (rs : List Record) (retained : ℕ) : Store Base Cell :=
  CorrectedPrefixSolveCm.bank
    (ExpandedLedgerSurveyCm.bank (TreeIO.tape (Survey.state .nil 0 0))
      (MaterializedRecordEncoder.bank [] (batch frame rs) [] []))
    (Mark.raw 0 0 0 0 []) (Compact.bin retained) []

@[expose] def start (rs : List Record) (retained : ℕ) := bank (inputBase rs retained) []

@[expose] def price (rs : List Record) (retained : ℕ) (limit : ℕ) :=
  let matrix := rows rs
  let w := MaterializedRecordEncoder.width matrix
  let n := Fintype.card (Fin matrix.length)
  let cols := Fintype.card (Fin (LatePublicSparseErasure.keys id matrix).length)
  let es := Emit.pairs matrix 0
  let P := LedgerWiedemannCm.rowPattern matrix (sortedRows rs)
  ExpandedLedgerSurveyCm.price rs limit + 1 + SparseDimensionMountCm.price (info rs) cols + 1 +
    (retained.size + 1 + 1 + ((Rank.withRank es).length * (7*w+11)+3 + 1 +
      Mark.ticks (Pass.weight (BitSparseCost.front P)) n cols w retained.log2))

theorem run (rs : List Record) (retained : ℕ) (limit : ℕ)
    (positive : 0 < retained) (fit : retained ≤ (rows rs).length)
    (context : 0 < limit) (countFit : rs.length.size ≤ limit)
    (localFits : ∀ req ∈ rs, TreeIO.width (frame req) ≤ limit ∧
      Survey.wr (row req) ≤ limit ∧ cost req ≤ limit)
    (stream : Stream) (cursor : ℕ) :
    let matrix := rows rs
    let w := MaterializedRecordEncoder.width matrix
    let n := Fintype.card (Fin matrix.length)
    let cols := Fintype.card (Fin (LatePublicSparseErasure.keys id matrix).length)
    let packet := Packet.sample retained.log2 n cols (width n) stream cursor
    let P := LedgerWiedemannCm.rowPattern matrix (sortedRows rs)
    let mark := PrivatePrefixSparseCm.mark P positive fit packet.1
    let seed := AutoField.seed mark
    let vs := Law.seeds seed P ((), packet.2)
    let ans := (canonical seed P mark vs).reply
    ∃ after, block.Exec (start rs retained) after (LiteralSparsePacket.write packet) (price rs retained limit) ∧
      Draw.Covers stream cursor (LiteralSparsePacket.write packet) ∧
      after (.inl CorrectedPrefixSolveCm.answer) = Validate.binary w ans ∧
      after (.inl CorrectedPrefixSolveCm.status) = [.bit ans.isSome] := by
  intro matrix w n cols packet P mark seed vs ans
  let es := Emit.pairs matrix 0
  let a := info rs
  let f := SparseRecordEncoder.forward w es
  let b := SparseRecordEncoder.backward w es
  let enc := SparseDimensionMountCm.archive a cols f b
  let saved := Compact.bin retained
  let toSolve := fun m => CorrectedPrefixSolveCm.bank enc m saved []
  let zero := Mark.raw 0 0 0 0 []
  let started := Mark.raw n cols w 0 []
  let final := Pipeline.after seed P mark vs w
  have widthEq : a.u = w := by
    change Emit.space rs.length (Survey.largest matrix) = Emit.space matrix.length (Survey.largest matrix)
    exact congrArg (fun k => Emit.space k (Survey.largest matrix)) (List.length_map _).symm
  have rowEq : a.i = n := by simp [a, info, n, matrix, rows]
  have colsEq : (Rank.order es).length = cols := by
    have dense := Packing.Matrix.index Function.injective_id matrix
    simpa [es, Packing.Matrix.incidences, cols] using congrArg List.length dense
  have archiveEq : enc = ExpandedLedgerSurveyCm.bank (TreeIO.tape a.h)
      (MaterializedRecordEncoder.bank (TreeIO.tape (num w)) f b (Compact.bin (Rank.order es).length)) := by
    unfold enc SparseDimensionMountCm.archive
    rw [widthEq, colsEq]
  have survey := ExpandedLedgerSurveyCm.physical rs limit context countFit localFits
  have encoded : ExpandedLedgerSurveyCm.block.Exec
      (ExpandedLedgerSurveyCm.bank (TreeIO.tape (Survey.state .nil 0 0))
        (MaterializedRecordEncoder.bank [] (batch frame rs) [] [])) enc (ExpandedLedgerSurveyCm.price rs limit) := by
    simpa only [enc, SparseDimensionMountCm.archive, widthEq, colsEq, a, f, b, w, es, matrix] using survey
  have inBase := archives.subrun encoded (m := inputBase rs retained) (s := toSolve zero)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((_ | _) | flag) h
      · cases h
      · rfl
      · cases flag <;> rfl)
  have grid := baseLink.subrun inBase
    (m := bank (inputBase rs retained) []) (s := bank (toSolve zero) [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have sizes := SparseDimensionMountCm.exec a cols retained f b
  have ready : SparseDimensionMountCm.block.Exec
      (SparseDimensionMountCm.bank (toSolve zero) [])
      (SparseDimensionMountCm.bank (toSolve started) (Compact.bin w)) (SparseDimensionMountCm.price a cols) := by
    simpa only [SparseDimensionMountCm.stage, toSolve, rowEq, widthEq, zero, started, enc, saved] using sizes
  have hm : Fintype.card (Fin matrix.length) ≤ 2 ^ w := by simpa using (LedgerWiedemannCm.rowPattern_fit matrix).1
  have hn : Fintype.card (Fin (LatePublicSparseErasure.keys id matrix).length) ≤ 2 ^ w := by
    simpa using (LedgerWiedemannCm.rowPattern_fit matrix).2
  have ⟨solved, cover⟩ := PreparedPrefixSolverCm.run P positive fit matrix
    (LedgerWiedemannCm.rowPattern_edges matrix (sortedRows rs)) hm hn stream cursor
  have backend := solver.drawRun solved
    (m := toSolve started) (s := CorrectedPrefixSolveCm.bank enc final [] [])
    (by intro i; simp only [toSolve, archiveEq]; rcases i with (_ | ((_ | _) | _)) <;> rfl)
    (by intro i; simp only [archiveEq]; rcases i with (_ | ((_ | _) | _)) <;> rfl)
    (by
      rintro (((i | judge) | j) | flag) off
      · cases off
      · cases judge; rfl
      · cases off
      · cases flag <;> cases off)
  have work := baseLink.drawRun backend
    (m := bank (toSolve started) (Compact.bin w))
    (s := bank (CorrectedPrefixSolveCm.bank enc final [] []) (Compact.bin w))
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  exact ⟨_, by simpa only [block, List.nil_append, price, start, packet, matrix, n, cols, P, w, a] using
    (grid.seq ready).draw.seq work, cover, rfl, rfl⟩

end ExpandedSparseCm

#print axioms ExpandedSparseCm.run
