/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SparseDimensionMountCm
public import ChronologicalPrivateSlotCm
public import Batteries.Tactic.OpenPrivate
public import CorrectedPrefixSolveCm
import all CorrectedPrefixSolveCm

public section

/-! Feed the actual private prefix and public records into the same
numbered matrix, then use the observed dimensions to launch the solver. -/
noncomputable section
namespace ChronologicalSparseCm

open BitTape BitTape.PreHit.Main BitTape.Packing BitXCode
open SparseSolverField (width)
open BitSparseCost (canonical)
open CorrectedPrivateSurveyCm (Public table rows input row cost info sortedRows)
open private archives solver from CorrectedPrefixSolveCm

set_option maxHeartbeats 6500000
set_option maxRecDepth 38000

abbrev Base := CorrectedPrefixSolveCm.Tape
abbrev Tape := SparseDimensionMountCm.Tape ⊕ Unit

@[expose] def bank (m : Store Base Cell) (scratch privateTape : List Cell) : Store Tape Cell
  | .inl i => SparseDimensionMountCm.bank m scratch i
  | .inr _ => privateTape

private def baseLink : Link Base Tape where
  toSlot i := some (.inl (.inl i))
  fromSlot | .inl (.inl i) => some i | _ => none
  forward := by intro i p h; cases h; rfl
  backward := by rintro ((_ | _) | _) i h <;> cases h; rfl

private def dimensions : Link SparseDimensionMountCm.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i p h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def forward : Base := .inl (.inl (.inl (some .forward)))

private def glue : Link Bool Tape where
  toSlot | false => some (.inr ()) | true => some (.inl (.inl forward))
  fromSlot
    | .inr () => some false
    | .inl (.inl i) => if i = forward then some true else none
    | _ => none
  forward := by intro i p h; cases i <;> cases h <;> simp
  backward := by
    rintro ((i | _) | u) j h
    · by_cases eq : i = forward
      · subst i
        simp at h
        subst j
        rfl
      · simp [eq] at h
    · cases h
    · cases u
      cases h
      rfl

def block :=
  ((((glue.subcall PrivateRowChronologyCm.flush).seq
    (baseLink.subcall (archives.subcall CorrectedPrivateSurveyCm.block))).seq
    (dimensions.subcall SparseDimensionMountCm.block)).draw).seq
    (baseLink.drawSub (solver.drawSub PreparedPrefixSolverCm.block))

@[expose] def inputBase (rs : List CorrectedPrivateSurveyCm.Record) (retained : ℕ) : Store Base Cell :=
  CorrectedPrefixSolveCm.bank
    (CorrectedPrivateSurveyCm.bank (TreeIO.tape (Survey.state .nil 0 0))
      (MaterializedRecordEncoder.bank [] (batch input rs) [] []))
    (Mark.raw 0 0 0 0 []) (Compact.bin retained) []

@[expose] def start (ps : List TenScreenPrivateParityCm.Row) (qs : List Public) :=
  bank (inputBase (qs.map Sum.inr) ps.length) [] (ChronologicalPrivateSlotCm.privateStream ps).reverse

private theorem flush (ps : List TenScreenPrivateParityCm.Row) (qs : List Public) :
    (glue.subcall PrivateRowChronologyCm.flush).Exec (start ps qs)
      (bank (inputBase (table ps qs) ps.length) [] [])
      ((ChronologicalPrivateSlotCm.privateStream ps).length + 1) := by
  have prepared := PrivateRowChronologyCm.flush_exec (ChronologicalPrivateSlotCm.privateStream ps)
    (batch input (qs.map Sum.inr))
  have full : batch input (table ps qs) = ChronologicalPrivateSlotCm.privateStream ps ++ batch input (qs.map Sum.inr) := by
    simp only [table, ChronologicalPrivateSlotCm.privateStream, batch, List.flatMap_append]
  exact glue.subrun prepared (m := start ps qs) (s := bank (inputBase (table ps qs) ps.length) [] [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> first | rfl | exact full.symm)
    (by
      rintro ((i | _) | u) no
      · by_cases h : i = forward
        · subst i
          simp [glue] at no
        · rcases i with (((x | _) | _) | b)
          · cases x with
            | none => rfl
            | some p => cases p <;> first | rfl | exact (h rfl).elim
          · rfl
          · rfl
          · cases b <;> rfl
      · rfl
      · cases u
        cases no)

@[expose] def price (ps : List TenScreenPrivateParityCm.Row) (qs : List Public) (limit : ℕ) :=
  let rs := table ps qs
  let matrix := rows rs
  let w := MaterializedRecordEncoder.width matrix
  let n := Fintype.card (Fin matrix.length)
  let cols := Fintype.card (Fin (LatePublicSparseErasure.keys id matrix).length)
  let es := Emit.pairs matrix 0
  let P := LedgerWiedemannCm.rowPattern matrix (sortedRows rs)
  (ChronologicalPrivateSlotCm.privateStream ps).length + 1 + 1 + CorrectedPrivateSurveyCm.price rs limit +
    1 + SparseDimensionMountCm.price (info rs) cols + 1 +
    (ps.length.size + 1 + 1 + ((Rank.withRank es).length * (7*w+11)+3 + 1 +
      Mark.ticks (Pass.weight (BitSparseCost.front P)) n cols w ps.length.log2))

theorem run (ps : List TenScreenPrivateParityCm.Row) (qs : List Public) (limit : ℕ)
    (positive : 0 < ps.length) (fit : ps.length ≤ (rows (table ps qs)).length)
    (context : 0 < limit) (countFit : (table ps qs).length.size ≤ limit)
    (localFits : ∀ req ∈ table ps qs, TreeIO.width (input req) ≤ limit ∧
      Survey.wr (row req) ≤ limit ∧ cost req ≤ limit)
    (stream : Stream) (cursor : ℕ) :
    let rs := table ps qs
    let matrix := rows rs
    let w := MaterializedRecordEncoder.width matrix
    let n := Fintype.card (Fin matrix.length)
    let cols := Fintype.card (Fin (LatePublicSparseErasure.keys id matrix).length)
    let packet := Packet.sample ps.length.log2 n cols (width n) stream cursor
    let P := LedgerWiedemannCm.rowPattern matrix (sortedRows rs)
    let mark := PrivatePrefixSparseCm.mark P positive fit packet.1
    let seed := AutoField.seed mark
    let vs := Law.seeds seed P ((), packet.2)
    let ans := (canonical seed P mark vs).reply
    ∃ after, block.Exec (start ps qs) after (LiteralSparsePacket.write packet) (price ps qs limit) ∧
      Draw.Covers stream cursor (LiteralSparsePacket.write packet) ∧
      after (.inl (.inl CorrectedPrefixSolveCm.answer)) = Validate.binary w ans ∧
      after (.inl (.inl CorrectedPrefixSolveCm.status)) = [.bit ans.isSome] := by
  intro rs matrix w n cols packet P mark seed vs ans
  let es := Emit.pairs matrix 0
  let a := info rs
  let f := SparseRecordEncoder.forward w es
  let b := SparseRecordEncoder.backward w es
  let enc := SparseDimensionMountCm.archive a cols f b
  let saved := Compact.bin ps.length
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
  have archiveEq : enc = CorrectedPrivateSurveyCm.bank (TreeIO.tape a.h)
      (MaterializedRecordEncoder.bank (TreeIO.tape (num w)) f b (Compact.bin (Rank.order es).length)) := by
    unfold enc SparseDimensionMountCm.archive
    rw [widthEq, colsEq]
  have survey := CorrectedPrivateSurveyCm.physical rs limit context countFit localFits
  have encoded : CorrectedPrivateSurveyCm.block.Exec
      (CorrectedPrivateSurveyCm.bank (TreeIO.tape (Survey.state .nil 0 0))
        (MaterializedRecordEncoder.bank [] (batch input rs) [] [])) enc (CorrectedPrivateSurveyCm.price rs limit) := by
    simpa only [enc, SparseDimensionMountCm.archive, widthEq, colsEq, a, f, b, w, es, matrix] using survey
  have inBase := archives.subrun encoded (m := inputBase rs ps.length) (s := toSolve zero)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((_ | _) | flag) h
      · cases h
      · rfl
      · cases flag <;> rfl)
  have grid := baseLink.subrun inBase
    (m := bank (inputBase rs ps.length) [] []) (s := bank (toSolve zero) [] [])
    (fun _ => rfl) (fun _ => rfl) (by rintro ((_ | _) | _) h <;> first | rfl | cases h)
  have sizes := SparseDimensionMountCm.exec a cols ps.length f b
  have ready : SparseDimensionMountCm.block.Exec
      (SparseDimensionMountCm.bank (toSolve zero) [])
      (SparseDimensionMountCm.bank (toSolve started) (Compact.bin w)) (SparseDimensionMountCm.price a cols) := by
    simpa only [SparseDimensionMountCm.stage, toSolve, rowEq, widthEq, zero, started, enc, saved] using sizes
  have dims := dimensions.subrun ready
    (m := bank (toSolve zero) [] []) (s := bank (toSolve started) (Compact.bin w) [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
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
    (m := bank (toSolve started) (Compact.bin w) [])
    (s := bank (CorrectedPrefixSolveCm.bank enc final [] []) (Compact.bin w) [])
    (fun _ => rfl) (fun _ => rfl) (by rintro ((_ | _) | _) h <;> first | rfl | cases h)
  exact ⟨_, by simpa only [block, List.nil_append, price] using
    (((flush ps qs).seq grid).seq dims).draw.seq work, cover, rfl, rfl⟩

end ChronologicalSparseCm

#print axioms ChronologicalSparseCm.run
