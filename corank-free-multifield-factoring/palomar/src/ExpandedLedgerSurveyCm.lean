/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExpandedRelationParityCm
public import Batteries.Tactic.OpenPrivate
public import BandArchiveParityBatchCm
import all BandArchiveParityBatchCm

public section

/-! Number and materialize the actual expanded relation rows. The
sparse orientations use the same dense dictionary as recovery. -/
noncomputable section
namespace ExpandedLedgerSurveyCm

open BitTape BitTape.Packing BitXCode BitYCost
open TreeIO (tape)
open BitYPrivate (listTree)
open ExpandedRelationParityCm (codes)

set_option maxRecDepth 35000
set_option maxHeartbeats 4400000

structure Record where
  expanded : ExpandedRelationParityCm.Row
  bound : ℕ
  fit : ∀ e ∈ expanded.terms, e.1.size ≤ bound

@[expose] def frame (r : Record) := ExpandedRelationParityCm.input r.expanded
@[expose] def row (r : Record) := codes r.expanded
@[expose] def rows (rs : List Record) := rs.map row

theorem sortedRows (rs : List Record) : ∀ row ∈ rows rs, row.Pairwise (· < ·) := by
  intro values present
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp present
  exact ExpandedRelationParityCm.sorted r.expanded

private def body : T := .app (.literal ExpandedRelationParityCm.program) T.arg.snd
def program : T := .pair body .nil
def cost (r : Record) := ExpandedRelationParityCm.price r.expanded r.bound + 5

theorem projects (r : Record) :
    Call program (.pair .nil (frame r)) (listTree num (row r)) (cost r) := by
  apply Call.body
  exact ((ExpandedRelationParityCm.counted r.expanded r.bound r.fit).run
    Within.literal Within.arg.right).mono (by unfold cost; omega)

@[expose] def info (rs : List Record) : Survey.Before.Info :=
  ⟨rs.length, Survey.largest (rows rs), .nil⟩

def survey := Wire.walk (Survey.solver program).code

theorem survey_exec (rs : List Record) (limit : ℕ)
    (positive : 0 < limit) (count : rs.length.size ≤ limit)
    (fits : ∀ r ∈ rs, TreeIO.width (frame r) ≤ limit ∧ Survey.wr (row r) ≤ limit ∧ cost r ≤ limit) :
    survey.Exec (Once.bank (tape (Survey.state .nil 0 0)) (batch frame rs))
      (Once.bank (tape (info rs).h) (Survey.records (rows rs) 0))
      (Walk.price (Survey.solver program).code ((Survey.solver program).fee (Survey.cap limit)) rs.length) := by
  have numbered := Survey.run (p := program) (ctx := .nil) (M := limit) (i := 0) (d := 0) frame row rs (show 1 ≤ limit from positive)
    (by simpa only [Nat.zero_add] using count) (Nat.zero_le _) (fun r h => by
      obtain ⟨size, width, work⟩ := fits r h
      exact ⟨size, width, cost r, work, projects r⟩)
  rw [Nat.zero_add, Nat.zero_max] at numbered
  exact Wire.walk_run numbered

open private surveyLink widthLink zerosLink encoderLink from BandArchiveParityBatchCm

abbrev Tape := BandArchiveParityBatchCm.Tape
abbrev bank := BandArchiveParityBatchCm.bank

noncomputable def block :=
  (((surveyLink.subcall survey).seq (widthLink.subcall (Survey.Before.block false))).seq
    (zerosLink.subcall (Survey.Before.block true))).seq
      (encoderLink.subcall MaterializedRecordEncoder.block)

noncomputable def price (rs : List Record) (limit : ℕ) :=
  Walk.price (Survey.solver program).code ((Survey.solver program).fee (Survey.cap limit)) rs.length +
    1 + Survey.Before.cost false (info rs).size + 1 + Survey.Before.cost true (info rs).size + 1 +
    MaterializedRecordEncoder.price (rows rs)

/-- The numbered book-backed rows feed both actual sparse orientations.
The reserved column and common shifted addresses use the same dictionary. -/
theorem physical (rs : List Record) (limit : ℕ)
    (positive : 0 < limit) (count : rs.length.size ≤ limit)
    (localFits : ∀ req ∈ rs, TreeIO.width (frame req) ≤ limit ∧
      Survey.wr (row req) ≤ limit ∧ cost req ≤ limit) :
    let w := MaterializedRecordEncoder.width (rows rs)
    let es := Emit.pairs (rows rs) 0
    block.Exec
      (bank (tape (Survey.state .nil 0 0)) (MaterializedRecordEncoder.bank [] (batch frame rs) [] []))
      (bank (tape (info rs).h)
        (MaterializedRecordEncoder.bank (tape (num w)) (SparseRecordEncoder.forward w es)
          (SparseRecordEncoder.backward w es) (Compact.bin (Rank.order es).length)))
      (price rs limit) := by
  intro w es
  let h := tape (info rs).h
  let tagged := Survey.records (rows rs) 0
  let header := tape (num w)
  let start := bank (tape (Survey.state .nil 0 0))
    (MaterializedRecordEncoder.bank [] (batch frame rs) [] [])
  let measured := bank h (MaterializedRecordEncoder.bank [] tagged [] [])
  let sized := bank h (MaterializedRecordEncoder.bank header tagged [] [])
  let zeroed := bank h (MaterializedRecordEncoder.bank header tagged [] (Rank.zeros w))
  let finished := bank h (MaterializedRecordEncoder.bank header (SparseRecordEncoder.forward w es)
    (SparseRecordEncoder.backward w es) (Compact.bin (Rank.order es).length))
  have sameWidth : (info rs).u = w := by
    change Emit.space rs.length (Survey.largest (rows rs)) =
      Emit.space (rows rs).length (Survey.largest (rows rs))
    exact congrArg (fun n => Emit.space n (Survey.largest (rows rs))) (List.length_map _).symm
  have surveyRun := surveyLink.subrun (survey_exec rs limit positive count localFits)
    (m := start) (s := measured) (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((_ | p) | _) e
      · rfl
      · cases p <;> first | rfl | cases e
      · cases e)
  have widthRun : (Survey.Before.block false).Exec (Once.bank h []) (Once.bank h header)
      (Survey.Before.cost false (info rs).size) := by
    simpa only [h, header, Survey.Before.out, Bool.false_eq_true, ite_false, sameWidth] using
      Survey.Before.exec false (info rs) le_rfl
  have a := widthLink.subrun widthRun (m := measured) (s := sized)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((_ | _) | _) e <;> first | rfl | cases e)
  have zerosRun : (Survey.Before.block true).Exec (Once.bank h []) (Once.bank h (Rank.zeros w))
      (Survey.Before.cost true (info rs).size) := by
    simpa only [h, Survey.Before.out, ite_true, sameWidth] using
      Survey.Before.exec true (info rs) le_rfl
  have b := zerosLink.subrun zerosRun (m := sized) (s := zeroed)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((_ | p) | _) e
      · rfl
      · cases p <;> first | rfl | cases e
      · cases e)
  have c := encoderLink.subrun (MaterializedRecordEncoder.encode_records (rows rs) (sortedRows rs))
    (m := zeroed) (s := finished) (fun _ => rfl) (fun _ => rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  exact ((surveyRun.seq a).seq b).seq c

end ExpandedLedgerSurveyCm

#print axioms ExpandedLedgerSurveyCm.physical
