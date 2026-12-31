/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenLiveParityCm
public import Wave3GCRTParityRow
public import Wave3GCRTTerminalParity
public import BandArchiveParityBatchCm
public import Batteries.Tactic.OpenPrivate
import all BandArchiveParityBatchCm

public section

/-! The same numbered sparse ledger contains the physical Stage 1
private prefix and the corrected divided-report parity for reached
archive and terminal rows. -/
noncomputable section
namespace CorrectedPrivateSurveyCm

open BitTape BitTape.Packing BitXCode BitYCost
open TreeIO (tape)
open BitYPrivate (listTree)
open Wave3GCRTParityLabels (Column code)

set_option maxRecDepth 35000
set_option maxHeartbeats 4400000

inductive Public where
  | archive (r : Wave3GCRTParityRow.Request) (width : ℕ)
      (fit : ∀ pe ∈ Wave3GCRTParityRow.entries r, (code pe.1).size ≤ width)
  | terminal (r : Wave3GCRTTerminalParity.Request) (width : ℕ)
      (fit : ∀ pe ∈ Wave3GCRTTerminalParity.entries r, (code pe.1).size ≤ width)

abbrev Record := TenScreenPrivateParityCm.Row ⊕ Public

@[expose] def input : Record → T
  | .inl r => .pair (.bit false) (TenScreenPrivateParityCm.result r)
  | .inr (.archive r _ _) => .pair (.bit true) (.pair (.bit false) (Wave3GCRTParityRow.input r))
  | .inr (.terminal r _ _) => .pair (.bit true) (.pair (.bit true) (Wave3GCRTTerminalParity.input r))

@[expose] def publicCodes : Public → List ℕ
  | .archive r _ _ => Wave3GCRTParityRow.codes r
  | .terminal r _ _ => Wave3GCRTTerminalParity.codes r

@[expose] def row : Record → List ℕ
  | .inl r => TenScreenPrivateParityCm.publicRow r.factors
  | .inr r => publicCodes r

@[expose] def before : Record → List ℕ
  | .inl r => TenScreenPrivateParityCm.codes r.factors
  | .inr r => (publicCodes r).map Nat.pred

@[expose] def table (ps : List TenScreenPrivateParityCm.Row) (qs : List Public) :=
  (ps.map Sum.inl ++ qs.map Sum.inr : List Record)

@[expose] def rows (rs : List Record) := rs.map row

private theorem codes_positive (r : Public) {i : ℕ} (present : i ∈ publicCodes r) : 0 < i := by
  cases r <;> obtain ⟨col, _, rfl⟩ := List.mem_map.mp present <;>
    exact Wave3GCRTParityLabels.code_positive col

theorem shape (r : Record) : row r = PrivateParityColumnCm.tags r.isLeft (before r) := by
  cases r with
  | inl r => rfl
  | inr r =>
    change publicCodes r = PrivateParityColumnCm.tags false ((publicCodes r).map Nat.pred)
    simp only [PrivateParityColumnCm.tags, Bool.false_eq_true, ite_false, List.map_map]
    calc
      publicCodes r = (publicCodes r).map id := by simp
      _ = _ := List.map_congr_left (fun _ h => (Nat.succ_pred_eq_of_pos (codes_positive r h)).symm)

private theorem sorted (r : Record) : (row r).Pairwise (· < ·) := by
  rcases r with (p | p)
  · exact PrivateParityColumnCm.sorted true <|
    (BitYFlag.sorted MultiFieldAlignmentCm.Column.code
      (TenScreenPrivateParityCm.entries p.factors)).map _ (fun _ _ h => h)
  cases p with
  | archive r _ _ => exact Wave3GCRTParityRow.sorted r
  | terminal r _ _ => exact (BitYFlag.sorted code (Wave3GCRTTerminalParity.entries r)).map _ (fun _ _ h => h)

theorem sortedRows (rs : List Record) : ∀ xs ∈ rows rs, xs.Pairwise (· < ·) := by
  intro xs present
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp present
  exact sorted r

theorem origin (ps : List TenScreenPrivateParityCm.Row) (qs : List Public)
    (i : Fin (table ps qs).length) :
    ((table ps qs).get i).isLeft = true ↔ i.val < ps.length := by
  have ix : i.val < (ps.map Sum.inl ++ qs.map Sum.inr : List Record).length := i.isLt
  change ((ps.map Sum.inl ++ qs.map Sum.inr : List Record)[i.val]'ix).isLeft = true ↔
    i.val < ps.length
  by_cases present : i.val < ps.length
  · rw [List.getElem_append_left (by simpa only [List.length_map] using present)]
    simp [present]
  · rw [List.getElem_append_right (by simpa only [List.length_map] using Nat.le_of_not_lt present)]
    simp [present]

private def body : T :=
  let payload := T.arg.snd.snd
  let fromArchive := T.app (.literal (.pair Wave3GCRTParityRow.treeProgram .nil)) payload.snd
  let fromTerminal := T.app (.literal (.pair Wave3GCRTTerminalParity.body .nil)) payload.snd
  .branch T.arg.snd.fst payload.snd (.branch payload.fst fromArchive fromTerminal)

def program : T := .pair body .nil

@[expose] def cost : Record → ℕ
  | .inl _ => 25
  | .inr (.archive r w _) => Wave3GCRTParityRow.visits r w + 25
  | .inr (.terminal r w _) => Wave3GCRTTerminalParity.visits r w + 25

private theorem data_eq (l : List Column) :
    BitYSparseMount.data code l = listTree num (l.map code) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    change T.pair (num (code c)) (BitYSparseMount.data code l) =
      T.pair (num (code c)) (listTree num (l.map code))
    rw [ih]

theorem projects (r : Record) :
    Call program (.pair .nil (input r)) (listTree num (row r)) (cost r) := by
  apply Call.body
  let env := TreeIO.frame body (.pair .nil (input r)) .nil
  have x : Within .arg env (.pair .nil (input r)) 2 := Within.arg
  rcases r with (r | r)
  · exact (x.right.left.no x.right.right.right).mono (by change 10 ≤ 25; decide)
  cases r with
  | archive r w fits =>
    have done := Wave3GCRTParityRow.counted r w fits (.pair Wave3GCRTParityRow.treeProgram .nil)
    have call := Within.app Within.literal x.right.right.right done
    exact (x.right.left.yes (x.right.right.left.no call)).mono (by simp only [cost]; omega)
  | terminal r w fits =>
    have done := Wave3GCRTTerminalParity.counted r w fits (.pair Wave3GCRTTerminalParity.body .nil)
    rw [data_eq] at done
    have call := Within.app Within.literal x.right.right.right done
    exact (x.right.left.yes (x.right.right.left.yes call)).mono (by simp only [cost]; omega)

@[expose] def info (rs : List Record) : Survey.Before.Info :=
  ⟨rs.length, Survey.largest (rows rs), .nil⟩

def survey := Wire.walk (Survey.solver program).code

theorem survey_exec (rs : List Record) (limit : ℕ)
    (positive : 0 < limit) (count : rs.length.size ≤ limit)
    (fits : ∀ r ∈ rs, TreeIO.width (input r) ≤ limit ∧ Survey.wr (row r) ≤ limit ∧ cost r ≤ limit) :
    survey.Exec (Once.bank (tape (Survey.state .nil 0 0)) (batch input rs))
      (Once.bank (tape (info rs).h) (Survey.records (rows rs) 0))
      (Walk.price (Survey.solver program).code ((Survey.solver program).fee (Survey.cap limit)) rs.length) := by
  have numbered := Survey.run (p := program) (ctx := .nil) (M := limit) (i := 0) (d := 0) input row rs (show 1 ≤ limit from positive)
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
    (localFits : ∀ req ∈ rs, TreeIO.width (input req) ≤ limit ∧
      Survey.wr (row req) ≤ limit ∧ cost req ≤ limit) :
    let w := MaterializedRecordEncoder.width (rows rs)
    let es := Emit.pairs (rows rs) 0
    block.Exec
      (bank (tape (Survey.state .nil 0 0)) (MaterializedRecordEncoder.bank [] (batch input rs) [] []))
      (bank (tape (info rs).h)
        (MaterializedRecordEncoder.bank (tape (num w)) (SparseRecordEncoder.forward w es)
          (SparseRecordEncoder.backward w es) (Compact.bin (Rank.order es).length)))
      (price rs limit) := by
  intro w es
  let h := tape (info rs).h
  let tagged := Survey.records (rows rs) 0
  let header := tape (num w)
  let start := bank (tape (Survey.state .nil 0 0))
    (MaterializedRecordEncoder.bank [] (batch input rs) [] [])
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

end CorrectedPrivateSurveyCm

#print axioms CorrectedPrivateSurveyCm.shape
#print axioms CorrectedPrivateSurveyCm.origin
#print axioms CorrectedPrivateSurveyCm.survey_exec

#print axioms CorrectedPrivateSurveyCm.physical
