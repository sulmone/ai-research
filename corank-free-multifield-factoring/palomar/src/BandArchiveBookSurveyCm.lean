/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandArchiveCharacterParityCm
public import BandArchiveParityBatchCm
public import PrivateParityColumnCm
public import Batteries.Tactic.OpenPrivate
import all BandArchiveParityBatchCm

public section

/-! Feed archive rows with actual compact-book probe values into
Brown's numbered Survey. The supplied provenance chooses the reserved
private flag independently of the source/bulk factor convention. -/
noncomputable section
namespace BandArchiveBookSurveyCm

open BitTape BitTape.Packing BitXCode BitYCost
open TreeIO (tape)

inductive Origin where
  | stageOnePrivate | stageOnePublic | cascadeSource | cascadeBulk | terminal
  deriving DecidableEq

@[expose] def Origin.code : Origin → ℕ
  | .stageOnePrivate => 0
  | .stageOnePublic => 1
  | .cascadeSource => 2
  | .cascadeBulk => 3
  | .terminal => 4

@[expose] def Origin.isPrivate : Origin → Bool
  | .stageOnePrivate => true
  | _ => false

structure Request where
  candidate : BandArchiveCharacterParityCm.Request
  origin : Origin
  stageOnePrivate : Bool
  originReceipt : stageOnePrivate = origin.isPrivate

@[expose] def metadata (r : Request) : T := .pair (num r.origin.code) (.bit r.stageOnePrivate)

@[expose] noncomputable def book (r : Request) : T :=
  Wave3GCompactProbeBook.packed r.candidate.fields r.candidate.probes

@[expose] noncomputable def input (r : Request) : T :=
  .pair (metadata r) (.pair r.candidate.archive.tree (num r.candidate.count))

theorem private_flag (r : Request) : r.stageOnePrivate = true ↔ r.origin = .stageOnePrivate := by
  rw [r.originReceipt]
  cases r.origin <;> decide

theorem public_origins (r : Request)
    (h : r.origin = .stageOnePublic ∨ r.origin = .cascadeSource ∨
      r.origin = .cascadeBulk ∨ r.origin = .terminal) :
    r.stageOnePrivate = false := by
  rw [r.originReceipt]
  rcases h with h | h | h | h <;> rw [h] <;> rfl

@[expose] noncomputable def unshifted (r : Request) := BandArchiveCharacterParityCm.row r.candidate

@[expose] noncomputable def row (r : Request) := PrivateParityColumnCm.tags r.stageOnePrivate (unshifted r)

@[expose] noncomputable def rows (rs : List Request) := rs.map row

private theorem code_shape (xs : List ℕ) :
    PrivateParityColumnCm.row xs = BitYPrivate.listTree num xs := by
  induction xs with
  | nil => rfl
  | cons x xs h =>
    change (.pair (num x) (PrivateParityColumnCm.row xs) : T) =
      .pair (num x) (BitYPrivate.listTree num xs)
    rw [h]

private theorem unshifted_sorted (r : Request) : (unshifted r).Pairwise (· < ·) :=
  BandArchiveRationalParityCm.sorted
    (BandArchiveIdealParityCm.prepared (BandArchiveCharacterParityCm.prepared r.candidate))

theorem row_sorted (r : Request) : (row r).Pairwise (· < ·) :=
  PrivateParityColumnCm.sorted r.stageOnePrivate (unshifted_sorted r)

theorem reserved (r : Request) : 0 ∈ row r ↔ r.origin = .stageOnePrivate := by
  rw [row, PrivateParityColumnCm.private_entry, private_flag]

private noncomputable def evaluate : T :=
  let data := T.arg.snd.snd
  .app (.literal (.pair BandArchiveCharacterParityCm.treeProgram .nil))
    (.mk data.fst (.mk T.arg.fst data.snd))

private noncomputable def body : T :=
  .fst (.app (.literal PrivateParityColumnCm.program) (.mk T.arg.snd.fst.snd evaluate))

noncomputable def project : T := .pair body .nil

@[expose] noncomputable def localFee (r : Request) :=
  BandArchiveCharacterParityCm.visits r.candidate + PrivateParityColumnCm.fee (unshifted r) + 65

/-- Produce one encoded row from the actual compact book. The private
column is enabled only by the explicit metadata flag. -/
theorem project_run (r : Request) :
    Call project (.pair (book r) (input r)) (BitYPrivate.listTree num (row r)) (localFee r) := by
  apply Call.body
  let env := TreeIO.frame body (.pair (book r) (input r)) .nil
  have a : Within .arg env (.pair (book r) (input r)) 2 := Within.arg
  have untagged := BandArchiveCharacterParityCm.counted r.candidate
    (.pair BandArchiveCharacterParityCm.treeProgram .nil)
  rw [← code_shape] at untagged
  have bind := a.right.right.left.mk (a.left.mk a.right.right.right)
  have value := Within.app Within.literal bind untagged
  have flag : Within T.arg.snd.fst.snd env (.bit r.stageOnePrivate) 5 := a.right.left.right
  have tagged := (PrivateParityColumnCm.counted r.stageOnePrivate (unshifted r)).run
    Within.literal (flag.mk value)
  have read := tagged.left
  rw [code_shape] at read
  exact read.mono (by unfold localFee; omega)

theorem rows_sorted (rs : List Request) : ∀ x ∈ rows rs, x.Pairwise (· < ·) := by
  intro x present
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp present
  exact row_sorted r

@[expose] noncomputable def info (residentBook : T) (rs : List Request) : Survey.Before.Info :=
  ⟨rs.length, Survey.largest (rows rs), residentBook⟩

noncomputable def survey := Wire.walk (Survey.solver project).code

theorem survey_exec (residentBook : T) (rs : List Request) (limit : ℕ)
    (context : TreeIO.width residentBook ≤ limit) (count : rs.length.size ≤ limit)
    (sameBook : ∀ r ∈ rs, book r = residentBook)
    (localFits : ∀ r ∈ rs, TreeIO.width (input r) ≤ limit ∧
      Survey.wr (row r) ≤ limit ∧ localFee r ≤ limit) :
    survey.Exec (Once.bank (tape (Survey.state residentBook 0 0)) (batch input rs))
      (Once.bank (tape (info residentBook rs).h) (Survey.records (rows rs) 0))
      (Walk.price (Survey.solver project).code ((Survey.solver project).fee (Survey.cap limit)) rs.length) := by
  have mounted := Survey.run (p := project) (i := 0) (d := 0) input row rs context
    (by simpa only [Nat.zero_add] using count) (Nat.zero_le _) (fun r h => by
      have call := project_run r
      rw [sameBook r h] at call
      exact ⟨(localFits r h).1, (localFits r h).2.1, localFee r, (localFits r h).2.2, call⟩)
  rw [Nat.zero_add, Nat.zero_max] at mounted
  exact Wire.walk_run mounted

open private surveyLink widthLink zerosLink encoderLink from BandArchiveParityBatchCm

abbrev Tape := BandArchiveParityBatchCm.Tape
abbrev bank := BandArchiveParityBatchCm.bank

noncomputable def block :=
  (((surveyLink.subcall survey).seq (widthLink.subcall (Survey.Before.block false))).seq
    (zerosLink.subcall (Survey.Before.block true))).seq
      (encoderLink.subcall MaterializedRecordEncoder.block)

noncomputable def price (residentBook : T) (rs : List Request) (limit : ℕ) :=
  Walk.price (Survey.solver project).code ((Survey.solver project).fee (Survey.cap limit)) rs.length +
    1 + Survey.Before.cost false (info residentBook rs).size + 1 + Survey.Before.cost true (info residentBook rs).size + 1 +
    MaterializedRecordEncoder.price (rows rs)

/-- The numbered book-backed rows feed both actual sparse orientations.
The reserved column and common shifted addresses use the same dictionary. -/
theorem physical (residentBook : T) (rs : List Request) (limit : ℕ)
    (context : TreeIO.width residentBook ≤ limit) (count : rs.length.size ≤ limit)
    (sameBook : ∀ r ∈ rs, book r = residentBook)
    (localFits : ∀ r ∈ rs, TreeIO.width (input r) ≤ limit ∧
      Survey.wr (row r) ≤ limit ∧ localFee r ≤ limit) :
    let w := MaterializedRecordEncoder.width (rows rs)
    let es := Emit.pairs (rows rs) 0
    block.Exec
      (bank (tape (Survey.state residentBook 0 0)) (MaterializedRecordEncoder.bank [] (batch input rs) [] []))
      (bank (tape (info residentBook rs).h)
        (MaterializedRecordEncoder.bank (tape (num w)) (SparseRecordEncoder.forward w es)
          (SparseRecordEncoder.backward w es) (Compact.bin (Rank.order es).length)))
      (price residentBook rs limit) := by
  intro w es
  let h := tape (info residentBook rs).h
  let tagged := Survey.records (rows rs) 0
  let header := tape (num w)
  let start := bank (tape (Survey.state residentBook 0 0))
    (MaterializedRecordEncoder.bank [] (batch input rs) [] [])
  let measured := bank h (MaterializedRecordEncoder.bank [] tagged [] [])
  let sized := bank h (MaterializedRecordEncoder.bank header tagged [] [])
  let zeroed := bank h (MaterializedRecordEncoder.bank header tagged [] (Rank.zeros w))
  let finished := bank h (MaterializedRecordEncoder.bank header (SparseRecordEncoder.forward w es)
    (SparseRecordEncoder.backward w es) (Compact.bin (Rank.order es).length))
  have sameWidth : (info residentBook rs).u = w := by
    change Emit.space rs.length (Survey.largest (rows rs)) =
      Emit.space (rows rs).length (Survey.largest (rows rs))
    exact congrArg (fun n => Emit.space n (Survey.largest (rows rs))) (List.length_map _).symm
  have surveyRun := surveyLink.subrun (survey_exec residentBook rs limit context count sameBook localFits)
    (m := start) (s := measured) (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((_ | p) | _) e
      · rfl
      · cases p <;> first | rfl | cases e
      · cases e)
  have widthRun : (Survey.Before.block false).Exec (Once.bank h []) (Once.bank h header)
      (Survey.Before.cost false (info residentBook rs).size) := by
    simpa only [h, header, Survey.Before.out, Bool.false_eq_true, ite_false, sameWidth] using
      Survey.Before.exec false (info residentBook rs) le_rfl
  have a := widthLink.subrun widthRun (m := measured) (s := sized)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((_ | _) | _) e <;> first | rfl | cases e)
  have zerosRun : (Survey.Before.block true).Exec (Once.bank h []) (Once.bank h (Rank.zeros w))
      (Survey.Before.cost true (info residentBook rs).size) := by
    simpa only [h, Survey.Before.out, ite_true, sameWidth] using
      Survey.Before.exec true (info residentBook rs) le_rfl
  have b := zerosLink.subrun zerosRun (m := sized) (s := zeroed)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((_ | p) | _) e
      · rfl
      · cases p <;> first | rfl | cases e
      · cases e)
  have c := encoderLink.subrun (MaterializedRecordEncoder.encode_records (rows rs) (rows_sorted rs))
    (m := zeroed) (s := finished) (fun _ => rfl) (fun _ => rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  exact ((surveyRun.seq a).seq b).seq c

end BandArchiveBookSurveyCm

#print axioms BandArchiveBookSurveyCm.private_flag
#print axioms BandArchiveBookSurveyCm.project_run
#print axioms BandArchiveBookSurveyCm.survey_exec
#print axioms BandArchiveBookSurveyCm.physical
