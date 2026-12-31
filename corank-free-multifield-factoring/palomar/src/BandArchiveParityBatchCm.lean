/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandArchiveIdealParityCm
public import MaterializedRecordEncoder
public import BitTapePackBefore
import all BitTapePackBefore

public section

/-! Mount the counted row program on the existing numbered Survey
and sparse encoder. The archive order determines both orientations. -/
noncomputable section
namespace BandArchiveParityBatchCm

open BitTape BitTape.Packing BitXCode BitYCost
open TreeIO (tape)
open BandArchiveIdealParityCm (Request)
open BandArchiveRationalParityCm (codes)

@[expose] noncomputable def project : T :=
  .pair (.app (.literal (.pair BandArchiveIdealParityCm.treeProgram .nil)) T.arg.snd) .nil

@[expose] noncomputable def row (r : Request) := codes (BandArchiveIdealParityCm.prepared r)
@[expose] noncomputable def rows (rs : List Request) := rs.map row

@[expose] def localFee (r : Request) := BandArchiveIdealParityCm.visits r + 5

theorem project_run (r : Request) :
    Call project (.pair .nil (BandArchiveIdealParityCm.input r))
      (BitYPrivate.listTree num (row r)) (localFee r) := by
  apply Call.body
  exact (Within.app Within.literal Within.arg.right
    (BandArchiveIdealParityCm.counted r (.pair BandArchiveIdealParityCm.treeProgram .nil))).mono
      (by unfold localFee; omega)

theorem rows_sorted (rs : List Request) : ∀ x ∈ rows rs, x.Pairwise (· < ·) := by
  intro x present
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp present
  exact BandArchiveRationalParityCm.sorted _

@[expose] noncomputable def info (rs : List Request) : Survey.Before.Info :=
  ⟨rs.length, Survey.largest (rows rs), .nil⟩

@[expose] noncomputable def survey := Wire.walk (Survey.solver project).code

theorem survey_exec (rs : List Request) (limit : ℕ) (context : 1 ≤ limit)
    (count : rs.length.size ≤ limit)
    (localFits : ∀ r ∈ rs, TreeIO.width (BandArchiveIdealParityCm.input r) ≤ limit ∧
      Survey.wr (row r) ≤ limit ∧ localFee r ≤ limit) :
    survey.Exec
      (Once.bank (tape (Survey.state .nil 0 0)) (batch BandArchiveIdealParityCm.input rs))
      (Once.bank (tape (info rs).h) (Survey.records (rows rs) 0))
      (Walk.price (Survey.solver project).code ((Survey.solver project).fee (Survey.cap limit)) rs.length) := by
  have mounted := Survey.run (p := project) (i := 0) (d := 0)
    BandArchiveIdealParityCm.input row rs context (by simpa only [Nat.zero_add] using count)
    (Nat.zero_le _) (fun r h =>
      ⟨(localFits r h).1, (localFits r h).2.1, localFee r, (localFits r h).2.2, project_run r⟩)
  rw [Nat.zero_add, Nat.zero_max] at mounted
  exact Wire.walk_run mounted

abbrev Tape := MaterializedRecordEncoder.Tape ⊕ Unit

@[expose] def bank (surveyState : List Cell) (solver : Store MaterializedRecordEncoder.Tape Cell) :
    Store Tape Cell := Sum.elim solver (fun _ => surveyState)

private def surveyLink : Link Once.Port Tape where
  toSlot | .x => some (.inr ()) | .out => some (.inl (some .forward))
  fromSlot | .inr _ => some .x | .inl (some .forward) => some .out | _ => none
  forward := by intro i p h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((_ | p) | _) i h
    · cases h
    · cases p <;> cases h; rfl
    · cases h; rfl

private def widthLink : Link Once.Port Tape where
  toSlot | .x => some (.inr ()) | .out => some (.inl none)
  fromSlot | .inr _ => some .x | .inl none => some .out | _ => none
  forward := by intro i p h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((_ | _) | _) i h
    · cases h; rfl
    · cases h
    · cases h; rfl

private def zerosLink : Link Once.Port Tape where
  toSlot | .x => some (.inr ()) | .out => some (.inl (some .count))
  fromSlot | .inr _ => some .x | .inl (some .count) => some .out | _ => none
  forward := by intro i p h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((_ | p) | _) i h
    · cases h
    · cases p <;> cases h; rfl
    · cases h; rfl

private def encoderLink : Link MaterializedRecordEncoder.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i p h; cases h; rfl
  backward := by
    rintro (p | _) i h
    · cases h; rfl
    · cases h

noncomputable def block :=
  (((surveyLink.subcall survey).seq (widthLink.subcall (Survey.Before.block false))).seq
    (zerosLink.subcall (Survey.Before.block true))).seq
      (encoderLink.subcall MaterializedRecordEncoder.block)

@[expose] noncomputable def price (rs : List Request) (limit : ℕ) :=
  Walk.price (Survey.solver project).code ((Survey.solver project).fee (Survey.cap limit)) rs.length +
    1 + Survey.Before.cost false (info rs).size + 1 + Survey.Before.cost true (info rs).size + 1 +
    MaterializedRecordEncoder.price (rows rs)

/-- Number the exact archive rows and build the forward/backward
solver inputs with a single common column namespace. -/
theorem physical (rs : List Request) (limit : ℕ) (context : 1 ≤ limit) (count : rs.length.size ≤ limit)
    (localFits : ∀ r ∈ rs, TreeIO.width (BandArchiveIdealParityCm.input r) ≤ limit ∧
      Survey.wr (row r) ≤ limit ∧ localFee r ≤ limit) :
    let w := MaterializedRecordEncoder.width (rows rs)
    let es := Emit.pairs (rows rs) 0
    block.Exec
      (bank (tape (Survey.state .nil 0 0))
        (MaterializedRecordEncoder.bank [] (batch BandArchiveIdealParityCm.input rs) [] []))
      (bank (tape (info rs).h)
        (MaterializedRecordEncoder.bank (tape (num w)) (SparseRecordEncoder.forward w es)
          (SparseRecordEncoder.backward w es) (Compact.bin (Rank.order es).length)))
      (price rs limit) := by
  intro w es
  let h := tape (info rs).h
  let tagged := Survey.records (rows rs) 0
  let header := tape (num w)
  let start := bank (tape (Survey.state .nil 0 0))
    (MaterializedRecordEncoder.bank [] (batch BandArchiveIdealParityCm.input rs) [] [])
  let measured := bank h (MaterializedRecordEncoder.bank [] tagged [] [])
  let sized := bank h (MaterializedRecordEncoder.bank header tagged [] [])
  let zeroed := bank h (MaterializedRecordEncoder.bank header tagged [] (Rank.zeros w))
  let finished := bank h (MaterializedRecordEncoder.bank header (SparseRecordEncoder.forward w es)
    (SparseRecordEncoder.backward w es) (Compact.bin (Rank.order es).length))
  have sameWidth : (info rs).u = w := by
    change Emit.space rs.length (Survey.largest (rows rs)) =
      Emit.space (rows rs).length (Survey.largest (rows rs))
    exact congrArg (fun n => Emit.space n (Survey.largest (rows rs))) (List.length_map _).symm
  have surveyRun := surveyLink.subrun (survey_exec rs limit context count localFits)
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
  have c := encoderLink.subrun (MaterializedRecordEncoder.encode_records (rows rs) (rows_sorted rs))
    (m := zeroed) (s := finished) (fun _ => rfl) (fun _ => rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  exact ((surveyRun.seq a).seq b).seq c

end BandArchiveParityBatchCm

#print axioms BandArchiveParityBatchCm.physical
