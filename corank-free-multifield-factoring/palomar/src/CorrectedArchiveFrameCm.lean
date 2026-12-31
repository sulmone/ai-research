/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedPrivateSurveyCm
public import BandArchiveCharacterParityCm
public import Batteries.Tactic.OpenPrivate
public import BandArchiveIdealParityCm
import all BandArchiveIdealParityCm

public section

/-! Convert one reached divided archive and its actual compact probe
book to the public archive frame read by the corrected Survey. -/
noncomputable section
namespace CorrectedArchiveFrameCm

open BitTape BitXCode BitYCost
open BitYProbeCount (packList)
open SparseParityRuns (Entry)
open TreeIO (state)
open private input_fast from BandArchiveIdealParityCm

set_option maxHeartbeats 2200000
set_option maxRecDepth 28000

abbrev Request := BandArchiveCharacterParityCm.Request
abbrev OldColumn := MultiFieldAlignmentCm.Column

@[expose] noncomputable def original (r : Request) : List (Entry OldColumn) :=
  (BandArchiveIdealParityCm.prepared (BandArchiveCharacterParityCm.prepared r)).other

@[expose] noncomputable def request (r : Request) : Wave3GCRTParityRow.Request :=
  ⟨r.archive, Wave3GCRTParityLabels.liftAlgebraic (original r)⟩

@[expose] noncomputable def frame (r : Request) : T :=
  .pair (.bit true) (.pair (.bit false) (Wave3GCRTParityRow.input (request r)))

theorem survey_input (r : Request) (width : ℕ)
    (fit : ∀ pe ∈ Wave3GCRTParityRow.entries (request r),
      (Wave3GCRTParityLabels.code pe.1).size ≤ width) :
    frame r = CorrectedPrivateSurveyCm.input (.inr (.archive (request r) width fit)) := by rfl

theorem archive_exact (r : Request) : (request r).archive = r.archive := by rfl

theorem archive_only (r : Request) : ∀ e ∈ (request r).other, Wave3GCRTParityLabels.isAlgebraic e.1 :=
  fun _ present => Wave3GCRTParityLabels.liftAlgebraic_only (original r) present

private theorem has_algebraic (r : Request) (e : Entry OldColumn) (mem : e ∈ original r) :
    ∃ c, Wave3GCRTParityLabels.algebraic e.1 = some c := by
  change e ∈ BandArchiveIdealParityCm.ideals r.archive ++ BandArchiveCharacterParityCm.characters r at mem
  rcases List.mem_append.mp mem with h | h
  · obtain ⟨f, _, rfl⟩ := List.mem_map.mp h
    exact ⟨_, rfl⟩
  · obtain ⟨j, same⟩ := BandArchiveCharacterParityCm.field_tags r e h
    rw [same]
    exact ⟨_, rfl⟩

private def shiftBody : T :=
  let e := T.arg.fst
  .branch .arg (.literal .nil)
    (.mk (.mk (.app succCode e.fst) e.snd) (.app .self T.arg.snd))

@[expose] def shiftFee (entries : List (Entry OldColumn)) : ℕ :=
  entries.foldr (fun e cost => 15 * e.1.code.size + 35 + cost) 8

private theorem shifted (entries : List (Entry OldColumn))
    (only : ∀ e ∈ entries, ∃ c, Wave3GCRTParityLabels.algebraic e.1 = some c) (ρ : T) :
    Within shiftBody (TreeIO.frame shiftBody (BitYFlag.pack MultiFieldAlignmentCm.Column.code entries) ρ)
      (BitYFlag.pack Wave3GCRTParityLabels.code (Wave3GCRTParityLabels.liftAlgebraic entries))
      (shiftFee entries) := by
  induction entries with
  | nil => exact (Within.arg.no Within.literal).mono (by decide)
  | cons e tail ih =>
    obtain ⟨c, found⟩ := only e List.mem_cons_self
    let ctx := TreeIO.frame shiftBody (BitYFlag.pack MultiFieldAlignmentCm.Column.code (e :: tail)) ρ
    have a : Within .arg ctx
        (.pair (BitYFlag.entry e.1.code e.2) (BitYFlag.pack MultiFieldAlignmentCm.Column.code tail)) 2 := Within.arg
    have add := BitYPre.succ_apply a.left.left
    rw [← Wave3GCRTParityLabels.algebraic_code _ _ found] at add
    have rest := Within.app Within.self a.right (ih fun f present =>
      only f (List.mem_cons_of_mem _ present))
    have ready : Wave3GCRTParityLabels.liftAlgebraic (e :: tail) =
        (c,e.2) :: Wave3GCRTParityLabels.liftAlgebraic tail := by
      simp [Wave3GCRTParityLabels.liftAlgebraic, found]
    rw [ready]
    exact (a.yes ((add.mk a.left.right).mk rest)).mono (by simp only [shiftFee, List.foldr_cons]; omega)

private noncomputable def wrap : T :=
  let shiftedCodes := T.app (.literal (.pair shiftBody .nil)) T.arg.snd
  .mk (.literal (.bit true)) (.mk (.literal (.bit false)) (.mk T.arg.fst shiftedCodes))

private noncomputable def assemble : T :=
  .app (.lam wrap) (.app (.lam (BitYSeed.body input_fast)) BandArchiveCharacterParityCm.prepareProgram)

noncomputable def program : T := .pair (.mk assemble (.literal (.bit false))) .nil

noncomputable def visits (r : Request) : ℕ :=
  let y := BandArchiveCharacterParityCm.prepared r
  BandArchiveCharacterParityCm.prepareFee r +
    (BandArchiveIdealParityCm.room y + 2) ^ BitYSeed.exp input_fast + shiftFee (original r) + 50

/-- The character test and ideal labeler both run on the original
archive. Only the ideal and character addresses are shifted here. -/
theorem counted (r : Request) :
    Call program (BandArchiveCharacterParityCm.input r) (.pair (frame r) (.bit false)) (visits r) := by
  apply Call.body
  let input := BandArchiveCharacterParityCm.input r
  let env := TreeIO.frame program.left input .nil
  let p := BandArchiveCharacterParityCm.prepared r
  let data := BandArchiveRationalParityCm.input (BandArchiveIdealParityCm.prepared p)
  let body := BitYSeed.body input_fast
  let s := TreeIO.frame wrap data env
  have first := BandArchiveCharacterParityCm.prepare_counted r (.pair program.left .nil)
  have ideal := BitYSeed.priced input_fast p (.pair body env)
  have both := Within.app Within.lam first ideal
  have a : Within .arg s (.pair r.archive.tree (BitYFlag.pack MultiFieldAlignmentCm.Column.code (original r))) 2 := Within.arg
  have newCodes := Within.app Within.literal a.right (shifted (original r) (has_algebraic r) .nil)
  have sealed := (Within.literal (y := .bit true)).mk
    ((Within.literal (y := .bit false)).mk (a.left.mk newCodes))
  have saved := (Within.app Within.lam both sealed).mk (Within.literal (y := .bit false))
  change Within program.left env (.pair (frame r) (.bit false))
    (BandArchiveCharacterParityCm.prepareFee r +
      (BandArchiveIdealParityCm.room p + 2) ^ BitYSeed.exp input_fast + shiftFee (original r) + 50)
  exact saved.mono (by omega)

noncomputable def block := TreeIO.body program

noncomputable def price (r : Request) :=
  TreeIO.bill program (BandArchiveCharacterParityCm.input r) (frame r) false (visits r)

theorem physical (r : Request) :
    block.Exec (state (BandArchiveCharacterParityCm.input r) true) (state (frame r) false) (price r) :=
  TreeIO.one (counted r)

end CorrectedArchiveFrameCm

#print axioms CorrectedArchiveFrameCm.counted
#print axioms CorrectedArchiveFrameCm.physical
