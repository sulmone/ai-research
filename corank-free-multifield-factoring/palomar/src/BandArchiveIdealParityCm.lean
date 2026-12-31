/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandArchiveRationalParityCm
public import BitYFlagIdeal
import all BitYFlagIdeal

public section

/-! Compute Brown's prime/slope label at the archived point, tag it
with the archived field, and feed it to the common parity reducer.
Character contributions enter as supplied encoded probe results. -/
noncomputable section
namespace BandArchiveIdealParityCm

open BitTape BitXCode BitYCost
open BitYFeasible (Fast Num Small)
open BitYFlag (Factors)
open MultiFieldAlignmentCm (Column)
open SparseParityRuns (Entry)
open BandArchiveRationalParityCm (Archive)

set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

@[expose] def factors (a : Archive) : SmallPart.Factors :=
  if a.bulk then (a.parent, 1) :: a.algebraic.factors else a.algebraic.factors

@[expose] noncomputable def letter (a : Archive) (p : ℕ) : Column :=
  .ideal a.field (RetainedColumnCodes.label ⟨p, FifthSourceIncidence.pointSlope p a.point⟩)

@[expose] noncomputable def ideals (a : Archive) : List (Entry Column) :=
  (factors a).map fun (p, e) => (letter a p, (e : ZMod 2))

structure Request where
  archive : Archive
  characters : List (Entry Column)

@[expose] noncomputable def input (r : Request) : T :=
  .pair r.archive.tree (BitYFlag.pack Column.code r.characters)

@[expose] noncomputable def prepared (r : Request) : BandArchiveRationalParityCm.Request :=
  ⟨r.archive, ideals r.archive ++ r.characters⟩

@[expose] noncomputable def room (r : Request) : ℕ :=
  (BitFlagScan.walk BitFlagScan.pair r.archive.algebraic.factors).bits +
    r.archive.parent.size + r.archive.field.size + r.archive.point.1.size + r.archive.point.2.size + 1

private theorem archiveFast : Fast input room (fun r => r.archive.tree) :=
  (Fast.input (e := input) (w := room)).left

private theorem algFast : Factors input room (fun r => r.archive.algebraic.factors) := by
  refine ⟨fun r => ?_, _, archiveFast.right.right, fun r => BitYPrivate.factors_repr r.archive.algebraic.factors⟩
  unfold room
  omega

private theorem fieldFast : Num input room (fun r => r.archive.field) :=
  ⟨Small.scale.mono (fun r => by unfold room; omega), archiveFast.left.left⟩

private theorem firstFast : Num input room (fun r => r.archive.point.1) :=
  ⟨Small.scale.mono (fun r => by unfold room; omega), archiveFast.left.right.left.left⟩

private theorem secondFast : Num input room (fun r => r.archive.point.2) :=
  ⟨Small.scale.mono (fun r => by unfold room; omega), archiveFast.left.right.left.right⟩

private theorem bulkFast : Fast input room (fun r => .bit r.archive.bulk) :=
  archiveFast.left.right.right.left

private theorem parentFast : Num input room (fun r => r.archive.parent) :=
  ⟨Small.scale.mono (fun r => by unfold room; omega), archiveFast.left.right.right.right.left⟩

private theorem columnFast {S : Type} {env : S → T} {w : S → ℕ} {a : S → Archive} {p : S → ℕ}
    (field : Num env w (fun r => (a r).field)) (first : Num env w (fun r => (a r).point.1))
    (second : Num env w (fun r => (a r).point.2)) (prime : Num env w p) :
    Num env w (fun r => (letter (a r) (p r)).code) :=
  BitYFlag.pairing (.const 1) (BitYFlag.pairing field
    (BitYFlag.pairing prime (BitYFlag.slope first second prime)))

private theorem unmarkedFast :
    BitYFlag.Block input room
      (fun r => r.archive.algebraic.factors.map fun f =>
        BitYFlag.entry (letter r.archive f.1).code (f.2 : ZMod 2)) := by
  have nums := BitYFlag.factors algFast
  let a := fun z : BitYFlag.Link BitYPublic.RPair (fun r : Request => r.archive.algebraic.factors) =>
    z.src.archive
  have address := columnFast (a := a)
    (BitYFlag.Link.number (R := BitYPublic.RPair) (xs := fun r => r.archive.algebraic.factors) fieldFast)
    (BitYFlag.Link.number (R := BitYPublic.RPair) (xs := fun r => r.archive.algebraic.factors) firstFast)
    (BitYFlag.Link.number (R := BitYPublic.RPair) (xs := fun r => r.archive.algebraic.factors) secondFast)
    nums.1
  exact BitYFlag.Block.map algFast.seq _ (BitYFlag.item address (BitYFlag.castBit nums.2))

private theorem idealPacked : Fast input room (fun r => BitYFlag.pack Column.code (ideals r.archive)) := by
  have parent := BitYFlag.item (columnFast fieldFast firstFast secondFast parentFast) BitYFlag.one
  have withParent := (BitYFlag.Block.cons parent unmarkedFast).fast
  apply (BitYProbeCount.chooseBit bulkFast withParent unmarkedFast.fast).output_eq
  intro r
  cases b : r.archive.bulk <;> simp [BitYFlag.pack, ideals, factors, b, Function.comp_def]

private theorem charsPacked : Fast input room (fun r => BitYFlag.pack Column.code r.characters) :=
  (Fast.input (e := input) (w := room)).right

private theorem input_fast : Fast input room (fun r => BandArchiveRationalParityCm.input (prepared r)) := by
  obtain ⟨p, _, pc, pr⟩ := idealPacked.pair charsPacked
  have len : Small room (fun r => (ideals r.archive).length) := by
    have h := algFast.seq.len.add (.const 1)
    apply h.mono
    intro r
    cases mode : r.archive.bulk <;> simp [ideals, factors, mode]
  refine archiveFast.pair ⟨.app (.lam BitYSparseMount.appendBody) p, _,
    (((Small.const 1).add pc).add ((len.mul (.const 22)).add (.const 8))).add (.const 1), ?_⟩
  intro r env
  let f := fun p : Entry Column => BitYFlag.entry p.1.code p.2
  have ap := BitYSparseMount.append_run f (ideals r.archive) r.characters (.pair (input r) env)
  simp only [BitYFlag.vec_pack] at ap
  exact Within.app Within.lam (pr r env) ap

noncomputable def treeProgram : T :=
  .app (.lam BandArchiveRationalParityCm.treeProgram) (BitYSeed.body input_fast)

def visits (r : Request) :=
  (room r + 2) ^ BitYSeed.exp input_fast + BandArchiveRationalParityCm.visits (prepared r) + 2

theorem counted (r : Request) (ctx : T) :
    Within treeProgram (.pair (input r) ctx)
      (BitYPrivate.listTree num (BandArchiveRationalParityCm.codes (prepared r))) (visits r) := by
  have initial := BitYSeed.priced input_fast r ctx
  have reduce := BandArchiveRationalParityCm.counted (prepared r)
    (.pair BandArchiveRationalParityCm.treeProgram (.pair (input r) ctx))
  exact (Within.app Within.lam initial reduce).mono (by unfold visits; omega)

noncomputable def producer : T := .pair (.mk treeProgram (.literal (.bit false))) .nil
noncomputable def block := TreeIO.body producer

noncomputable def price (r : Request) :=
  TreeIO.bill producer (input r)
    (BitYPrivate.listTree num (BandArchiveRationalParityCm.codes (prepared r))) false (visits r + 2)

/-- The actual tape computation restores the marked algebraic parent
in bulk mode, computes field-tagged prime/slope labels and combines
those with the shared rational and supplied character contributions. -/
theorem physical (r : Request) :
    block.Exec (TreeIO.state (input r) true)
      (TreeIO.state (BitYPrivate.listTree num (BandArchiveRationalParityCm.codes (prepared r))) false)
      (price r) :=
  TreeIO.one (Call.body (((counted r _).mk Within.literal).mono (by omega)))

/-- Interpreting a numeric label as a degree-one root uses the usual
unit-denominator and prime-divisibility conditions. In particular,
the tape routine takes no proof that exceptional factors were removed. -/
theorem root_at_label {degree p : ℕ} (F : FieldIncidences.Form degree) (a : Archive)
    (prime : p.Prime) (unit : a.point.2.Coprime p) (divides : p ∣ FieldIncidences.norm F a.point) :
    FieldIncidences.isRoot F p (FifthSourceIncidence.pointSlope p a.point).val := by
  let _ : Fact p.Prime := ⟨prime⟩
  exact (FieldIncidences.rootAtSlope F a.point unit).mp divides

theorem rational_preserved (r : Request) (p : ℕ)
    (characterOnly : ∀ c ∈ r.characters, ∃ label, c.1 = .character r.archive.field label) :
    .rational p ∈ BandArchiveRationalParityCm.flags (prepared r) ↔
      ((BandArchiveRationalParityCm.rationalExponent p r.archive.rational.factors +
        (if r.archive.bulk then 0 else if r.archive.parent = p then 1 else 0) : ℕ) : ZMod 2) ≠ 0 := by
  apply BandArchiveRationalParityCm.rational_exact
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨⟨q, e⟩, _, rfl⟩ := List.mem_map.mp h
    simp [letter]
  · obtain ⟨label, eq⟩ := characterOnly x h
    rw [eq]
    simp

end BandArchiveIdealParityCm

#print axioms BandArchiveIdealParityCm.physical
#print axioms BandArchiveIdealParityCm.root_at_label
#print axioms BandArchiveIdealParityCm.rational_preserved
