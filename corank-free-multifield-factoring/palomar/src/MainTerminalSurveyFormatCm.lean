/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedPrivateSurveyCm

public section

/-! Format the corrected Terminal Survey row from the reached word.
Each algebraic factor uses the same field occurrence, its prime, and
the point's slope at that prime. -/
noncomputable section
namespace MainTerminalSurveyFormatCm

open BitTape BitXCode BitYCost
open BitYFeasible (Fast Num Small)
open BitYFlag (Atoms)
open MainInternalRequestLoop (Atom Word)
open BitTape.Private.Log (wordTree word_repr)
open SparseParityRuns (Entry)
open Wave3GCRTParityLabels (Column code)

set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 2300000

structure Key where
  occurrence : ℕ
  prime : ℕ
  slope : ℕ

def Key.tree (k : Key) : T :=
  .pair (num k.occurrence) (.pair (num k.prime) (num k.slope))

structure Row where
  key : Key
  word : Word
  characters : List (Entry Column)

@[expose] def fromAtom (field : ℕ) (a : Atom) : List (Entry Column) :=
  a.algebraic.map fun (p,e) =>
    (.ideal field (RetainedColumnCodes.label ⟨p, FifthSourceIncidence.pointSlope p a.point⟩), (e : ZMod 2))

def ideals (r : Row) : List (Entry Column) := r.word.flatMap (fromAtom r.key.occurrence)

def request (r : Row) : Wave3GCRTTerminalParity.Request :=
  ⟨r.key.occurrence, r.word, ideals r ++ r.characters⟩

def record (r : Row) (width : ℕ)
    (bounded : ∀ e ∈ Wave3GCRTTerminalParity.entries (request r), (code e.1).size ≤ width) :
    CorrectedPrivateSurveyCm.Record :=
  .inr (.terminal (request r) width bounded)

@[expose] def otherInput (r : Row) : T := BitYFlag.pack code r.characters

def input (r : Row) : T := .pair r.key.tree (.pair (wordTree r.word) (otherInput r))

def frame (r : Row) : T := .pair (.bit true) (.pair (.bit true) (Wave3GCRTTerminalParity.input (request r)))

def size (r : Row) : ℕ :=
  (BitFlagScan.walk BitFlagScan.atom r.word).bits + r.key.occurrence.size + r.characters.length + 1

private theorem wordAtoms : Atoms input size Row.word := by
  refine ⟨fun r => ?_, _, (Fast.input (e := input) (w := size)).right.left, fun r => word_repr r.word⟩
  unfold size
  omega

private theorem occurrence : Num input size (fun r => r.key.occurrence) :=
  ⟨Small.scale.mono (fun r => by unfold size; omega), (Fast.input (e := input) (w := size)).left.left⟩

private abbrev AtomLink := BitYFlag.Link BitYPublic.RAtom Row.word
private def factors (z : AtomLink) := z.a.algebraic

private theorem encodedAtoms :
    BitYFlag.Block (BitYFlag.Link.input input) (BitYFlag.Link.width size)
      (fun z : AtomLink => (fromAtom z.src.key.occurrence z.a).map (fun e => BitYFlag.entry (code e.1) e.2)) := by
  have fs := BitYFlag.algebraic wordAtoms
  have values := BitYFlag.factors fs
  have coords := BitYFlag.point wordAtoms
  have field := BitYFlag.Link.number (R := BitYPublic.RAtom) (xs := Row.word) occurrence
  have first := BitYFlag.Link.number (R := BitYPublic.RPair) (xs := factors) coords.1
  have second := BitYFlag.Link.number (R := BitYPublic.RPair) (xs := factors) coords.2
  have tag := BitYFlag.Link.number (R := BitYPublic.RPair) (xs := factors) field
  have label := BitYFlag.pairing values.1 (BitYFlag.slope first second values.1)
  have column := (BitYFlag.pairing (.const 1) (BitYFlag.pairing tag label)).add (.const 1)
  have encoded := BitYFlag.Block.map fs.seq
    (fun r f => BitYFlag.entry
      (code (.ideal r.src.key.occurrence (RetainedColumnCodes.label
        ⟨f.1, FifthSourceIncidence.pointSlope f.1 r.a.point⟩))) (f.2 : ZMod 2))
    (BitYFlag.item column (BitYFlag.castBit values.2))
  simpa only [fromAtom, List.map_map, Function.comp_def] using encoded

private theorem encodedIdeals :
    BitYFlag.Block input size (fun r => (ideals r).map (fun e => BitYFlag.entry (code e.1) e.2)) := by
  refine (BitYFlag.Block.flat wordAtoms.seq
    (fun r a => (fromAtom r.key.occurrence a).map (fun e => BitYFlag.entry (code e.1) e.2))
    encodedAtoms).eq ?_
  intro r
  unfold ideals
  generalize r.word = word
  induction word with
  | nil => rfl
  | cons a rest ih =>
    simpa only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.map_append] using
      congrArg (fun tail => _ ++ tail) ih

private theorem encodedCharacters :
    BitYFlag.Block input size (fun r => r.characters.map (fun e => BitYFlag.entry (code e.1) e.2)) := by
  refine ⟨Small.scale.mono (fun r => ?_), (Fast.input (e := input) (w := size)).right.right⟩
  simp only [List.length_map, size]
  omega

private theorem frameFast : Fast input size frame := by
  have actual := (encodedIdeals.append encodedCharacters).fast
  have framed :=
    (Fast.const (T.bit true)).pair ((Fast.const (T.bit true)).pair
      ((occurrence.fast.pair (Fast.input (e := input) (w := size)).right.left).pair actual))
  apply framed.output_eq
  intro r
  simp only [frame, request, Wave3GCRTTerminalParity.input, BitYFlag.pack, List.map_append]

def program : T := .pair (BitYSeed.body frameFast) .nil
def visits (r : Row) := (size r + 2)^BitYSeed.exp frameFast

theorem counted (r : Row) : Call program (input r) (frame r) (visits r) :=
  Call.body (BitYSeed.priced frameFast r _)

theorem input_exact (r : Row) (w : ℕ)
    (bounded : ∀ e ∈ Wave3GCRTTerminalParity.entries (request r), (code e.1).size ≤ w) :
    frame r = CorrectedPrivateSurveyCm.input (record r w bounded) := by rfl

end MainTerminalSurveyFormatCm

#print axioms MainTerminalSurveyFormatCm.counted
