/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalSignedWordIdealWeightCm
public import MixedExpandedFlagsCm
public import CorrectedArchiveFrameCm
import all MainTerminalSurveyFormatCm
import all CompactSourceTemplateCm

public section

/-! Evaluate the terminal ideal code of the actual mixed parity atom,
with the same slope and signed exponent as the whole-word evaluator. -/
noncomputable section
namespace CofinalTypedTerminalAtomCm

open BitTape
open SparseParityRuns (Entry weight)
open Wave3GCRTParityLabels (Column code code_injective weight_append)
open FifthSourceIncidence (pointSlope)
open MainInternalRequestLoop (Atom)
open MainInternalRecognizedSearch (ledgerExponent)
open RetainedColumnCodes (label)
open ExpandedSignedSplitCm (SignedAtom)
open MainTerminalSurveyFormatCm (fromAtom)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 7400000

@[expose] def ideal (field p : ℕ) (s : ZMod p) : Column := .ideal field (label ⟨p,s⟩)

private def entries (stamp : ℕ) (a : Atom) (fs : SmallPart.Factors) : List (Entry Column) :=
  fs.map fun z=>(ideal stamp z.1 (pointSlope z.1 a.point),(z.2:ZMod 2))

private theorem entry_bit (field stamp p q e : ℕ) (s : ZMod p) (a : Atom) :
    (if code (ideal stamp q (pointSlope q a.point))=code (ideal field p s) then (e:ZMod 2) else 0)=
      if stamp=field then if pointSlope p a.point=s then if q=p then (e:ZMod 2) else 0 else 0 else 0 := by
  by_cases fieldEq : stamp=field
  · subst stamp
    by_cases primeEq : q=p
    · subst q
      by_cases slopeEq : pointSlope p a.point=s
      · rw [slopeEq]
        simp
      · have apart : code (ideal field p (pointSlope p a.point))≠code (ideal field p s) := by
          intro collision
          have coded := (Column.ideal.inj (code_injective collision)).2
          have residue := (Nat.pair_eq_pair.mp coded).2
          exact slopeEq (RetainedColumnCodes.residue_injective p residue)
        simp [slopeEq,apart]
    · have apart : code (ideal field q (pointSlope q a.point))≠code (ideal field p s) := by
        intro collision
        have coded := (Column.ideal.inj (code_injective collision)).2
        exact primeEq (Nat.pair_eq_pair.mp coded).1
      simp [primeEq,apart]
  · have apart : code (ideal stamp q (pointSlope q a.point))≠code (ideal field p s) :=
      fun collision=>fieldEq (Column.ideal.inj (code_injective collision)).1
    simp [fieldEq,apart]

private theorem entries_weight (field stamp p : ℕ) (s : ZMod p) (a : Atom) (fs : SmallPart.Factors) :
    weight code (ideal field p s) (entries stamp a fs)=
      if stamp=field then if pointSlope p a.point=s then (ledgerExponent p fs : ZMod 2) else 0 else 0 := by
  induction fs with
  | nil=>simp [entries,weight,ledgerExponent]
  | cons z tail ih=>
    obtain ⟨q,e⟩ := z
    change (if code (ideal stamp q (pointSlope q a.point))=code (ideal field p s)
      then (e:ZMod 2) else 0)+weight code (ideal field p s) (entries stamp a tail)=_
    rw [entry_bit,ih]
    by_cases f : stamp=field <;> by_cases t : pointSlope p a.point=s <;>
      by_cases hq : q=p <;> simp [f,t,hq,ledgerExponent,Nat.cast_add]

theorem atom_weight (field stamp p : ℕ) (s : ZMod p) (a : Atom) :
    weight code (ideal field p s) (fromAtom stamp a)=
      if stamp=field then MainWordIdealParity.atom a p s else 0 :=
  entries_weight field stamp p s a a.algebraic

private theorem absent (k : Column) (entries : List (Entry Column))
    (none : ∀ e∈entries,e.1≠k) : weight code k entries=0 := by
  unfold weight
  have no : (entries.map (fun e : Entry Column => if code e.1=code k then e.2 else 0)) =
      entries.map (fun _ : Entry Column => (0 : ZMod 2)) := by
    apply List.map_congr_left
    intro e m
    exact ite_eq_right (fun h => none e m (code_injective h))
  rw [no]
  simp

private theorem probe_zero (x : MainTerminalCharacterCm.Input) (field p : ℕ) (s : ZMod p) :
    weight code (ideal field p s) (MainTerminalCharacterCm.characters x)=0 := by
  apply absent
  intro e h eq
  obtain ⟨j,tag⟩ := MainTerminalCharacterCm.same_occurrence x h
  rw [tag] at eq
  cases eq

theorem direct (x : MainExpandedAtomParityCm.Input) (field p : ℕ) (s : ZMod p) :
    weight code (ideal field p s) (MainExpandedAtomParityCm.flags x)=
      CofinalSignedWordIdealWeightCm.value field p s (.inr x.atom,x.exponent) := by
  rw [MainExpandedAtomParityCm.exact_weight]
  have shape : MainExpandedAtomParityCm.other x =
      (fromAtom x.atom.field x.atom.atom++[])++MainTerminalCharacterCm.characters (MainExpandedAtomParityCm.reader x) := rfl
  rw [shape,List.append_nil,weight_append,probe_zero,add_zero,atom_weight]
  by_cases h : x.atom.field=field <;> simp [CofinalSignedWordIdealWeightCm.value,h]

/-- A corrected narrow archive's ideal and probe flags use the field
identifier stored in that archive. -/
theorem corrected_ideal (r : CorrectedArchiveFrameCm.Request) {field tag : ℕ} {e : ZMod 2}
    (present : (.ideal field tag,e)∈(CorrectedArchiveFrameCm.request r).other) :
    field=r.archive.field := by
  obtain ⟨raw,mem,lift⟩ := List.mem_filterMap.mp present
  change raw∈BandArchiveIdealParityCm.ideals r.archive ++ BandArchiveCharacterParityCm.characters r at mem
  rcases List.mem_append.mp mem with fromIdeal|fromProbe
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp fromIdeal
    have eq : (.ideal r.archive.field _, (p.2:ZMod 2))=(Column.ideal field tag,e) := Option.some.inj lift
    exact (Column.ideal.inj (congrArg Prod.fst eq)).1.symm
  · obtain ⟨j,key⟩ := BandArchiveCharacterParityCm.field_tags r raw fromProbe
    change (Wave3GCRTParityLabels.algebraic raw.1).map (fun c=>(c,raw.2))=some (.ideal field tag,e) at lift
    rw [key] at lift
    cases lift

def Corrected (c : MixedExpandedFlagsCm.Resident) : Prop :=
  ∀ (i : ℕ) (r : Wave3GCRTParityRow.Request) (B : ℕ)
    (fit : ∀ e∈Wave3GCRTParityRow.entries r,(code e.1).size ≤ B),
    c.archive[i]?=some (.archive r B fit)→∃ w : CorrectedArchiveFrameCm.Request,r=CorrectedArchiveFrameCm.request w

theorem narrow_zero {c : MixedExpandedFlagsCm.Resident} {a : SignedAtom}
    (n : MixedExpandedFlagsCm.Narrow c a) (archives : Corrected c)
    (field p : ℕ) (terminal : field<2) (s : ZMod p) :
    weight code (ideal field p s) n.flags=0 := by
  obtain ⟨r,shape⟩ := archives n.slot n.request n.bound n.fit n.archived
  apply absent
  intro e mem eq
  unfold MixedExpandedFlagsCm.Narrow.flags PairedArchiveParityOrdinalCm.flags at mem
  split at mem
  · cases mem
  · have hit : e∈(CorrectedArchiveFrameCm.request r).other := shape ▸ mem
    obtain ⟨k,v⟩ := e
    change k=ideal field p s at eq
    subst k
    have same := corrected_ideal r hit
    change field=r.archive.field at same
    have own := n.field
    rw [shape,CorrectedArchiveFrameCm.archive_exact] at own
    have canonical := n.canonical
    omega

end CofinalTypedTerminalAtomCm

#print axioms CofinalTypedTerminalAtomCm.direct
#print axioms CofinalTypedTerminalAtomCm.corrected_ideal
#print axioms CofinalTypedTerminalAtomCm.narrow_zero
