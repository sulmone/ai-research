/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalResidualColumnCountCm
public import CofinalReachedIdealCoverCm
import all CofinalTypedTerminalAtomCm
import all PrivateCompletionDictionaryCm
import all RelaxedTerminalReaderCm

@[expose] public section

/-! The corrected narrow archive restores the bulk mark in its
algebraic flags. A surviving narrow ideal uses a root of the same
accepted field or the indexed bad-prime exception. -/
noncomputable section
namespace CofinalNarrowIdealCoverCm

open BitTape
open Finset
open FieldIncidences (Form)
open MainInternalRequestLoop (Atom)
open MainReturnedNormFactors (ValidNorm)
open PhysicalPublicPolynomial (polynomial)
open Wave3GCRTParityLabels (Column code weight_append)
open SparseParityRuns (Entry weight)
open MainInternalRecognizedSearch (ledgerExponent)
open CofinalTypedTerminalAtomCm (ideal Corrected)
open ExpandedSignedSplitCm (SignedAtom)
open MixedExpandedFlagsCm (Resident Trace)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 38500
set_option maxHeartbeats 8700000
set_option synthInstance.maxSize 164000

def fullAtom (r : CorrectedArchiveFrameCm.Request) : Atom :=
  {(Wave3GCRTArchiveCorrection.atom r.archive) with algebraic:=BandArchiveIdealParityCm.factors r.archive}

private theorem corrected_ideals (r : CorrectedArchiveFrameCm.Request) :
    Wave3GCRTParityLabels.liftAlgebraic (BandArchiveIdealParityCm.ideals r.archive)=
      MainTerminalSurveyFormatCm.fromAtom r.archive.field (fullAtom r) := by
  unfold BandArchiveIdealParityCm.ideals MainTerminalSurveyFormatCm.fromAtom
  change Wave3GCRTParityLabels.liftAlgebraic ((fullAtom r).algebraic.map _)=(fullAtom r).algebraic.map _
  generalize (fullAtom r).algebraic=fs
  induction fs with
  | nil=>rfl
  | cons x xs ih=>
    cases x with
    | mk p e =>
      change _::Wave3GCRTParityLabels.liftAlgebraic (xs.map _) = _::_
      rw [ih]
      rfl

private theorem corrected_characters (r : CorrectedArchiveFrameCm.Request) (field p : ℕ) (s : ZMod p) :
    weight code (ideal field p s) (Wave3GCRTParityLabels.liftAlgebraic
      (BandArchiveCharacterParityCm.characters r))=0 := by
  unfold weight
  let rows : List (SparseParityRuns.Entry Column) :=
    Wave3GCRTParityLabels.liftAlgebraic (BandArchiveCharacterParityCm.characters r)
  have erased : (rows.map (fun e : SparseParityRuns.Entry Column => if code e.1=code (ideal field p s) then e.2 else 0))=
      rows.map (fun _=>0) := by
    apply List.map_congr_left
    intro e found
    apply ite_eq_right
    intro collision
    obtain ⟨x,member,shape⟩ := List.mem_filterMap.mp found
    obtain ⟨j,tag⟩ := BandArchiveCharacterParityCm.field_tags r x member
    change (Wave3GCRTParityLabels.algebraic x.1).map (fun c=>(c,x.2))=some e at shape
    rw [tag] at shape
    have same : (Column.character r.archive.field j,x.2)=e := Option.some.inj shape
    rw [←same] at collision
    cases Wave3GCRTParityLabels.code_injective collision
  change (rows.map (fun e : SparseParityRuns.Entry Column => if code e.1=code (ideal field p s) then e.2 else 0)).sum=0
  rw [erased]
  simp

theorem archive_weight (r : CorrectedArchiveFrameCm.Request) (field p : ℕ) (s : ZMod p) :
    weight code (ideal field p s) (CorrectedArchiveFrameCm.request r).other=
      if r.archive.field=field then MainWordIdealParity.atom (fullAtom r) p s else 0 := by
  change weight code (ideal field p s)
    (Wave3GCRTParityLabels.liftAlgebraic (BandArchiveIdealParityCm.ideals r.archive++
      BandArchiveCharacterParityCm.characters r))=_
  unfold Wave3GCRTParityLabels.liftAlgebraic
  rw [List.filterMap_append]
  change weight code (ideal field p s)
    (Wave3GCRTParityLabels.liftAlgebraic (BandArchiveIdealParityCm.ideals r.archive)++
      Wave3GCRTParityLabels.liftAlgebraic (BandArchiveCharacterParityCm.characters r))=_
  rw [weight_append,corrected_ideals,corrected_characters,add_zero,CofinalTypedTerminalAtomCm.atom_weight]

private theorem primeBound {a : Atom} {p Y : ℕ} {s : ZMod p}
    (covers : ∀ e∈a.algebraic,e.1 ≤ Y) (seen : MainWordIdealParity.atom a p s≠0) : p ≤ Y := by
  by_contra! high
  have vanishes : ledgerExponent p a.algebraic=0 := by
    unfold ledgerExponent
    have h : (a.algebraic.map (fun e=>if e.1=p then e.2 else 0))=a.algebraic.map (fun _=>0) := by
      apply List.map_congr_left
      intro e live
      exact ite_eq_right (fun (eq : e.1 = p) => not_le_of_gt high (eq ▸ covers e live))
    rw [h]
    simp
  exact seen (by simp [MainWordIdealParity.atom,vanishes])

theorem archive_cover {d : ℕ} (F : Form d) (primitive : PhysicalFieldSetup.content F=1)
    (lead : F (Fin.last d)≠0) (bad : ℤ) (badNonzero : bad≠0) (leading : F (Fin.last d)∣bad)
    (r : CorrectedArchiveFrameCm.Request) (Y p : ℕ) (s : ZMod p)
    (norm : ValidNorm F (fullAtom r))
    (cut : ∀ e∈(fullAtom r).algebraic,e.1 ≤ Y)
    (seen : weight code (ideal r.archive.field p s) (CorrectedArchiveFrameCm.request r).other≠0) :
    code (ideal r.archive.field p s)∈CofinalResidualColumnCountCm.narrow r.archive.field (polynomial F) bad Y r.count := by
  rw [archive_weight,ite_eq_left rfl] at seen
  have bound := primeBound cut seen
  have root := CofinalPhysicalIdealCoverCm.atom_cover F primitive lead bad badNonzero leading r.archive.field p Y s
    (fullAtom r) norm seen (fun large=>(not_le_of_gt large bound).elim)
  rcases root with terminal|exception
  · rcases Finset.mem_union.mp terminal with ordinary|rational
    · exact Finset.mem_union_left _ ordinary
    · obtain ⟨q,_,collision⟩ := Finset.mem_image.mp rational
      cases Wave3GCRTParityLabels.code_injective collision
  · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ exception))

/-- Narrow ideal membership is proved from a real corrected callback
visit. The four passes never need a bound on duplicated columns. -/
theorem reached_origin {c : Resident} {atoms : List SignedAtom} {terms : List (Entry Column)} {spent : ℕ}
    (actual : Trace c atoms terms spent) (corrected : Corrected c) (field p : ℕ) (narrow : 2 ≤ field) (s : ZMod p)
    (present : weight code (ideal field p s) terms≠0) :
    ∃ r : CorrectedArchiveFrameCm.Request,r.archive.field=field ∧
      (∃ a,∃ reached : MixedExpandedFlagsCm.Narrow c a,
        a∈atoms ∧ reached.request=CorrectedArchiveFrameCm.request r) ∧
      weight code (ideal field p s) (CorrectedArchiveFrameCm.request r).other≠0 := by
  induction actual with
  | done=>exact (present rfl).elim
  | @main a rest out cost before slot mounted tail ih=>
    have foreign : a.1.field≠field := by omega
    rw [weight_append,CofinalTypedTerminalAtomCm.direct] at present
    change (if a.1.field=field then _ else 0)+_≠0 at present
    rw [ite_eq_right foreign,zero_add] at present
    obtain ⟨r,h,⟨a,m,seen,mounted⟩,weight⟩ := ih present
    exact ⟨r,h,⟨a,m,List.mem_cons_of_mem _ seen,mounted⟩,weight⟩
  | @wide a rest out cost after later slot mounted tail ih=>
    have foreign : a.1.field≠field := by omega
    rw [weight_append,CofinalTypedTerminalAtomCm.direct] at present
    change (if a.1.field=field then _ else 0)+_≠0 at present
    rw [ite_eq_right foreign,zero_add] at present
    obtain ⟨r,h,⟨a,m,seen,mounted⟩,weight⟩ := ih present
    exact ⟨r,h,⟨a,m,List.mem_cons_of_mem _ seen,mounted⟩,weight⟩
  | @narrow a rest out cost mounted tail ih=>
    rw [weight_append] at present
    by_cases empty : weight code (ideal field p s) mounted.flags=0
    · rw [empty,zero_add] at present
      obtain ⟨r,h,⟨a,m,seen,mounted⟩,weight⟩ := ih present
      exact ⟨r,h,⟨a,m,List.mem_cons_of_mem _ seen,mounted⟩,weight⟩
    · obtain ⟨r,read⟩ := corrected mounted.slot mounted.request mounted.bound mounted.fit mounted.archived
      have used : weight code (ideal field p s) (CorrectedArchiveFrameCm.request r).other≠0 := by
        intro zero
        apply empty
        rw [CofinalNativeSparseWeightsCm.narrow_flag_weight,read,zero,mul_zero]
      have same : r.archive.field=field := by
        by_contra h
        exact used (by rw [archive_weight,ite_eq_right h])
      exact ⟨r,same,⟨a,mounted,List.mem_cons_self,read⟩,used⟩

end CofinalNarrowIdealCoverCm

#print axioms CofinalNarrowIdealCoverCm.archive_weight
#print axioms CofinalNarrowIdealCoverCm.archive_cover
#print axioms CofinalNarrowIdealCoverCm.reached_origin
