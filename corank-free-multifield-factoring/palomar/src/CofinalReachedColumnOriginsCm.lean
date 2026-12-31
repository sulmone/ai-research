/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOddPeeledColumnWeightCm
public import CofinalResidualColumnCountCm
import all MainTerminalSurveyFormatCm
import all CofinalTypedTerminalAtomCm
import all ExpandedSignedParityCm
import all FullPrivateParityCm
import all Stage3NumericMountCm
import all CompactFactorReturnCm
import all ExpandedPublicFrameCm

@[expose] public section

/-! Every nonzero numeric flag of the reached mixed row comes from the
actual peeled rational entries or an actual character/ideal callback. -/
noncomputable section
namespace CofinalReachedColumnOriginsCm

open BitTape
open Wave3GCRTParityLabels (Column code isAlgebraic rational)
open SparseParityRuns (Entry weight)
open PhysicalSignedPeelingCm (StampedAtom)
open FifthSignedSourceWord (RationalKey)
open ExpandedSignedSplitCm (SignedAtom atomPart rationalPart)
open ReachedMixedLedgerCm (Ready)
open CofinalTypedTerminalAtomCm (Corrected ideal)
open OrderedPhysicalPeelCm (peeled)
open WideCompletionGateCm (eligible)
open MixedExpandedFlagsCm (Resident Trace)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 38500
set_option maxHeartbeats 8700000
set_option synthInstance.maxSize 173000

theorem member {A : Type} (tag : A→ℕ) (k : A) (xs : List (Entry A)) (live : weight tag k xs≠0) :
    ∃ e∈xs,tag e.1=tag k := by
  by_contra! absent
  apply live
  unfold weight
  rw [show xs.map (fun e=>if tag e.1=tag k then e.2 else 0)=xs.map (fun _=>0) from
    List.map_congr_left (fun e h=>ite_eq_right (absent e h))]
  simp

private theorem corrected_other {c : Resident} {a : SignedAtom} (corrected : Corrected c)
    (mount : MixedExpandedFlagsCm.Narrow c a) :
    ∃ r : CorrectedArchiveFrameCm.Request,
      mount.request=CorrectedArchiveFrameCm.request r := by
  exact corrected mount.slot mount.request mount.bound mount.fit mount.archived

theorem algebraic_trace {c : Resident} {as : List SignedAtom} {xs : List (Entry Column)}
    {cost : ℕ} (actual : Trace c as xs cost) (corrected : Corrected c) :
    ∀ e∈xs,isAlgebraic e.1 := by
  induction actual with
  | done => intro e inside; cases inside
  | main _ _ ready rest ih =>
    intro e inside
    exact (List.mem_append.mp inside).elim MainExpandedAtomParityCm.only (ih e)
  | wide _ _ _ ready rest ih =>
    intro e inside
    exact (List.mem_append.mp inside).elim MainExpandedAtomParityCm.only (ih e)
  | narrow mounted rest ih =>
    intro e inside
    rcases List.mem_append.mp inside with head|tail
    · obtain ⟨r,same⟩ := corrected_other corrected mounted
      unfold MixedExpandedFlagsCm.Narrow.flags PairedArchiveParityOrdinalCm.flags at head
      split at head
      · cases head
      · rw [same] at head
        exact CorrectedArchiveFrameCm.archive_only r e head
    · exact ih e tail

theorem typed_weight {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) (k : Column) (alg : isAlgebraic k) :
    weight id (code k) r.expanded.expanded.terms=weight code k r.terms := by
  let entries := rationalPart (peeled r.signed (eligible report c.wide++c.narrow)).entries
  have noRat : weight id (code k) (ExpandedSignedParityCm.rationalTerms entries)=0 := by
    by_contra h
    obtain ⟨e,found,tag⟩ := member id (code k) _ h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp found
    have eq : rational x.1=k := Wave3GCRTParityLabels.code_injective tag
    rw [←eq] at alg
    cases hx : x.1 <;> rw [hx] at alg <;> simp [isAlgebraic,rational] at alg
  change weight id (code k) (ExpandedSignedParityCm.rationalTerms entries++MainExpandedFlagsCm.terms r.terms)=_
  have split (l a : List (Entry ℕ)) : weight id (code k) (l++a)=
      weight id (code k) l+weight id (code k) a := by
    simp only [weight,List.map_append,List.sum_append]
  rw [split,noRat,zero_add,CofinalNativeSparseWeightsCm.encoded_weight]

theorem rational_origin {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) (corrected : Corrected c.probes)
    (k : RationalKey) (present : weight id (code (rational k)) r.expanded.expanded.terms≠0) :
    ∃ z,(Sum.inl k,z)∈(peeled r.signed (eligible report c.wide++c.narrow)).entries := by
  obtain ⟨e,member,codeExact⟩ := member id (code (rational k)) _ present
  let row := peeled r.signed (eligible report c.wide++c.narrow)
  change e∈ExpandedSignedParityCm.rationalTerms (rationalPart row.entries)++MainExpandedFlagsCm.terms r.terms at member
  rcases List.mem_append.mp member with rat|other
  · obtain ⟨x,found,rfl⟩ := List.mem_map.mp rat
    have tagExact : x.1=k :=
      Wave3GCRTParityLabels.rational_injective (Wave3GCRTParityLabels.code_injective codeExact)
    obtain ⟨past,inside,same⟩ := List.mem_filterMap.mp found
    rcases past with ⟨(key|atom),n⟩
    · have eq : (key,n)=x := Option.some.inj same
      have exactKey := (congrArg Prod.fst eq).trans tagExact
      dsimp only at exactKey
      subst exactKey
      exact ⟨n,inside⟩
    · cases same
  · obtain ⟨x,found,rfl⟩ := List.mem_map.mp other
    have impossible := algebraic_trace r.reached corrected x found
    rw [Wave3GCRTParityLabels.code_injective codeExact] at impossible
    cases k <;> simp [isAlgebraic,rational] at impossible

theorem numeric_origin {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit)
    (k : ℕ) (live : weight id k r.expanded.expanded.terms≠0) : ∃ tag : Column,k=code tag := by
  obtain ⟨e,present,eq⟩ := member id k _ live
  change e∈ExpandedSignedParityCm.rationalTerms _++MainExpandedFlagsCm.terms r.terms at present
  rcases List.mem_append.mp present with rat|alg
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp rat
    exact ⟨rational x.1,eq.symm⟩
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp alg
    exact ⟨x.1,eq.symm⟩

def OfField (i n : ℕ) (k : Column) : Prop :=
  (∃ p,∃ s : ZMod p,k=ideal i p s) ∨ ∃ j<n,k=.character i j

private theorem direct_entry (x : MainExpandedAtomParityCm.Input) {e : Entry Column}
    (hit : e∈MainExpandedAtomParityCm.flags x) : OfField x.atom.field x.source.count e.1 := by
  unfold MainExpandedAtomParityCm.flags at hit
  split at hit
  · cases hit
  · change e∈MainTerminalSurveyFormatCm.ideals (MainTerminalCharacterCm.formatted (MainExpandedAtomParityCm.reader x))++
      MainTerminalCharacterCm.characters (MainExpandedAtomParityCm.reader x) at hit
    rcases List.mem_append.mp hit with ideals|characters
    · obtain ⟨a,_,member⟩ := List.mem_flatMap.mp ideals
      obtain ⟨⟨p,exp⟩,_,rfl⟩ := List.mem_map.mp member
      exact Or.inl ⟨p,_,rfl⟩
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp characters
      exact Or.inr ⟨j.val,j.isLt,rfl⟩

private theorem archive_entry (r : CorrectedArchiveFrameCm.Request) {e : Entry Column}
    (hit : e∈(CorrectedArchiveFrameCm.request r).other) :
    OfField r.archive.field r.count e.1 := by
  obtain ⟨x,mem,lift⟩ := List.mem_filterMap.mp hit
  change x∈BandArchiveIdealParityCm.ideals r.archive++BandArchiveCharacterParityCm.characters r at mem
  rcases List.mem_append.mp mem with alg|char
  · obtain ⟨⟨p,exp⟩,_,rfl⟩ := List.mem_map.mp alg
    have same : (ideal r.archive.field p (FifthSourceIncidence.pointSlope p r.archive.point),(exp:ZMod 2))=e :=
      Option.some.inj lift
    exact Or.inl ⟨p,_,(congrArg Prod.fst same).symm⟩
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp char
    have same : (Column.character r.archive.field i.val,BandArchiveCharacterParityCm.value r i)=e :=
      Option.some.inj lift
    exact Or.inr ⟨i.val,i.isLt,(congrArg Prod.fst same).symm⟩

inductive Origin (c : Resident) (as : List SignedAtom) (k : Column) : Prop
  | direct (a : SignedAtom) (m : MainExpandedFlagsCm.Mounted c.mixed a) (inside : a∈as)
      (terminal : a.1.field<2) (slot : OfField a.1.field m.input.source.count k) : Origin c as k
  | archive (a : SignedAtom) (m : MixedExpandedFlagsCm.Narrow c a) (inside : a∈as)
      (req : CorrectedArchiveFrameCm.Request) (exactReq : m.request=CorrectedArchiveFrameCm.request req)
      (slot : OfField req.archive.field req.count k)
      (nonzero : weight code k (CorrectedArchiveFrameCm.request req).other≠0) : Origin c as k

private theorem weaken {c : Resident} {a : SignedAtom} {as : List SignedAtom} {k : Column}
    (found : Origin c as k) : Origin c (a::as) k := by
  cases found with
  | direct b m seen terminal slot => exact .direct b m (List.mem_cons_of_mem _ seen) terminal slot
  | archive b m seen req eq slot live => exact .archive b m (List.mem_cons_of_mem _ seen) req eq slot live

theorem callback_origin {c : Resident} {as : List SignedAtom} {xs : List (Entry Column)}
    {cost : ℕ} (actual : Trace c as xs cost) (corrected : Corrected c)
    (k : Column) (present : weight code k xs≠0) : Origin c as k := by
  induction actual with
  | done => exact (present rfl).elim
  | @main a rest out cost before slot m tail ih =>
    rw [Wave3GCRTParityLabels.weight_append] at present
    by_cases first : weight code k (MainExpandedAtomParityCm.flags m.input)=0
    · rw [first,zero_add] at present
      exact weaken (ih present)
    · obtain ⟨e,mem,tag⟩ := member code k _ first
      have label := direct_entry m.input mem
      rw [Wave3GCRTParityLabels.code_injective tag] at label
      exact .direct a m List.mem_cons_self (by omega) label
  | @wide a rest out cost low high slot m tail ih =>
    rw [Wave3GCRTParityLabels.weight_append] at present
    by_cases first : weight code k (MainExpandedAtomParityCm.flags m.input)=0
    · rw [first,zero_add] at present
      exact weaken (ih present)
    · obtain ⟨e,mem,tag⟩ := member code k _ first
      have label := direct_entry m.input mem
      rw [Wave3GCRTParityLabels.code_injective tag] at label
      exact .direct a m List.mem_cons_self (by omega) label
  | @narrow a rest out cost m tail ih =>
    rw [Wave3GCRTParityLabels.weight_append] at present
    by_cases first : weight code k m.flags=0
    · rw [first,zero_add] at present
      exact weaken (ih present)
    · obtain ⟨req,eq⟩ := corrected_other corrected m
      have paid : weight code k (CorrectedArchiveFrameCm.request req).other≠0 := by
        intro zero
        exact first (by rw [CofinalNativeSparseWeightsCm.narrow_flag_weight,eq,zero,mul_zero])
      obtain ⟨e,mem,tag⟩ := member code k _ paid
      have hit := archive_entry req mem
      rw [Wave3GCRTParityLabels.code_injective tag] at hit
      exact .archive a m List.mem_cons_self req eq hit paid

end CofinalReachedColumnOriginsCm

#print axioms CofinalReachedColumnOriginsCm.rational_origin
#print axioms CofinalReachedColumnOriginsCm.numeric_origin
#print axioms CofinalReachedColumnOriginsCm.callback_origin
