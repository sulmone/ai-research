/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowMultiRuleFramesCm
public import CofinalNarrowHighTraceCm
public import CofinalSignedWordIdealWeightCm

@[expose] public section

/-! Read the signed multiarchive rule through the same archive slots used
by the mixed parity callback. Its ideal weights above the lower Narrow
cutoff vanish, including the restored bulk marks. -/
noncomputable section
namespace CofinalMultiRuleColumnWeightCm

open BitTape
open Finset
open BandArchiveRationalParityCm (Archive)
open PhysicalSignedPeelingCm (StampedAtom)
open Wave3GCRTParityLabels (Column code weight_append)
open CofinalTypedTerminalAtomCm (ideal)
open SparseParityRuns (Entry)
open NarrowOddSignedRuleCm (Part flags combined)
open NarrowOddShellParityCm (odd)
open MixedExpandedFlagsCm (Resident)
open CofinalNarrowHighTraceCm (read)
open CofinalFinalPivotWeightsCm (algebraic)
open ExpandedSignedSplitCm (atomPart)
open OrderedPhysicalPeelCm (Rule)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 38500
set_option maxHeartbeats 8800000
set_option synthInstance.maxSize 170000

abbrev Request := CorrectedArchiveFrameCm.Request

def stamp (i : ℕ) (a : Archive) : StampedAtom :=
  ⟨a.field,i,Wave3GCRTArchiveCorrection.atom a⟩

structure Located (c : Resident) (i : ℕ) (r : Request) : Prop where
  field : 2 ≤ r.archive.field
  exactSlot : ∃ bound,∃ fit : ∀ e∈Wave3GCRTParityRow.entries (CorrectedArchiveFrameCm.request r),
    (code e.1).size ≤ bound,
    c.archive[i-c.base]?=some (.archive (CorrectedArchiveFrameCm.request r) bound fit)
  lower : c.base ≤ i
  upper : i<c.wideBase

theorem read_at {c : Resident} {i : ℕ} {r : Request} (hit : Located c i r) (k : Column) :
    CofinalNarrowHighTraceCm.read c k (stamp i r.archive)=SparseParityRuns.weight code k (CorrectedArchiveFrameCm.request r).other := by
  obtain ⟨bound,fit,wire⟩ := hit.exactSlot
  unfold CofinalNarrowHighTraceCm.read CofinalNarrowHighTraceCm.stored
  change SparseParityRuns.weight code k
    (if 2 ≤ r.archive.field then
      match c.archive[i-c.base]? with | some (.archive req _ _)=>req.other | _=>[]
      else [])=_
  rw [ite_eq_left hit.field,wire]

inductive LocatedBulk (c : Resident) (lower : ℕ) (src : Request) :
    ℕ → List Archive → List (Part lower src) → Prop
  | nil (i : ℕ) : LocatedBulk c lower src i [] []
  | cons {i : ℕ} {b : Part lower src} {as : List Archive} {bs : List (Part lower src)}
      (located : Located c i b.request) (ordinal : b.ordinal=i) (unit : b.exponent=1)
      (tail : LocatedBulk c lower src (i+1) as bs) :
      LocatedBulk c lower src i (b.request.archive::as) (b::bs)

structure Reached (c : Resident) (cutoff i : ℕ) (m : ReachedNarrowMultiRuleFramesCm.Multi) where
  source : Request
  exactSource : source.archive=m.source
  ordinary : source.archive.bulk=false
  here : Located c i source
  parts : List (Part cutoff source)
  attached : LocatedBulk c cutoff source (i+1) m.bulk parts
  once : (parts.map Part.prime).Nodup
  allTags : (parts.map Part.prime).toFinset=odd cutoff source.archive

private theorem algebraic_append {A : Type} (f : A→ZMod 2) (xs ys : List (SignedPeelingSubstitutionCm.Entry A)) :
    algebraic f (xs++ys)=algebraic f xs+algebraic f ys := CofinalFinalPivotWeightsCm.append f xs ys

private theorem one (c : Resident) (k : Column) (i : ℕ) (r : Request) (hit : Located c i r) :
    algebraic (CofinalNarrowHighTraceCm.read c k) (NarrowOddRuleWordsCm.words i [r.archive]) =
      SparseParityRuns.weight code k (flags i r 1) := by
  rw [←CofinalNarrowHighTraceCm.projected, NarrowOddRuleWordsCm.reached_atoms]
  change ((1:ℤ):ZMod 2)*CofinalNarrowHighTraceCm.read c k (stamp i r.archive)+0=_
  rw [Int.cast_one,one_mul,add_zero,read_at hit,NarrowOddSignedRuleCm.signed_weight,Int.cast_one,one_mul]

private theorem unit_term (c : Resident) (k : Column) (i : ℕ) (r : Request) (hit : Located c i r) :
    algebraic (CofinalNarrowHighTraceCm.read c k) (InitialMainSignedRowCm.terms r.archive.field i 1
      (Wave3GCRTArchiveCorrection.atom r.archive)) =
      SparseParityRuns.weight code k (flags i r 1) := by
  simpa only [NarrowOddRuleWordsCm.words,List.append_nil] using one c k i r hit

private theorem bulk_read {c : Resident} {lo i : ℕ} {src : Request}
    {as : List Archive} {bs : List (Part lo src)} (mounted : LocatedBulk c lo src i as bs) (k : Column) :
    algebraic (CofinalNarrowHighTraceCm.read c k) (NarrowOddRuleWordsCm.words i as)=
      SparseParityRuns.weight code k (bs.flatMap fun b=>flags b.ordinal b.request b.exponent) := by
  induction mounted with
  | nil => rfl
  | @cons i b as bs here ord unit tail ih =>
    change algebraic (CofinalNarrowHighTraceCm.read c k) (InitialMainSignedRowCm.terms b.request.archive.field i 1
        (Wave3GCRTArchiveCorrection.atom b.request.archive)++NarrowOddRuleWordsCm.words (i+1) as) =
      SparseParityRuns.weight code k (flags b.ordinal b.request b.exponent++
        bs.flatMap fun b=>flags b.ordinal b.request b.exponent)
    rw [algebraic_append,weight_append,unit_term c k i b.request here,ih,ord,unit]

private theorem all_unit {c : Resident} {lo i : ℕ} {src : Request}
    {as : List Archive} {bs : List (Part lo src)} (mounted : LocatedBulk c lo src i as bs) :
    ∀ b∈bs,b.exponent=1 := by
  induction mounted with
  | nil => simp
  | @cons i b as bs here ord unit tail ih =>
    intro item mem
    rcases List.mem_cons.mp mem with rfl|rest
    · exact unit
    · exact ih item rest

private theorem covered_weight {lo : ℕ} {src : Request} (xs : List (Part lo src)) (p : ℕ)
    (noDup : (xs.map Part.prime).Nodup) (unit : ∀ b∈xs,b.exponent=1) :
    (xs.map fun b=>if b.prime=p then (b.exponent:ZMod 2) else 0).sum=
      if p∈xs.map Part.prime then 1 else 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have rest := List.nodup_cons.mp noDup
    have tail := ih rest.2 (fun b h=>unit b (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons,unit a List.mem_cons_self,Int.cast_one,tail]
    by_cases same : a.prime=p
    · have outside : p∉xs.map Part.prime := same ▸ rest.1
      simp [same,outside]
    · simp [same,Ne.symm same]

theorem exact_word {c : Resident} {cutoff i : ℕ} {m : ReachedNarrowMultiRuleFramesCm.Multi}
    (ran : Reached c cutoff i m) (k : Column) :
    algebraic (CofinalNarrowHighTraceCm.read c k) (m.rule i).2=
      SparseParityRuns.weight code k (combined i ran.source 1 ran.parts) := by
  have a := unit_term c k i ran.source ran.here
  have b := bulk_read ran.attached k
  change algebraic (CofinalNarrowHighTraceCm.read c k) (InitialMainSignedRowCm.terms m.source.field i 1
      (Wave3GCRTArchiveCorrection.atom m.source)++NarrowOddRuleWordsCm.words (i+1) m.bulk)=_
  rw [←ran.exactSource,algebraic_append,a,b,combined,weight_append]

private theorem foreign_parts {lo : ℕ} {src : Request} (parts : List (Part lo src))
    (field p : ℕ) (s : ZMod p) (foreign : src.archive.field≠field) :
    SparseParityRuns.weight code (ideal field p s)
      (parts.flatMap (fun b=>flags b.ordinal b.request b.exponent))=0 := by
  induction parts with
  | nil => rfl
  | cons b bs ih =>
    have apart : b.request.archive.field≠field := b.field.symm ▸ foreign
    rw [List.flatMap_cons,weight_append,NarrowOddSignedRuleCm.signed_weight,
      CofinalNarrowIdealCoverCm.archive_weight,ite_eq_right apart,mul_zero,zero_add,ih]

theorem cancels {c : Resident} {cutoff i : ℕ} {m : ReachedNarrowMultiRuleFramesCm.Multi}
    (ran : Reached c cutoff i m) (field p : ℕ) (high : cutoff<p) (s : ZMod p) :
    algebraic (CofinalNarrowHighTraceCm.read c (ideal field p s)) (m.rule i).2=0 := by
  rw [exact_word]
  by_cases same : ran.source.archive.field=field
  · rw [←same]
    apply ((NarrowOddSignedRuleCm.cancels_iff i ran.source ran.ordinary 1 ran.parts high).mpr ?_) s
    rw [covered_weight ran.parts p ran.once (all_unit ran.attached),Int.cast_one,one_mul]
    have tags : p∈ran.parts.map Part.prime ↔ p∈odd cutoff ran.source.archive := by
      rw [←List.mem_toFinset,ran.allTags]
    split_ifs with seen
    · exact ((NarrowOddShellParityCm.mem_iff _ _ _).mp (tags.mp seen)).2.symm
    · rcases BitYSparseCode.bits_cases
        (MainInternalRecognizedSearch.ledgerExponent p ran.source.archive.algebraic.factors:ZMod 2) with z|o
      · exact z.symm
      · exact (seen (tags.mpr ((NarrowOddShellParityCm.mem_iff _ _ _).mpr ⟨high,o⟩))).elim
  · rw [combined,weight_append,NarrowOddSignedRuleCm.signed_weight,CofinalNarrowIdealCoverCm.archive_weight,
      ite_eq_right same,mul_zero,zero_add]
    exact foreign_parts ran.parts field p s same

private theorem word_terminal (as : List Archive) (i field p : ℕ) (s : ZMod p)
    (different : ∀ a∈as,a.field≠field) :
    CofinalSignedWordIdealWeightCm.weight field p s (NarrowOddRuleWordsCm.words i as)=0 := by
  induction as generalizing i with
  | nil => rfl
  | cons a as ih =>
    rw [NarrowOddRuleWordsCm.words,CofinalSignedWordIdealWeightCm.append,
      CofinalSignedWordIdealWeightCm.one,ite_eq_right (different a List.mem_cons_self),zero_add]
    exact ih (i+1) (fun a h=>different a (List.mem_cons_of_mem _ h))

private theorem bulk_field {c : Resident} {lo i : ℕ} {src : Request}
    {as : List Archive} {bs : List (Part lo src)} (mounted : LocatedBulk c lo src i as bs) :
    ∀ a∈as,a.field=src.archive.field := by
  induction mounted with
  | nil => simp
  | @cons i b as bs here ord unit tail ih =>
    intro a mem
    rcases List.mem_cons.mp mem with rfl|seen
    · exact b.field
    · exact ih a seen

theorem terminal_zero {c : Resident} {cutoff i : ℕ} {m : ReachedNarrowMultiRuleFramesCm.Multi}
    (ran : Reached c cutoff i m) {field : ℕ} (terminal : field<2) (p : ℕ) (s : ZMod p) :
    CofinalSignedWordIdealWeightCm.weight field p s (m.rule i).2=0 := by
  apply word_terminal
  intro a seen
  have fieldExact : a.field=ran.source.archive.field := by
    rcases List.mem_cons.mp seen with rfl|later
    · exact (congrArg Archive.field ran.exactSource).symm
    · exact bulk_field ran.attached a later
  have high := ran.here.field
  omega

inductive Run (c : Resident) (cutoff : ℕ) : ℕ→List ReachedNarrowMultiRuleFramesCm.Multi→Prop
  | nil (i : ℕ) : Run c cutoff i []
  | cons {i : ℕ} {m : ReachedNarrowMultiRuleFramesCm.Multi} {tail : List ReachedNarrowMultiRuleFramesCm.Multi}
      (head : Reached c cutoff i m) (rest : Run c cutoff (i+m.archives.length) tail) :
      Run c cutoff i (m::tail)

theorem rule_origin {c : Resident} {cutoff i : ℕ} {ms : List ReachedNarrowMultiRuleFramesCm.Multi}
    (reached : Run c cutoff i ms) (r : Rule StampedAtom)
    (seen : r∈ReachedNarrowMultiRuleFramesCm.rules i ms) :
    ∃ j,∃ m∈ms,Nonempty (Reached c cutoff j m) ∧ r=m.rule j := by
  induction reached with
  | nil => cases seen
  | @cons i m tail hd rest ih =>
    rcases List.mem_cons.mp seen with eq|later
    · exact ⟨i,m,List.mem_cons_self,⟨hd⟩,eq⟩
    · obtain ⟨j,n,there,ok,eq⟩ := ih later
      exact ⟨j,n,List.mem_cons_of_mem _ there,ok,eq⟩

end CofinalMultiRuleColumnWeightCm

#print axioms CofinalMultiRuleColumnWeightCm.exact_word
#print axioms CofinalMultiRuleColumnWeightCm.cancels
#print axioms CofinalMultiRuleColumnWeightCm.terminal_zero
