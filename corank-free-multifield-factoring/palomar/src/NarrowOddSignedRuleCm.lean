/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddBulkDictionaryCm
public import CofinalNarrowIdealCoverCm

@[expose] public section

/-! The signed archive combination clears every excess ideal
coordinate, with an exact parity criterion for repeated attachments
or unequal signed multiplicities. -/
noncomputable section
namespace NarrowOddSignedRuleCm

open Finset
open Wave3GCRTParityLabels (Column code weight_append)
open SparseParityRuns (Entry weight)
open CofinalTypedTerminalAtomCm (ideal)
open CofinalNarrowIdealCoverCm (archive_weight fullAtom)
open NarrowOddShellParityCm (odd Attachments restored)
open FifthSourceIncidence (pointSlope)
open MainInternalRecognizedSearch (ledgerExponent)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 37000
set_option maxHeartbeats 8700000
set_option synthInstance.maxSize 162000

abbrev Request := CorrectedArchiveFrameCm.Request
abbrev SignedAtom := ExpandedSignedSplitCm.SignedAtom

def stamped (ordinal : ℕ) (r : Request) (exponent : ℤ) : SignedAtom :=
  (⟨r.archive.field,ordinal,Wave3GCRTArchiveCorrection.atom r.archive⟩,exponent)

def flags (ordinal : ℕ) (r : Request) (exponent : ℤ) : List (Entry Column) :=
  PairedArchiveParityOrdinalCm.flags (stamped ordinal r exponent) (CorrectedArchiveFrameCm.request r)

theorem signed_weight (ordinal : ℕ) (r : Request) (exponent : ℤ) (k : Column) :
    weight code k (flags ordinal r exponent)=
      (exponent:ZMod 2)*weight code k (CorrectedArchiveFrameCm.request r).other := by
  unfold flags PairedArchiveParityOrdinalCm.flags
  change weight code k (if exponent.natAbs%2=0 then [] else (CorrectedArchiveFrameCm.request r).other)=_
  by_cases even : exponent.natAbs%2=0
  · simp only [ite_eq_left even,(MainExpandedAtomParityCm.sign_parity _).mp even,zero_mul,
      SparseParityRuns.weight,List.map_nil,List.sum_nil]
  · have nonzero : (exponent:ZMod 2)≠0 := fun h=>even ((MainExpandedAtomParityCm.sign_parity _).mpr h)
    have one := (BitYSparseCode.bits_cases (exponent:ZMod 2)).resolve_left nonzero
    rw [ite_eq_right even,one,one_mul]

private theorem source (r : Request) (mode : r.archive.bulk=false) (i p : ℕ) (s : ZMod p) (e : ℤ) :
    weight code (ideal r.archive.field p s) (flags i r e)=
      (e:ZMod 2)*(if pointSlope p r.archive.point=s then (ledgerExponent p r.archive.algebraic.factors:ZMod 2) else 0) := by
  rw [signed_weight,archive_weight,ite_eq_left rfl]
  change (e:ZMod 2)*MainWordIdealParity.atom (restored r.archive) p s=_
  rw [NarrowOddShellParityCm.source_weight r.archive mode]

structure Part (lower : ℕ) (src : Request) where
  prime : ℕ
  request : Request
  ordinal : ℕ
  exponent : ℤ
  field : request.archive.field=src.archive.field
  mode : request.archive.bulk=true
  parent : request.archive.parent=prime
  slope : pointSlope prime request.archive.point=pointSlope prime src.archive.point
  bounded : ∀ pe∈request.archive.algebraic.factors,pe.1 ≤ lower

theorem bulk {lower : ℕ} {src : Request} (b : Part lower src) {p : ℕ} (high : lower<p) (s : ZMod p) :
    weight code (ideal src.archive.field p s) (flags b.ordinal b.request b.exponent)=
      if b.prime=p ∧ pointSlope p src.archive.point=s then (b.exponent:ZMod 2) else 0 := by
  rw [signed_weight,archive_weight,ite_eq_left b.field]
  change (b.exponent:ZMod 2)*MainWordIdealParity.atom (restored b.request.archive) p s=_
  rw [NarrowOddShellParityCm.marked_weight src.archive b.request.archive b.prime b.mode b.parent b.slope b.bounded high s]
  split <;> simp

private theorem flat_weight {A : Type} (k : Column) (f : A→List (Entry Column)) (xs : List A) :
    weight code k (xs.flatMap f)=(xs.map (fun a=>weight code k (f a))).sum := by
  induction xs with
  | nil=>rfl
  | cons a rest ih=>rw [List.flatMap_cons,weight_append,List.map_cons,List.sum_cons,ih]

def combined {lower : ℕ} (i : ℕ) (src : Request) (e : ℤ) (bs : List (Part lower src)) :=
  flags i src e ++ bs.flatMap (fun p=>flags p.ordinal p.request p.exponent)

theorem exact_weight {lower : ℕ} (i : ℕ) (src : Request) (mode : src.archive.bulk=false)
    (e : ℤ) (bs : List (Part lower src)) {p : ℕ} (high : lower<p) (s : ZMod p) :
    weight code (ideal src.archive.field p s) (combined i src e bs)=
      if pointSlope p src.archive.point=s then
        (e:ZMod 2)*(ledgerExponent p src.archive.algebraic.factors:ZMod 2) +
          (bs.map fun b=>if b.prime=p then (b.exponent:ZMod 2) else 0).sum
      else 0 := by
  unfold combined
  rw [weight_append,flat_weight,source src mode]
  have each (b : Part lower src) : weight code (ideal src.archive.field p s)
      (flags b.ordinal b.request b.exponent)=
      (if b.prime=p ∧ pointSlope p src.archive.point=s then (b.exponent:ZMod 2) else 0) := bulk b high s
  simp_rw [each]
  by_cases slope : pointSlope p src.archive.point=s
  · simp [slope]
  · simp [slope]

/-- Repeated same-label records add in the binary field. This is the
precise sufficient condition when attaching several records, assigning
unequal exponents, or sharing one lookup result across occurrences. -/
theorem cancels_iff {lower : ℕ} (i : ℕ) (src : Request) (mode : src.archive.bulk=false)
    (e : ℤ) (bs : List (Part lower src)) {p : ℕ} (high : lower<p) :
    (∀ s : ZMod p,weight code (ideal src.archive.field p s) (combined i src e bs)=0) ↔
      (bs.map fun b=>if b.prime=p then (b.exponent:ZMod 2) else 0).sum=
        (e:ZMod 2)*(ledgerExponent p src.archive.algebraic.factors:ZMod 2) := by
  have same : ∀ a b : ZMod 2,a+b=0 ↔ b=a := by
    intro a b
    rcases BitYSparseCode.bits_cases a with rfl|rfl <;>
      rcases BitYSparseCode.bits_cases b with rfl|rfl <;> decide
  constructor
  · intro all
    have on := all (pointSlope p src.archive.point)
    rw [exact_weight i src mode e bs high,ite_eq_left rfl] at on
    exact (same _ _).mp on
  · intro balanced slope
    rw [exact_weight i src mode e bs high]
    by_cases chosen : pointSlope p src.archive.point=slope
    · rw [ite_eq_left chosen]
      exact (same _ _).mpr balanced
    · rw [ite_eq_right chosen]

def canonicalPart {lower : ℕ} (src : Request) (bs : Attachments lower src.archive)
    (requests : (odd lower src.archive)→Request)
    (stays : ∀ q,(requests q).archive=bs.atPrime q)
    (ordinals : (odd lower src.archive)→ℕ) (e : ℤ) (q : odd lower src.archive) : Part lower src where
  prime := q.val
  request := requests q
  ordinal := ordinals q
  exponent := e
  field := by rw [stays]; exact bs.field q
  mode := by rw [stays]; exact bs.mark q
  parent := by rw [stays]; exact bs.parent q
  slope := by rw [stays]; exact bs.slope q
  bounded := by rw [stays]; exact bs.bounded q

theorem canonical {lower : ℕ} (i : ℕ) (src : Request) (mode : src.archive.bulk=false)
    (bs : Attachments lower src.archive) (requests : (odd lower src.archive)→Request)
    (stays : ∀ q,(requests q).archive=bs.atPrime q)
    (ordinals : (odd lower src.archive)→ℕ) (e : ℤ)
    {p : ℕ} (high : lower<p) (s : ZMod p) :
    let parts := (Finset.univ : Finset (odd lower src.archive)).toList.map
      (canonicalPart src bs requests stays ordinals e)
    weight code (ideal src.archive.field p s) (combined i src e parts)=0 := by
  intro parts
  apply ((cancels_iff i src mode e parts high).mpr ?_) s
  change (((Finset.univ : Finset (odd lower src.archive)).toList.map _).map
    (fun b : Part lower src=>if b.prime=p then (b.exponent:ZMod 2) else 0)).sum=_
  rw [List.map_map]
  change ((Finset.univ : Finset (odd lower src.archive)).toList.map
    (fun q=>if q.val=p then (e:ZMod 2) else 0)).sum=_
  rw [Finset.sum_map_toList]
  change (∑ q : odd lower src.archive,if q.val=p then (e:ZMod 2) else 0)=_
  by_cases available : p∈odd lower src.archive
  · let q : odd lower src.archive := ⟨p,available⟩
    have one := ((NarrowOddShellParityCm.mem_iff _ _ _).mp available).2
    rw [one,mul_one,Finset.sum_eq_single q]
    · simp [q]
    · intro j _ diff
      have other : j.val≠p := fun same=>diff (Subtype.ext same)
      simp [other]
    · simp
  · have zero : (ledgerExponent p src.archive.algebraic.factors:ZMod 2)=0 := by
      rcases BitYSparseCode.bits_cases (ledgerExponent p src.archive.algebraic.factors:ZMod 2) with h|h
      · exact h
      · exact (available ((NarrowOddShellParityCm.mem_iff _ _ _).mpr ⟨high,h⟩)).elim
    rw [zero,mul_zero]
    apply Finset.sum_eq_zero
    intro q _
    have apart : q.val≠p := fun same=>available (same ▸ q.property)
    simp [apart]

end NarrowOddSignedRuleCm

#print axioms NarrowOddSignedRuleCm.exact_weight
#print axioms NarrowOddSignedRuleCm.cancels_iff
#print axioms NarrowOddSignedRuleCm.canonical
