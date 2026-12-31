/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTLiveSquareCm
public import PairedBandRuleSemanticsCm
public import Batteries.Tactic.OpenPrivate
import all PairedBandRuleSemanticsCm

@[expose] public section

/-! Interpret the actual matched source and bulk archives in the
resident field used by signed CRT recovery. -/
noncomputable section
namespace ReachedNarrowCRTArchiveRulesCm

open BitTape
open NativeMixedLedger (Family FieldSlot slotID)
open GuardedPublicDependency (unitOrOne_spec)
open BandArchiveRationalParityCm (Archive)
open BandShellRequestsCm (Request)
open PhysicalSignedPeelingCm (StampedAtom)
open OrderedPhysicalPeelCm (Rule)
open SignedPeelingSubstitutionCm (Key value)
open InitialMainSignedRowCm (terms)
open Wave3GCRTArchiveCorrection (atom)
open ReachedNarrowCRTFieldProductsCm (atomUnit slot_exact)
open ReachedNarrowCRTLiveSquareCm (read)
open FifthSignedSourceWord (RationalKey)
open private term_value from PairedBandRuleSemanticsCm
open scoped Classical

set_option maxRecDepth 39000
set_option maxHeartbeats 7400000
set_option synthInstance.maxSize 130000

def rule (i : ℕ) (source bulk : Archive) : Rule StampedAtom :=
  (.prime source.parent,terms source.field i 1 (atom source)++
    terms bulk.field (i+1) 1 (atom bulk))

theorem old_rule (i : ℕ) (p : PairedBandSubstitutionCm.PairReceipt) :
    PairedBandSubstitutionCm.rule i p=rule i p.source p.bulk := by rfl

def magnitude (Q r : ℕ) (a : Archive) := BandCandidateCm.rational Q r a.point

theorem prime_unit {N p : ℕ} (prime : p.Prime) (rough : ¬p∣N) : IsUnit (p : ZMod N) :=
  (ZMod.isUnit_iff_coprime p N).mpr (prime.coprime_iff_not_dvd.mpr rough)

theorem report_unit {N : ℕ} (fs : SmallPart.Factors) (units : ∀ e∈fs,IsUnit (e.1 : ZMod N)) :
    IsUnit (SmallPart.value fs : ZMod N) := by
  induction fs with
  | nil => simp [SmallPart.value]
  | cons head tail ih =>
    obtain ⟨p,e⟩ := head
    change IsUnit ((p^e*SmallPart.value tail : ℕ) : ZMod N)
    rw [Nat.cast_mul,Nat.cast_pow]
    exact ((units (p,e) List.mem_cons_self).pow e).mul
      (ih (fun f hf=>units f (List.mem_cons_of_mem _ hf)))

private theorem ordered {Q r : ℕ} {a : Archive} (positive : 0 < magnitude Q r a) :
    Q*a.point.1≤r*a.point.2 := by
  change 0<r*a.point.2-Q*a.point.1 at positive
  omega

variable {N k : ℕ} [NeZero N]

private def rawRead (F : Family N k) : Key Archive → (ZMod N)ˣ :=
  Sum.elim F.keyValue (fun a=>atomUnit F ⟨a.field,0,atom a⟩)

omit [NeZero N] in
private theorem atom_residue (F : Family N k) (j : FieldSlot k) (a : Archive)
    (field : a.field=slotID j) :
    ReachedNarrowCRTFieldProductsCm.residue F ⟨a.field,0,atom a⟩ =
      PairedPeelingWordCm.residue N (F.proposal j).Q (F.proposal j).r a := by
  unfold ReachedNarrowCRTFieldProductsCm.residue
  change Wave3GCRTFieldPacketLink.atAtom (F.proposal (ReachedNarrowCRTFieldProductsCm.slot a.field)).m (atom a)=_
  rw [field,slot_exact]
  rfl

theorem paid (F : Family N k) (j : FieldSlot k) (i : ℕ) (source : Request) (bulk : Archive)
    (matched : PairedBandShellCm.Match source bulk)
    (resident : source.archive.field=slotID j)
    (qUnit : IsUnit ((F.proposal j).Q : ZMod N))
    (prime : source.archive.parent.Prime) (targetRough : ¬source.archive.parent∣N)
    (divides : source.archive.parent∣magnitude (F.proposal j).Q (F.proposal j).r source.archive)
    (sourceCut bulkCut : ℕ)
    (sourceReport : FifthPrintedGateWiring.accepts sourceCut
      (magnitude (F.proposal j).Q (F.proposal j).r source.archive/source.archive.parent)
      source.archive.rational.factors)
    (bulkReport : FifthPrintedGateWiring.accepts bulkCut
      (magnitude (F.proposal j).Q (F.proposal j).r bulk) bulk.rational.factors)
    (rough : ∀ p : ℕ,p.Prime → p ≤ max sourceCut bulkCut → ¬p∣N) :
    value (read F) (rule i source.archive bulk).2=F.keyValue (rule i source.archive bulk).1 := by
  let a := source.archive
  let Q := (F.proposal j).Q
  let r := (F.proposal j).r
  have same := PairedBandShellCm.matched_field matched
  have targetUnit := prime_unit (N:=N) prime targetRough
  have sourcePositive : 0 < magnitude Q r a := by
    apply Nat.pos_of_ne_zero
    intro zero
    have h := sourceReport.1
    change 0 < magnitude Q r a/a.parent at h
    simp [zero] at h
  have sourceOrder := ordered sourcePositive
  have bulkOrder := ordered bulkReport.1
  have sourcePrimeUnits (e) (mem : e∈a.rational.factors) : IsUnit (e.1 : ZMod N) := by
    have ⟨p,le,_⟩ := sourceReport.2.1 e mem
    exact prime_unit p (rough e.1 p (le.trans (le_max_left _ _)))
  have bulkPrimeUnits (e) (mem : e∈bulk.rational.factors) : IsUnit (e.1 : ZMod N) := by
    have ⟨p,le,_⟩ := bulkReport.2.1 e mem
    exact prime_unit p (rough e.1 p (le.trans (le_max_right _ _)))
  have aUnit := report_unit a.rational.factors sourcePrimeUnits
  have bUnit := report_unit bulk.rational.factors bulkPrimeUnits
  have aAtom := (Wave3GCRTArchiveResidue.ordinary a sourceCut source.source sourceOrder prime divides
    sourceReport qUnit targetUnit aUnit).1
  have bAtom := (Wave3GCRTArchiveResidue.bulk bulk bulkCut matched.mode bulkOrder bulkReport qUnit bUnit).1
  have sourceRaw : (rawRead F (.inr a) : ZMod N)=PairedPeelingWordCm.residue N Q r a := by
    change (atomUnit F ⟨a.field,0,atom a⟩ : ZMod N)=_
    have eq := atom_residue F j a resident
    rw [atomUnit,unitOrOne_spec (eq.symm ▸ aAtom),eq]
  have bulkRaw : (rawRead F (.inr bulk) : ZMod N)=PairedPeelingWordCm.residue N Q r bulk := by
    change (atomUnit F ⟨bulk.field,0,atom bulk⟩ : ZMod N)=_
    have eq := atom_residue F j bulk (same.trans resident)
    rw [atomUnit,unitOrOne_spec (eq.symm ▸ bAtom),eq]
  have key := F.denominator_value j qUnit
  have denominator : (rawRead F (.inl (.denominator a.field)) : ZMod N)=Q := by
    change (F.keyValue (.denominator a.field) : ZMod N)=Q
    rw [resident]
    exact key
  have primeRead (p : ℕ) (h : IsUnit (p : ZMod N)) : (rawRead F (.inl (.prime p)) : ZMod N)=p :=
    unitOrOne_spec h
  have pairPaid := PairedPeelingWordCm.replacement_value a bulk sourceCut bulkCut source.source matched.mode
    same.symm sourceOrder bulkOrder prime divides sourceReport bulkReport qUnit targetUnit aUnit bUnit
    (rawRead F) F.sign_value denominator
    (fun e h=>primeRead e.1 (sourcePrimeUnits e h))
    (fun e h=>primeRead e.1 (bulkPrimeUnits e h)) sourceRaw bulkRaw (primeRead _ targetUnit)
  have first := term_value (rawRead F) (read F) i a (fun _=>rfl) rfl
  have second := term_value (rawRead F) (read F) (i+1) bulk (fun _=>rfl) rfl
  change value (read F) (rule i a bulk).2 = rawRead F (.inl (.prime a.parent))
  rw [←pairPaid]
  simp only [rule,PairedPeelingWordCm.pair,value,List.map_append,List.prod_append]
  exact congrArg₂ (·*·) first second

end ReachedNarrowCRTArchiveRulesCm

#print axioms ReachedNarrowCRTArchiveRulesCm.paid
