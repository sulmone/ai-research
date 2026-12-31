/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowMultiRuleFramesCm
public import ReachedNarrowCRTRuleBookCm
public import Batteries.Tactic.OpenPrivate
import all ReachedNarrowCRTArchiveRulesCm
import all PairedBandRuleSemanticsCm
import all PairedPeelingWordCm

@[expose] public section

/-! Pay the original source word and every bulk attachment in the
physical multi-archive rule at the same field specialization. -/
noncomputable section
namespace CofinalCRTMultiRulesCm

open BandArchiveRationalParityCm (Archive)
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateMixedDriverTailCm (Ledger)
open FifthSignedSourceWord (RationalKey)
open PrintedPublicMatrixLayout (entriesValue)
open GuardedPublicDependency (unitOrOne_spec)
open InitialMainSignedRowCm (terms)
open ReachedNarrowCRTLiveSquareCm (read)
open ReachedNarrowCRTFieldProductsCm (atomUnit)
open ReachedNarrowCRTArchiveRulesCm (magnitude prime_unit report_unit)
open ReachedNarrowMultiRuleFramesCm (Multi rules)
open ReachedNarrowCRTRuleBookCm (Paid)
open SignedPeelingSubstitutionCm (value)
open Wave3GCRTArchiveCorrection (atom)
open WideCompletionGateCm (eligible)
open private rawRead atom_residue ordered from ReachedNarrowCRTArchiveRulesCm
open private term_value from PairedBandRuleSemanticsCm
open private local_value from PairedPeelingWordCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 8800000

variable {N k : ℕ} [NeZero N]

private theorem value_of_word (F : Family N k) (j : FieldSlot k) (i : ℕ) (a : Archive)
    (field : a.field=slotID j)
    (unit : IsUnit (PairedPeelingWordCm.residue N (F.proposal j).Q (F.proposal j).r a)) :
    ((value (G:=(ZMod N)ˣ) (read F) (terms a.field i 1 (atom a)) : (ZMod N)ˣ) : ZMod N)=
      (entriesValue (G:=(ZMod N)ˣ) F.keyValue (Wave3GCRTArchiveCorrection.entries a) : ZMod N)*
        PairedPeelingWordCm.residue N (F.proposal j).Q (F.proposal j).r a := by
  have exactAtom := atom_residue F j a field
  have same := term_value (rawRead F) (read F) i a (fun _=>rfl) rfl
  rw [same,local_value,Units.val_mul]
  change _*(atomUnit F ⟨a.field,0,atom a⟩ : ZMod N)=_
  rw [atomUnit,unitOrOne_spec (exactAtom.symm ▸ unit),exactAtom]
  rfl

private theorem prime_values (F : Family N k) (a : Archive) (cutoff y : ℕ)
    (checked : FifthPrintedGateWiring.accepts cutoff y a.rational.factors)
    (rough : ∀ p : ℕ,p.Prime→p ≤ cutoff→¬p∣N) :
    (∀ e∈a.rational.factors,IsUnit (e.1:ZMod N)) ∧
      (∀ e∈a.rational.factors,(F.keyValue (.prime e.1):ZMod N)=e.1) := by
  have units (e : ℕ×ℕ) (seen : e∈a.rational.factors) : IsUnit (e.1:ZMod N) := by
    obtain ⟨prime,fit,_⟩ := checked.2.1 e seen
    exact prime_unit prime (rough e.1 prime fit)
  exact ⟨units,fun e h=>unitOrOne_spec (units e h)⟩

theorem source_word (F : Family N k) (j : FieldSlot k) (i : ℕ) (a : Archive)
    (field : a.field=slotID j) (mode : a.bulk=false)
    (unit : IsUnit ((F.proposal j).Q:ZMod N)) (prime : a.parent.Prime) (roughParent : ¬a.parent∣N)
    (divides : a.parent∣magnitude (F.proposal j).Q (F.proposal j).r a)
    (cutoff : ℕ) (checked : FifthPrintedGateWiring.accepts cutoff
      (magnitude (F.proposal j).Q (F.proposal j).r a/a.parent) a.rational.factors)
    (rough : ∀ p : ℕ,p.Prime→p ≤ cutoff→¬p∣N) :
    value (read F) (terms a.field i 1 (atom a))=F.keyValue (.prime a.parent) := by
  let Q := (F.proposal j).Q
  let r := (F.proposal j).r
  have target := prime_unit (N:=N) prime roughParent
  have positive : 0 < magnitude Q r a := Nat.pos_of_ne_zero (fun h=>by
    have seen := checked.1
    change 0 < magnitude Q r a/a.parent at seen
    simp [h] at seen)
  obtain ⟨factorUnits,values⟩ := prime_values F a cutoff _ checked rough
  have productUnit := report_unit a.rational.factors factorUnits
  have atomOK := (Wave3GCRTArchiveResidue.ordinary a cutoff mode (ordered positive) prime
    divides checked unit target productUnit).1
  have denominator : (F.keyValue (.denominator a.field):ZMod N)=Q := by
    rw [field]
    exact F.denominator_value j unit
  apply Units.val_injective
  rw [value_of_word F j i a field atomOK]
  exact (Wave3GCRTArchiveCorrection.ordinary_word a cutoff mode (ordered positive) prime divides
    checked unit target productUnit F.keyValue F.sign_value denominator values).trans
    (unitOrOne_spec target).symm

theorem bulk_word (F : Family N k) (j : FieldSlot k) (i : ℕ) (a : Archive)
    (field : a.field=slotID j) (mode : a.bulk=true)
    (unit : IsUnit ((F.proposal j).Q:ZMod N))
    (cutoff : ℕ) (checked : FifthPrintedGateWiring.accepts cutoff
      (magnitude (F.proposal j).Q (F.proposal j).r a) a.rational.factors)
    (rough : ∀ p : ℕ,p.Prime→p ≤ cutoff→¬p∣N) :
    value (read F) (terms a.field i 1 (atom a))=1 := by
  obtain ⟨factorUnits,values⟩ := prime_values F a cutoff _ checked rough
  have productUnit := report_unit a.rational.factors factorUnits
  have atomOK := (Wave3GCRTArchiveResidue.bulk a cutoff mode (ordered checked.1)
    checked unit productUnit).1
  have denominator : (F.keyValue (.denominator a.field):ZMod N)=(F.proposal j).Q := by
    rw [field]
    exact F.denominator_value j unit
  apply Units.val_injective
  rw [value_of_word F j i a field atomOK]
  exact Wave3GCRTArchiveCorrection.bulk_word a cutoff mode (ordered checked.1) checked
    unit productUnit F.keyValue F.sign_value denominator values

theorem narrow_rules (F : Family N k) (base : ℕ) (ms : List Multi)
    (source : ∀ m∈ms,∀ i,value (read F) (terms m.source.field i 1 (atom m.source))=
      F.keyValue (.prime m.source.parent))
    (bulk : ∀ m∈ms,∀ a∈m.bulk,∀ i,value (read F) (terms a.field i 1 (atom a))=1) :
    ∀ t∈rules base ms,Paid F t := by
  induction ms generalizing base with
  | nil => simp [rules]
  | cons m rest ih =>
    intro t seen
    rcases List.mem_cons.mp (show t∈m.rule base::rules (base+m.archives.length) rest from seen) with here|later
    · subst t
      exact NarrowOddRuleWordsCm.paid (read F) base m.source m.bulk
        (source m List.mem_cons_self base) (bulk m List.mem_cons_self)
    · exact ih (base+m.archives.length)
        (fun m h=>source m (List.mem_cons_of_mem _ h))
        (fun m h=>bulk m (List.mem_cons_of_mem _ h)) t later

theorem compiled (F : Family N k) (l : Ledger N) (base : ℕ) (ms : List Multi)
    (wire : l.resident.narrow=rules base ms)
    (wide : ∀ t∈eligible l.report l.resident.wide,Paid F t)
    (source : ∀ m∈ms,∀ i,value (read F) (terms m.source.field i 1 (atom m.source))=
      F.keyValue (.prime m.source.parent))
    (bulk : ∀ m∈ms,∀ a∈m.bulk,∀ i,value (read F) (terms a.field i 1 (atom a))=1) :
    ∀ t∈ReachedNarrowCRTLiveSquareCm.rules l,Paid F t := by
  intro t seen
  rw [ReachedNarrowCRTLiveSquareCm.rules,wire] at seen
  exact (List.mem_append.mp seen).elim (wide t) (narrow_rules F base ms source bulk t)

end CofinalCRTMultiRulesCm

#print axioms CofinalCRTMultiRulesCm.source_word
#print axioms CofinalCRTMultiRulesCm.bulk_word
#print axioms CofinalCRTMultiRulesCm.compiled
