/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTFieldProductsCm
public import ReachedNarrowCRTLiveSquareCm
public import Batteries.Tactic.OpenPrivate
import all ReachedSignedEndpointCm

@[expose] public section

/-! Preserve atom evidence through the ordered substitutions and
the actual sparse dependency's field packet selection. -/
noncomputable section
namespace CofinalCRTPeeledAtomSupportCm

open BitTape BitXCode
open NativeMixedLedger (Family FieldSlot slotID)
open PrivateMixedDriverTailCm (Ledger)
open SignedPeelingSubstitutionCm (Entry Key peel)
open OrderedPhysicalPeelCm (Rule)
open PhysicalSignedPeelingCm (StampedAtom)
open SelectedRationalRootsCm (chosen)
open ExpandedSignedSplitCm (atomPart)
open SelectedExpandedFieldCm (selected fieldAtoms)
open ExpandedSignedFieldPacketCm (occurrences)
open ReachedNarrowCRTFieldProductsCm (residue)
open private chosenMap from ReachedSignedEndpointCm

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 7800000

theorem preserved {Atom : Type} (P : Key Atom→Prop) (steps : List (Rule Atom)) (row : List (Entry Atom))
    (original : ∀ e∈row,P e.1) (replacement : ∀ t∈steps,∀ e∈t.2,P e.1) :
    ∀ e∈peel steps row,P e.1 := by
  induction steps generalizing row with
  | nil => exact original
  | cons t ts ih =>
    rw [peel]
    exact ih _ (SignedPeelingSubstitutionCm.retain t.1 t.2 row
      (replacement t List.mem_cons_self) (fun e h _=>original e h))
      (fun r hr=>replacement r (List.mem_cons_of_mem _ hr))

def atomTest (P : StampedAtom→Prop) : Key StampedAtom→Prop := Sum.elim (fun _=>True) P

theorem selected_entries {N : ℕ} (l : Ledger N) (reply : Pick.Answer)
    (P : StampedAtom→Prop)
    (original : ∀ r∈chosen l.retained reply,∀ e∈r.signed.entries,atomTest P e.1)
    (replacement : ∀ rule∈ReachedNarrowCRTLiveSquareCm.rules l,∀ e∈rule.2,atomTest P e.1) :
    ∀ field o,o∈occurrences (selected l.signed field reply) → P o.1 := by
  intro field o seen
  obtain ⟨atom,source,replicated⟩ := List.mem_flatMap.mp seen
  have eq := (List.mem_replicate.mp replicated).2
  subst o
  obtain ⟨signedRow,resident,inPart⟩ := List.mem_flatMap.mp source
  unfold PrivateMixedDriverTailCm.Ledger.signed at resident
  rw [chosenMap] at resident
  obtain ⟨r,selectedRow,rfl⟩ := List.mem_map.mp resident
  have inAtoms := (List.mem_filter.mp inPart).1
  obtain ⟨e,occurs,emitted⟩ := List.mem_filterMap.mp inAtoms
  have retained := preserved (atomTest P) (ReachedNarrowCRTLiveSquareCm.rules l) r.signed.entries
    (original r selectedRow) replacement
  have inWord : e∈peel (ReachedNarrowCRTLiveSquareCm.rules l) r.signed.entries := occurs
  have atomEvidence := retained e inWord
  obtain ⟨key,power⟩ := e
  cases key with
  | inl k => cases emitted
  | inr old =>
    have same : (old,power)=atom := Option.some.inj emitted
    exact congrArg Prod.fst same ▸ atomEvidence

theorem units {N k : ℕ} [NeZero N] (F : Family N k) (l : Ledger N) (reply : Pick.Answer)
    (original : ∀ r∈chosen l.retained reply,∀ a e,
      (Sum.inr a,e)∈r.signed.entries → IsUnit (residue F a))
    (replacement : ∀ rule∈ReachedNarrowCRTLiveSquareCm.rules l,∀ a e,
      (Sum.inr a,e)∈rule.2 → IsUnit (residue F a)) :
    ∀ field o,o∈occurrences (selected l.signed field reply) → IsUnit (residue F o.1) := by
  refine selected_entries l reply (fun a=>IsUnit (residue F a)) ?_ ?_
  · intro r chosenRow
    rintro ⟨(rational|atom),power⟩ h
    · exact True.intro
    · exact original r chosenRow atom power h
  · intro rule seen
    rintro ⟨(rational|atom),power⟩ h
    · exact True.intro
    · exact replacement rule seen atom power h


theorem main_units {N k : ℕ} [NeZero N] (F : Family N k) (j : FieldSlot k) (l : Ledger N)
    (r : ReachedMixedLedgerCm.Ready (N:=N) l.resident l.windows.field l.report l.peelLimit)
    (field : l.windows.field=slotID j)
    (receipt : ReachedNarrowCRTLiveSquareCm.MainReceipt F j r.source) :
    ∀ atom power,(Sum.inr atom,power)∈r.signed.entries → IsUnit (residue F atom) := by
  intro atom power seen
  have input : r.source.sparse l.windows.field=
      some (InitialMainSignedRowCm.signedRow (slotID j) r.source.index receipt.records) := by
    simp only [InitialMainSignedLedgerCm.ReachedRow.sparse,field,receipt.saved]
  have signed := Option.some.inj (r.valid.symm.trans input)
  rw [signed] at seen
  change (Sum.inr atom,power)∈InitialMainSignedRowCm.entries (slotID j) r.source.index receipt.records at seen
  obtain ⟨row,present,part⟩ := List.mem_flatMap.mp seen
  obtain ⟨a,found,entry⟩ := List.mem_flatMap.mp part
  simp only [InitialMainSignedRowCm.terms,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at entry
  rcases entry with wrong | wrong | factors | exactAtom
  · cases wrong
  · cases wrong
  · obtain ⟨pe,_,wrong⟩ := List.mem_map.mp factors
    cases wrong
  · have stamped := congrArg Prod.fst exactAtom
    cases stamped
    exact (receipt.units row present a found).1

end CofinalCRTPeeledAtomSupportCm

#print axioms CofinalCRTPeeledAtomSupportCm.preserved
#print axioms CofinalCRTPeeledAtomSupportCm.units
#print axioms CofinalCRTPeeledAtomSupportCm.main_units
