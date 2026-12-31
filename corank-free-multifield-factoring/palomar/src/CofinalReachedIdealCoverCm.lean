/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPhysicalIdealCoverCm
public import CofinalNativeTerminalCancellationCm

@[expose] public section

/-! A nonzero terminal flag identifies an actual verified atom in the
same post-peel word. High good primes already cancel, so the observed
slope lies in the finite low-root or bad-prime cover. -/
noncomputable section
namespace CofinalReachedIdealCoverCm

open BitTape
open Finset
open FieldIncidences (Form)
open MainReturnedNormFactors (ValidNorm)
open PhysicalSignedPeelingCm (StampedAtom)
open SignedPeelingSubstitutionCm (Key peel)
open OrderedPhysicalPeelCm (Rule peeled)
open CofinalSignedWordIdealWeightCm (Entries weight value)
open CofinalTypedTerminalAtomCm (Corrected)
open CofinalPhysicalIdealCoverCm (ideal exceptional)
open PhysicalPublicPolynomial (polynomial)
open CofinalSparseTerminalCoverCm (terminal)
open ReachedMixedLedgerCm (Ready)
open WideCompletionGateCm (eligible)

set_option autoImplicit false
set_option maxRecDepth 38500
set_option maxHeartbeats 8400000
set_option synthInstance.maxSize 165000

def Verified {d : ℕ} (field : ℕ) (F : Form d) : Key StampedAtom→Prop
  | .inl _=>True
  | .inr a=>a.field=field → ValidNorm F a.atom

theorem peeled_verified {d : ℕ} (field : ℕ) (F : Form d) (es : Entries) (steps : List (Rule StampedAtom))
    (initial : ∀ e∈es,Verified field F e.1)
    (rules : ∀ r∈steps,∀ e∈r.2,Verified field F e.1) :
    ∀ e∈peel steps es,Verified field F e.1 := by
  induction steps generalizing es with
  | nil=>exact initial
  | cons step rest ih=>
    rcases step with ⟨key,replacement⟩
    rw [peel]
    exact ih _ (SignedPeelingSubstitutionCm.retain key replacement es
      (rules _ List.mem_cons_self) (fun e h _=>initial e h))
      (fun r h=>rules r (List.mem_cons_of_mem _ h))

private theorem nonzero_entry (field p : ℕ) (s : ZMod p) (es : Entries)
    (seen : weight field p s es≠0) :
    ∃ e∈es,value field p s e≠0 := by
  induction es with
  | nil=>exact (seen rfl).elim
  | cons e tail ih=>
    by_cases h : value field p s e=0
    · change value field p s e+weight field p s tail≠0 at seen
      rw [h,zero_add] at seen
      obtain ⟨f,member,hit⟩ := ih seen
      exact ⟨f,List.mem_cons_of_mem _ member,hit⟩
    · exact ⟨e,List.mem_cons_self,h⟩

theorem observed {d : ℕ} (field p : ℕ) (F : Form d) (s : ZMod p) (es : Entries)
    (valid : ∀ e∈es,Verified field F e.1)
    (survives : weight field p s es≠0) :
    ∃ a : StampedAtom,ValidNorm F a.atom ∧ MainWordIdealParity.atom a.atom p s≠0 := by
  obtain ⟨⟨(k|a),exponent⟩,found,present⟩ := nonzero_entry field p s es survives
  · exact (present rfl).elim
  · by_cases same : a.field=field
    · refine ⟨a,valid _ found same,?_⟩
      intro zero
      exact present (by simp [value,same,zero])
    · exact (present (by simp [value,same])).elim

theorem terminal_ideal {N d limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c 0 report limit) (corrected : Corrected c.probes)
    (field p Y : ℕ) (sector : field < 2) (s : ZMod p) (F : Form d)
    (primitive : PhysicalFieldSetup.content F=1) (lead : F (Fin.last d)≠0) (bad : ℤ)
    (badNonzero : bad≠0) (leading : F (Fin.last d)∣bad)
    (mainNorm : ∀ e∈r.signed.entries,Verified field F e.1)
    (substitutions : ∀ step∈eligible report c.wide++c.narrow,∀ e∈step.2,Verified field F e.1)
    (cancel : Y < p → ¬(p:ℤ)∣bad → SparseParityRuns.weight id (ideal field p s) r.expanded.expanded.terms=0)
    (survives : SparseParityRuns.weight id (ideal field p s) r.expanded.expanded.terms≠0) :
    ideal field p s∈terminal field (polynomial F) Y ∨ ideal field p s∈exceptional field (polynomial F) bad := by
  have seen := survives
  rw [show ideal field p s=Wave3GCRTParityLabels.code (CofinalTypedTerminalAtomCm.ideal field p s) from rfl,
    CofinalReachedTerminalWeightsCm.numeric r corrected field sector p s] at seen
  let xs := eligible report c.wide++c.narrow
  have valid : ∀ e∈(peeled r.signed xs).entries,Verified field F e.1 :=
    peeled_verified field F r.signed.entries xs mainNorm substitutions
  obtain ⟨a,h,nonzero⟩ := observed field p F s (peeled r.signed xs).entries valid seen
  exact CofinalPhysicalIdealCoverCm.atom_cover F primitive lead bad badNonzero leading field p Y s a.atom h nonzero
    (fun large=>not_not.mp (fun good=>survives (cancel large good)))

end CofinalReachedIdealCoverCm

#print axioms CofinalReachedIdealCoverCm.peeled_verified
#print axioms CofinalReachedIdealCoverCm.terminal_ideal
