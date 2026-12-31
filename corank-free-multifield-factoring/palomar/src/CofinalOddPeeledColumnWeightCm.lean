/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMultiRuleColumnWeightCm
public import CofinalNativeTerminalCancellationCm
public import CofinalLiveRationalFrontierCm

@[expose] public section

/-! Transfer the whole-word cancellation identities to the numeric flags
of the reached reordered Main/Wide/Narrow sparse row. -/
noncomputable section
namespace CofinalOddPeeledColumnWeightCm

open BitTape
open FieldIncidences (Form)
open MainReturnedNormFactors (ValidNorm)
open PhysicalSignedPeelingCm (StampedAtom)
open ExpandedSignedSplitCm (SignedAtom)
open ReachedMixedLedgerCm (Ready)
open OrderedPhysicalPeelCm (Rule peeled)
open WideCompletionGateCm (eligible)
open CofinalTypedTerminalAtomCm (ideal Corrected)
open Wave3GCRTParityLabels (code)
open CofinalFinalPivotWeightsCm (algebraic localWeight)
open CofinalNarrowHighTraceCm (read)
open CofinalMultiRuleColumnWeightCm (Run)
open ReachedNarrowMultiRuleFramesCm (Multi rules)
open CofinalSparseTerminalCoverCm (terminal)
open CofinalPhysicalIdealCoverCm (exceptional)
open CofinalReachedIdealCoverCm (Verified)
open PhysicalPublicPolynomial (polynomial)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 174000

abbrev Entries := List (SignedPeelingSubstitutionCm.Entry StampedAtom)

def Below (es : Entries) : Prop := ∀ a n,(Sum.inr a,n)∈es → a.field<2

private theorem low_zero (c : MixedExpandedFlagsCm.Resident) (k : Wave3GCRTParityLabels.Column)
    (es : Entries) (low : Below es) : algebraic (read c k) es=0 := by
  induction es with
  | nil => rfl
  | cons v rest ih =>
    have hd : localWeight (read c k) v=0 := by
      rcases v with ⟨(tag|a),exp⟩
      · rfl
      · change (exp:ZMod 2)*read c k a=0
        rw [CofinalNarrowHighTraceCm.lower_zero c k a (low a exp List.mem_cons_self),mul_zero]
    change localWeight (read c k) v+algebraic (read c k) rest=0
    rw [hd,zero_add,ih (fun a n h=>low a n (List.mem_cons_of_mem _ h))]

private theorem peel_zero (f : StampedAtom→ZMod 2) (rs : List (Rule StampedAtom)) (es : Entries)
    (null : ∀ r∈rs,algebraic f r.2=0) :
    algebraic f (SignedPeelingSubstitutionCm.peel rs es)=algebraic f es := by
  induction rs generalizing es with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨key,word⟩
    rw [SignedPeelingSubstitutionCm.peel,ih _ (fun a h=>null a (List.mem_cons_of_mem _ h)),
      CofinalFinalPivotWeightsCm.substitution,null _ List.mem_cons_self,mul_zero,add_zero]

theorem narrow {N limit field cutoff : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit)
    (ms : List Multi) (mounted : Run c.probes cutoff c.probes.base ms)
    (same : c.narrow=rules c.probes.base ms)
    (initial : Below r.signed.entries) (wide : ∀ x∈eligible report c.wide,Below x.2)
    {i p : ℕ} (narrowField : 2 ≤ i) (large : cutoff<p) (s : ZMod p) :
    SparseParityRuns.weight id (code (ideal i p s)) r.expanded.expanded.terms=0 := by
  unfold ideal
  rw [CofinalNarrowHighTraceCm.numeric r i _ narrowField]
  rw [peel_zero,low_zero c.probes _ _ initial]
  intro x seen
  rcases List.mem_append.mp seen with amongWide|amongNarrow
  · exact low_zero c.probes _ _ (wide x amongWide)
  · rw [same] at amongNarrow
    obtain ⟨j,m,_,⟨here⟩,rfl⟩ := CofinalMultiRuleColumnWeightCm.rule_origin mounted x amongNarrow
    exact CofinalMultiRuleColumnWeightCm.cancels here i p large s

theorem terminal {N limit field cutoff : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) (corrected : Corrected c.probes)
    (ms : List Multi) (mounted : Run c.probes cutoff c.probes.base ms)
    (same : c.narrow=rules c.probes.base ms)
    (i p : ℕ) (terminalField : i<2) (s : ZMod p)
    (main : CofinalSignedWordIdealWeightCm.weight i p s r.signed.entries=0)
    (wide : ∀ x∈eligible report c.wide,CofinalSignedWordIdealWeightCm.weight i p s x.2=0) :
    SparseParityRuns.weight id (code (ideal i p s)) r.expanded.expanded.terms=0 := by
  apply CofinalReachedTerminalWeightsCm.cancelled r corrected i terminalField p s main wide
  intro x seen
  rw [same] at seen
  obtain ⟨j,m,_,⟨here⟩,rfl⟩ := CofinalMultiRuleColumnWeightCm.rule_origin mounted x seen
  exact CofinalMultiRuleColumnWeightCm.terminal_zero here terminalField p s

structure Geometry where
  degree : ℕ
  F : Form degree
  primitive : PhysicalFieldSetup.content F=1
  lead : F (Fin.last degree)≠0
  bad : ℤ
  badNonzero : bad≠0
  leading : F (Fin.last degree)∣bad
  probes : ℕ

def Geometry.poly (g : Geometry) := polynomial g.F

def TerminalChecks {N limit field : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) (i : ℕ) (g : Geometry) :=
  (∀ e∈r.signed.entries,Verified i g.F e.1) ∧
    (∀ x∈eligible report c.wide++c.narrow,∀ e∈x.2,Verified i g.F e.1)

theorem terminal_root {N limit field cutoff : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) (corrected : Corrected c.probes)
    (ms : List Multi) (mounted : Run c.probes cutoff c.probes.base ms)
    (same : c.narrow=rules c.probes.base ms)
    (i p Y : ℕ) (g : Geometry) (terminalField : i<2) (s : ZMod p)
    (certified : TerminalChecks r i g)
    (main : p.Prime → Y<p → ¬(p:ℤ)∣g.bad → CofinalSignedWordIdealWeightCm.weight i p s r.signed.entries=0)
    (wide : p.Prime → Y<p → ¬(p:ℤ)∣g.bad → ∀ x∈eligible report c.wide,
      CofinalSignedWordIdealWeightCm.weight i p s x.2=0)
    (present : SparseParityRuns.weight id (code (ideal i p s)) r.expanded.expanded.terms≠0) :
    code (ideal i p s)∈CofinalSparseTerminalCoverCm.terminal i g.poly Y ∨
      code (ideal i p s)∈exceptional i g.poly g.bad := by
  have bit := present
  rw [CofinalReachedTerminalWeightsCm.numeric r corrected i terminalField p s] at bit
  obtain ⟨atom,norm,nonzero⟩ := CofinalReachedIdealCoverCm.observed i p g.F s _
    (CofinalReachedIdealCoverCm.peeled_verified i g.F _ _ certified.1 certified.2) bit
  have prime := (CofinalPhysicalIdealCoverCm.atom_observed g.F atom.atom p s norm nonzero).1
  apply CofinalPhysicalIdealCoverCm.atom_cover g.F g.primitive g.lead g.bad g.badNonzero g.leading
    i p Y s atom.atom norm nonzero
  intro high
  by_contra good
  exact present (terminal r corrected ms mounted same i p terminalField s (main prime high good) (wide prime high good))

theorem narrow_root {g : Geometry} (r : CorrectedArchiveFrameCm.Request)
    (Y p : ℕ) (s : ZMod p) (low : p ≤ Y)
    (norm : ValidNorm g.F (CofinalNarrowIdealCoverCm.fullAtom r))
    (present : SparseParityRuns.weight code (ideal r.archive.field p s) (CorrectedArchiveFrameCm.request r).other≠0) :
    code (ideal r.archive.field p s)∈CofinalSparseTerminalCoverCm.ideals r.archive.field g.poly Y ∨
      code (ideal r.archive.field p s)∈exceptional r.archive.field g.poly g.bad := by
  rw [CofinalNarrowIdealCoverCm.archive_weight,ite_eq_left rfl] at present
  rcases CofinalPhysicalIdealCoverCm.atom_cover g.F g.primitive g.lead g.bad g.badNonzero g.leading
      r.archive.field p Y s (CofinalNarrowIdealCoverCm.fullAtom r) norm present
      (fun high=>(Nat.not_le_of_gt high low).elim) with root|bad
  · rcases Finset.mem_union.mp root with root|rational
    · exact Or.inl root
    · obtain ⟨q,_,eq⟩ := Finset.mem_image.mp rational
      cases Wave3GCRTParityLabels.code_injective eq
  · exact Or.inr bad

end CofinalOddPeeledColumnWeightCm

#print axioms CofinalOddPeeledColumnWeightCm.narrow
#print axioms CofinalOddPeeledColumnWeightCm.terminal_root
#print axioms CofinalOddPeeledColumnWeightCm.narrow_root
