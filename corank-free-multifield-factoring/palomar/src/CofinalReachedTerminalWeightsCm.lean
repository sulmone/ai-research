/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalTypedTerminalAtomCm
public import CofinalNativeSparseWeightsCm
public import WideDirectReturnedColumnsCm

@[expose] public section

/-! Identify the reached terminal parity total after ordered peeling
with the Main and reached Wide whole-word sums. -/
noncomputable section
namespace CofinalReachedTerminalWeightsCm

open BitTape
open PhysicalSignedPeelingCm (Row StampedAtom)
open SparseParityRuns (Entry)
open Wave3GCRTParityLabels (Column code weight_append)
open CofinalTypedTerminalAtomCm (ideal Corrected)
open CofinalSignedWordIdealWeightCm (Entries value weight)
open MixedExpandedFlagsCm (Resident Trace)
open ExpandedSignedSplitCm (SignedAtom atomPart)
open ReachedMixedLedgerCm (Ready)
open WideCompletionGateCm (eligible)
open OrderedPhysicalPeelCm (Rule peeled)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 8700000
set_option synthInstance.maxSize 172000

def atomSum (field p : ℕ) (s : ZMod p) (as : List SignedAtom) : ZMod 2 :=
  (as.map (fun a=>value field p s (.inr a.1,a.2))).sum

theorem atom_part (field p : ℕ) (s : ZMod p) (es : Entries) :
    atomSum field p s (atomPart es)=weight field p s es := by
  induction es with
  | nil=>rfl
  | cons e rest ih=>
    rcases e with ⟨(k|a),n⟩
    · change atomSum field p s (atomPart rest)=0+weight field p s rest
      rw [zero_add,ih]
    · change value field p s (.inr a,n)+atomSum field p s (atomPart rest)=
        value field p s (.inr a,n)+weight field p s rest
      rw [ih]

theorem traced {c : Resident} (corrected : Corrected c) {atoms : List SignedAtom}
    {terms : List (Entry Column)} {spent : ℕ} (actual : Trace c atoms terms spent)
    (field : ℕ) (terminal : field < 2) (p : ℕ) (s : ZMod p) :
    SparseParityRuns.weight code (ideal field p s) terms=atomSum field p s atoms := by
  induction actual with
  | done=>rfl
  | main _ _ mounted _ ih=>
    simp only [atomSum,List.map_cons,List.sum_cons,weight_append,CofinalTypedTerminalAtomCm.direct,ih]
    rfl
  | wide _ _ _ mounted _ ih=>
    simp only [atomSum,List.map_cons,List.sum_cons,weight_append,CofinalTypedTerminalAtomCm.direct,ih]
    rfl
  | @narrow a rest out spent mount following ih=>
    have apart : a.1.field≠field := by have h := mount.canonical; omega
    simp only [weight_append,CofinalTypedTerminalAtomCm.narrow_zero mount corrected field p terminal s,ih,
      atomSum,List.map_cons,List.sum_cons,value,apart,ite_false,zero_add]

theorem numeric {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) (corrected : Corrected c.probes)
    (i : ℕ) (terminal : i < 2) (p : ℕ) (s : ZMod p) :
    SparseParityRuns.weight id (code (ideal i p s)) r.expanded.expanded.terms=
      weight i p s (peeled r.signed (eligible report c.wide++c.narrow)).entries := by
  change SparseParityRuns.weight id (code (.ideal i (RetainedColumnCodes.label ⟨p,s⟩))) r.expanded.expanded.terms=_
  rw [CofinalNativeSparseWeightsCm.ideal_weight]
  have trace := traced corrected r.reached i terminal p s
  exact trace.trans (atom_part i p s _)

theorem cancelled {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) (corrected : Corrected c.probes)
    (i : ℕ) (terminal : i < 2) (p : ℕ) (s : ZMod p)
    (initial : weight i p s r.signed.entries=0)
    (goodWide : ∀ x∈eligible report c.wide,weight i p s x.2=0)
    (goodNarrow : ∀ x∈c.narrow,weight i p s x.2=0) :
    SparseParityRuns.weight id (code (ideal i p s)) r.expanded.expanded.terms=0 := by
  rw [numeric r corrected i terminal p s]
  change weight i p s (SignedPeelingSubstitutionCm.peel (eligible report c.wide++c.narrow) r.signed.entries)=0
  rw [CofinalSignedWordIdealWeightCm.peel_zero,initial]
  intro step mem
  exact (List.mem_append.mp mem).elim (goodWide step) (goodNarrow step)

theorem exported_wide_zero {N W : ℕ} {c : RelaxedDispatchCm.Mount N}
    (ready : WideDirectCoefficientCm.Ready c W) (geometry : RelaxedTerminalParityCm.Geometry c)
    (leading : c.field.F (Fin.last c.field.d) ∣ c.field.bad) (ps : List ℕ)
    (b : WideReachedQueueBookCm.Book c ps) (i : ℕ) {x : WideReachedQueueArchiveCm.Item N}
    (used : x∈WideReachedQueueArchiveCm.items 1 i ps (WideReachedQueueBookCm.outcome c ps b))
    {w : MainInternalRequestLoop.Word} (kept : x.reply=.row w)
    (field p : ℕ) (prime : p.Prime) (above : c.field.S.base<p) (good : ¬(p:ℤ)∣c.field.bad)
    (s : ZMod p) :
    weight field p s (WideAuxSignedCm.rule x.occurrence x.ordinal x.prime w).2=0 := by
  have no := (WideDirectReturnedColumnsCm.exported ready geometry leading ps b 1 i used kept).2.1 p prime above good s
  rw [CofinalSignedWordIdealWeightCm.wide,no]
  simp

end CofinalReachedTerminalWeightsCm

#print axioms CofinalReachedTerminalWeightsCm.numeric
#print axioms CofinalReachedTerminalWeightsCm.cancelled
#print axioms CofinalReachedTerminalWeightsCm.exported_wide_zero
