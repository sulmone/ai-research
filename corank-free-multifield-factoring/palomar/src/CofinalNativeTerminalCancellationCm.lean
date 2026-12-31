/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalReachedTerminalWeightsCm
public import CofinalNativeCorrectedArchivesCm

@[expose] public section

/-! Apply whole-word cancellation to the actual imported Wide rule
stream and the physical narrow formatter's canonical fields. -/

noncomputable section
namespace CofinalNativeTerminalCancellationCm

open BitTape
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open PhysicalSignedPeelingCm (StampedAtom)
open OrderedPhysicalPeelCm (Rule)
open InitialMainSignedLedgerCm (ReachedRow)
open ReachedMixedLedgerCm (Ready)
open WideReachedQueueArchiveCm (Item items)
open WideReachedQueueBookCm (Book outcome)
open ReachedNarrowPairRuleFramesCm (Pair rules)
open WideCompletionGateCm (eligible)
open CofinalSignedWordIdealWeightCm (weight)
open CofinalTypedTerminalAtomCm (ideal)
open CofinalNativeCorrectedArchivesCm (GoodRows)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9200000
set_option synthInstance.maxSize 176000

private theorem occurrence {N : ℕ} (field i : ℕ) (ps : List ℕ) (xs : List (Outcome N Word)) :
    ∀ x∈items field i ps xs,x.occurrence=field := by
  induction ps generalizing i xs with
  | nil=>intro x h; cases h
  | cons p ps ih=>
    cases xs with
    | nil=>intro x h; cases h
    | cons o os=>
      intro x h
      change x∈⟨field,i,p,o⟩::items field (i+1) ps os at h
      rcases List.mem_cons.mp h with rfl|later
      · rfl
      · exact ih (i+1) os x later

private theorem eligible_member {A : Type} (report : List Bool) (rs : List A) :
    ∀ r∈eligible report rs,r∈rs := by
  unfold eligible
  split
  · simp
  · exact fun _ h=>h

theorem wide_rules {N W : ℕ} {c : RelaxedDispatchCm.Mount N} (ready : WideDirectCoefficientCm.Ready c W)
    (geometry : RelaxedTerminalParityCm.Geometry c) (leading : c.field.F (Fin.last c.field.d) ∣ c.field.bad)
    (ps : List ℕ) (b : Book c ps) (i : ℕ) (report : List Bool) (field p : ℕ) (s : ZMod p)
    (above : field=1 → p.Prime ∧ c.field.S.base<p ∧ ¬(p:ℤ)∣c.field.bad) :
    ∀ r∈eligible report (WideReachedQueueArchiveCm.rules (items 1 i ps (outcome c ps b))),
      weight field p s r.2=0 := by
  intro r mem
  have emitted := eligible_member report _ r mem
  obtain ⟨x,atItems,eq⟩ := List.mem_filterMap.mp emitted
  have slot := occurrence 1 i ps (outcome c ps b) x atItems
  cases selected : x.reply with
  | failed=>simp [WideReachedQueueArchiveCm.Item.rule,selected] at eq
  | factor d proper=>simp [WideReachedQueueArchiveCm.Item.rule,selected] at eq
  | row w=>
    have same : WideAuxSignedCm.rule x.occurrence x.ordinal x.prime w=r :=
      Option.some.inj (by simpa only [WideReachedQueueArchiveCm.Item.rule,selected] using eq)
    rw [←same]
    by_cases h : field=1
    · obtain ⟨prime,large,good⟩ := above h
      exact CofinalReachedTerminalWeightsCm.exported_wide_zero ready geometry leading ps b i atItems selected field p prime large good s
    · rw [CofinalSignedWordIdealWeightCm.wide,slot,ite_eq_right (Ne.symm h)]

theorem narrow_rules (pairs : List Pair) (base field p : ℕ) (terminal : field < 2) (s : ZMod p)
    (canonical : ∀ x∈pairs,2 ≤ x.source.field ∧ 2 ≤ x.bulk.field) :
    ∀ r∈rules base pairs,weight field p s r.2=0 := by
  induction pairs generalizing base with
  | nil=>intro r h; cases h
  | cons x rest ih=>
    intro r mem
    change r∈x.rule base::rules (base+2) rest at mem
    rcases List.mem_cons.mp mem with rfl|late
    · obtain ⟨a,b⟩ := canonical x List.mem_cons_self
      exact CofinalSignedWordIdealWeightCm.narrow_zero field base p s x (by omega) (by omega)
    · exact ih (base+2) (fun q h=>canonical q (List.mem_cons_of_mem _ h)) r late

theorem main_word {N : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    {limit : ℕ} (r : Ready (N:=N) c 0 report limit)
    (data : PrivateWordProduct.Records) (received : r.source.answer=.row data)
    (field p : ℕ) (s : ZMod p) (above : field=0 → ∀ rec∈data,MainWordIdealParity.word rec.2 p s=0) :
    weight field p s r.signed.entries=0 := by
  have same := r.valid
  rw [ReachedRow.sparse,received] at same
  have original : InitialMainSignedRowCm.signedRow 0 r.source.index data=r.signed :=
    Option.some.inj same
  rw [←original]
  change weight field p s (InitialMainSignedRowCm.entries 0 r.source.index data)=0
  rw [CofinalSignedWordIdealWeightCm.records]
  by_cases h : field=0
  · rw [h,ite_eq_left rfl]
    have all : (data.map (fun rec=>(rec.1.2:ZMod 2)*MainWordIdealParity.word rec.2 p s))=
        data.map (fun _=>0) := List.map_congr_left (fun r mem=>by rw [above h r mem,mul_zero])
    rw [all]
    simp
  · rw [ite_eq_right (Ne.symm h)]

/-- These are exactly the nonzero flags tested by the materialized
sparse row. Whole Main and Wide contributions cancel before ranking. -/
theorem reached {N W limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c 0 report limit) (corrected : GoodRows c.probes.archive)
    {wide : RelaxedDispatchCm.Mount N} (ready : WideDirectCoefficientCm.Ready wide W)
    (geometry : RelaxedTerminalParityCm.Geometry wide) (leading : wide.field.F (Fin.last wide.field.d) ∣ wide.field.bad)
    (ps : List ℕ) (b : Book wide ps) (i : ℕ)
    (wideRead : c.wide=WideReachedQueueArchiveCm.rules (items 1 i ps (outcome wide ps b)))
    (pairs : List Pair) (narrowRead : c.narrow=rules c.probes.base pairs)
    (canonical : ∀ x∈pairs,2 ≤ x.source.field ∧ 2 ≤ x.bulk.field)
    (data : PrivateWordProduct.Records) (mainRead : r.source.answer=.row data)
    (field p : ℕ) (terminal : field < 2) (s : ZMod p)
    (mainHigh : field=0 → ∀ rec∈data,MainWordIdealParity.word rec.2 p s=0)
    (wideHigh : field=1 → p.Prime ∧ wide.field.S.base<p ∧ ¬(p:ℤ)∣wide.field.bad) :
    SparseParityRuns.weight id (Wave3GCRTParityLabels.code (ideal field p s)) r.expanded.expanded.terms=0 := by
  apply CofinalReachedTerminalWeightsCm.cancelled r
    (CofinalNativeCorrectedArchivesCm.resident c.probes corrected) field terminal p s
  · exact main_word r data mainRead field p s mainHigh
  · rw [wideRead]
    exact wide_rules ready geometry leading ps b i report field p s wideHigh
  · rw [narrowRead]
    exact narrow_rules pairs c.probes.base field p terminal s canonical

end CofinalNativeTerminalCancellationCm

#print axioms CofinalNativeTerminalCancellationCm.wide_rules
#print axioms CofinalNativeTerminalCancellationCm.main_word
#print axioms CofinalNativeTerminalCancellationCm.reached
