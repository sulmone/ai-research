/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedMixedLedgerCm
import all ReachedMixedLedgerCm

@[expose] public section

/-! Relate the numeric post-peel sparse flags to the weight of the
actual typed Main, wide and narrow parity callback. -/

noncomputable section
namespace CofinalNativeSparseWeightsCm

open BitTape
open SparseParityRuns (Entry weight)
open Wave3GCRTParityLabels (Column code rational isAlgebraic weight_append)
open ExpandedSignedSplitCm (SignedAtom)
open ReachedMixedLedgerCm (Ready)

set_option autoImplicit false
set_option maxRecDepth 32500
set_option maxHeartbeats 6800000

theorem encoded_weight (k : Column) (entries : List (Entry Column)) :
    weight id (code k) (MainExpandedFlagsCm.terms entries)=weight code k entries := by
  simp only [weight,MainExpandedFlagsCm.terms,List.map_map,Function.comp_def,id_eq]

private theorem absent {X : Type} (code : X→ℕ) (k : X) (entries : List (Entry X))
    (different : ∀ e∈entries,code e.1≠code k) : weight code k entries=0 := by
  unfold weight
  have all : (entries.map (fun e=>if code e.1=code k then e.2 else 0))=entries.map (fun _=>0) :=
    List.map_congr_left (fun e mem=>ite_eq_right (different e mem))
  rw [all]
  simp

private theorem rational_zero (k : Column) (alg : isAlgebraic k) (entries : List LiteralPublicRational.Entry) :
    weight id (code k) (ExpandedSignedParityCm.rationalTerms entries)=0 := by
  apply absent
  intro e mem eq
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
  rcases x with ⟨key, value⟩
  have same : rational key=k := Wave3GCRTParityLabels.code_injective eq
  rw [←same] at alg
  try unfold Wave3GCRTParityLabels.rational at alg
  unfold isAlgebraic at alg
  cases key <;> exact alg

theorem ideal_weight {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) (i label : ℕ) :
    weight id (code (.ideal i label)) r.expanded.expanded.terms=weight code (.ideal i label) r.terms := by
  change weight id (code (.ideal i label))
    (ExpandedSignedParityCm.rationalTerms _++MainExpandedFlagsCm.terms r.terms)=_
  simp only [weight,List.map_append,List.sum_append,id_eq]
  have no := rational_zero (.ideal i label) trivial
    (ExpandedSignedSplitCm.rationalPart (OrderedPhysicalPeelCm.peeled r.signed
      (WideCompletionGateCm.eligible report c.wide++c.narrow)).entries)
  have encoded := encoded_weight (.ideal i label) r.terms
  unfold weight at no encoded
  simp only [id_eq] at no encoded
  rw [no, zero_add]
  exact encoded

theorem typed_support {N field limit : ℕ} {c : MixedMainFrameCallbackCm.Resident} {report : List Bool}
    (r : Ready (N:=N) c field report limit) (i label : ℕ)
    (flag : code (.ideal i label)∈ExpandedLedgerSurveyCm.row r.expanded) :
    weight code (.ideal i label) r.terms≠0 := by
  change code (.ideal i label)∈0::ExpandedRelationParityCm.keys r.expanded.expanded at flag
  rcases List.mem_cons.mp flag with zero|seen
  · exact ((Wave3GCRTParityLabels.code_positive (.ideal i label)).ne' zero).elim
  · rw [←ideal_weight r i label]
    exact (SparseParityRuns.mem_flags id Function.injective_id _ _).mp seen

theorem narrow_flag_weight {c : MixedExpandedFlagsCm.Resident} {a : SignedAtom}
    (r : MixedExpandedFlagsCm.Narrow c a) (k : Column) :
    weight code k r.flags=(a.2:ZMod 2)*weight code k r.request.other := by
  unfold MixedExpandedFlagsCm.Narrow.flags PairedArchiveParityOrdinalCm.flags
  change weight code k (if a.2.natAbs%2=0 then [] else r.request.other)=_
  by_cases even : a.2.natAbs%2=0
  · rw [ite_eq_left even,(MainExpandedAtomParityCm.sign_parity _).mp even,zero_mul]
    rfl
  · have nonzero : (a.2:ZMod 2)≠0 := fun h=>even ((MainExpandedAtomParityCm.sign_parity _).mpr h)
    have one : (a.2:ZMod 2)=1 := (BitYSparseCode.bits_cases (a.2:ZMod 2)).resolve_left nonzero
    rw [ite_eq_right even,one,one_mul]

/-- Every nonzero numeric ideal flag has a nonzero contribution from
one of the exact callback visits. The converse needs the entire
post-peel sum because equal labels can cancel. -/
theorem route {c : MixedExpandedFlagsCm.Resident} {atoms : List SignedAtom}
    {terms : List (Entry Column)} {work : ℕ} (trace : MixedExpandedFlagsCm.Trace c atoms terms work)
    (k : Column) (present : weight code k terms≠0) :
    (∃ a∈atoms,∃ m : MainExpandedFlagsCm.Mounted c.mixed a,
        weight code k (MainExpandedAtomParityCm.flags m.input)≠0) ∨
    (∃ a∈atoms,∃ n : MixedExpandedFlagsCm.Narrow c a,weight code k n.flags≠0) := by
  induction trace with
  | done=>exact (present rfl).elim
  | main _ _ ready tail ih =>
    rw [weight_append] at present
    by_cases head : weight code k (MainExpandedAtomParityCm.flags ready.input)=0
    · rw [head,zero_add] at present
      rcases ih present with ⟨a,mem,m,hit⟩|⟨a,mem,n,hit⟩
      · exact Or.inl ⟨a,List.mem_cons_of_mem _ mem,m,hit⟩
      · exact Or.inr ⟨a,List.mem_cons_of_mem _ mem,n,hit⟩
    · exact Or.inl ⟨_,List.mem_cons_self,ready,head⟩
  | wide _ _ _ ready tail ih =>
    rw [weight_append] at present
    by_cases head : weight code k (MainExpandedAtomParityCm.flags ready.input)=0
    · rw [head,zero_add] at present
      rcases ih present with ⟨a,mem,m,hit⟩|⟨a,mem,n,hit⟩
      · exact Or.inl ⟨a,List.mem_cons_of_mem _ mem,m,hit⟩
      · exact Or.inr ⟨a,List.mem_cons_of_mem _ mem,n,hit⟩
    · exact Or.inl ⟨_,List.mem_cons_self,ready,head⟩
  | narrow ready tail ih =>
    rw [weight_append] at present
    by_cases head : weight code k ready.flags=0
    · rw [head,zero_add] at present
      rcases ih present with ⟨a,mem,m,hit⟩|⟨a,mem,n,hit⟩
      · exact Or.inl ⟨a,List.mem_cons_of_mem _ mem,m,hit⟩
      · exact Or.inr ⟨a,List.mem_cons_of_mem _ mem,n,hit⟩
    · exact Or.inr ⟨_,List.mem_cons_self,ready,head⟩

end CofinalNativeSparseWeightsCm

#print axioms CofinalNativeSparseWeightsCm.ideal_weight
#print axioms CofinalNativeSparseWeightsCm.typed_support
#print axioms CofinalNativeSparseWeightsCm.narrow_flag_weight
#print axioms CofinalNativeSparseWeightsCm.route
