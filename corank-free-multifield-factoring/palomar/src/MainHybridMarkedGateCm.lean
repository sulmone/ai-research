/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridTrialLawCm
public import AuxiliaryExecutedGatePrice
import all AuxiliaryExecutedGatePrice

@[expose] public section

/-! The local marked Main trial uses the rational strip and ordinary
norm cofactor of its actual parent, with a paid child for each clean label. -/
noncomputable section
namespace MainHybridMarkedGateCm

open Finset FifthIncoming
open BitYSource.Rank (Request)
open FieldIncidences (Point candidates)
open MainParentChildIncidences (carrier)
open FifthPrintedGateWiring (accepts misses missesFromTrees incompleteTrees)
open MainInternalChildLoop (Outcome Tape ordered)
open MainInternalRequestLoop (Word)
open FifthSourceIncidence (pointSlope)
open MainHybridTrialLawCm (domain code RatTape AlgTape)
open RoutedSourceTransaction (GateBounds)
open AuxiliaryExecutedGatePrice (orderedSmall childLoop32)
open MainInternalDepthFirst (budgetScale)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 6000000

variable {N : ℕ} {C : Type}

def rationalPoints (r : Request N) (s : ZMod r.s.q) := childBox r.s.q r.params.y r.s.M r.s.V r.s.Q r.s.r s

def ordinaryPoints (r : Request N) (s : ZMod r.s.q) :=
  candidates r.F (carrier r.params.y r.s.M r.s.V r.s.Q r.s.r) r.params.Y r.s.q s.val

theorem ordinary_subset (r : Request N) (s : ZMod r.s.q) (prime : r.s.q.Prime)
    (hq : r.s.Q ∈ fieldPrimes r.s.M) (hr : r.s.r ∈ offsets r.s.M)
    (root : FieldIncidences.isRoot r.F r.s.q s.val) : ordinaryPoints r s ⊆ rationalPoints r s := by
  let primeFact : Fact r.s.q.Prime := ⟨prime⟩
  intro v hv
  unfold ordinaryPoints at hv
  unfold rationalPoints
  rw [MainParentActualCandidates.box s r.F hq hr root]
  simp only [FieldIncidences.candidates,FieldIncidences.parents,mem_filter] at hv
  obtain ⟨⟨inStrip,unit,divisor,_⟩,line⟩ := hv
  exact mem_filter.mpr ⟨inStrip,unit,line,divisor⟩

def AlgebraicBudget (r : Request N) (K : Finset Point) : Prop :=
  ∀ v∈K, 16*(misses N r.params.Y (r.task true v).b (MainHybridTrialLawCm.algebraicBook (r.task true v))).card ≤
    Fintype.card (AlgTape r)

theorem gates (r : Request N) (s : ZMod r.s.q) (prime : r.s.q.Prime) (entered : FieldIncidences.isRoot r.F r.s.q s.val)
    (hq : r.s.Q ∈ fieldPrimes r.s.M) (hr : r.s.r ∈ offsets r.s.M)
    (positive : 0<N) (base : 8≤r.params.base) (room : r.params.room=N.size+1)
    {K : Finset Point} (clean : K ⊆ ordinaryPoints r s) [Fintype C]
    (book : ∀ q : ℕ, ZMod q → C → Outcome N Word)
    (args : ∀ v∈K, (r.task true v).a≤N^3 ∧ (r.task true v).b≤N^3)
    (rational : ∀ a, 0<a → a≤N^3 →
      16*(incompleteTrees N r.params.y (MainExecutedRationalGate.report N r.params.y a)).card ≤
        Fintype.card (RatTape r))
    (algebraic : AlgebraicBudget r K)
    (next : ∀ v∈K, ∀ fs, accepts r.params.Y (r.task true v).b fs → ∀ q∈ordered r.params.base r.params.bad fs,
      budgetScale N*((univ : Finset C).filter (fun t => (book q (pointSlope q v) t).failedFlag=true)).card ≤ Fintype.card C) :
    GateBounds (code r s true book) (rationalPoints r s) (ordinaryPoints r s) K := by
  let primeFact : Fact r.s.q.Prime := ⟨prime⟩
  obtain ⟨rSupport,aSupport,both⟩ := MainInternalNumerical.shape (y:=r.params.y) (V:=r.s.V) (z:=r.params.Y)
    s r.F hq hr entered
  refine ⟨rSupport,?_,fun v hv => (both v (clean hv)).1,?_,?_,?_⟩
  · intro v hv fs accepted
    exact aSupport v hv fs (by simpa [Request.task,BitPrivateInternalInput.norm_eq] using accepted)
  · intro state v hv
    have smooth := (both v (clean hv)).2.1
    have aPos := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers smooth)
    exact (Nat.mul_le_mul_left _ (missesFromTrees N r.params.y
      (MainExecutedRationalGate.report N r.params.y (r.task true v).a) smooth)).trans
      (rational _ aPos (args v hv).1)
  · intro state v g hv _ _
    exact algebraic v hv
  · intro state v g j hv accepted
    let fs := ((code r s true book).algebraic state v g j).factors
    let qs := ordered r.params.base r.params.bad fs
    let call (u : Unit) (q : ℕ) (b : C) := (u,book q (pointSlope q v) b)
    have len : qs.length≤N.size+1 := orderedSmall base accepted (args v hv).2
    have after (q : ℕ) (qMem : q∈qs) (u : Unit) :
        budgetScale N*((univ : Finset C).filter (fun t => (call u q t).2.failedFlag=true)).card ≤ Fintype.card C :=
      next v hv fs accepted q qMem
    have bound := childLoop32 call qs len positive after
    cases state
    revert bound
    rw [←room]
    intro bound
    exact (Nat.mul_le_mul_right _ (by decide : 16≤32)).trans bound

end MainHybridMarkedGateCm

#print axioms MainHybridMarkedGateCm.gates
