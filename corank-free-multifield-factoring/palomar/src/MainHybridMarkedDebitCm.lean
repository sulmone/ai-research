/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridMarkedGateCm
public import MainHybridChildBookCm

@[expose] public section

/-! A reached live nonterminal Main parent obeys Brown's stopped
failure debit with its actual disjoint counters and child reader. -/
noncomputable section
namespace MainHybridMarkedDebitCm

open Finset
open BitTape.Private.Entry (Setting)
open BitYSource.Rank (Request)
open FieldIncidences (Point)
open FifthIncoming (fieldPrimes offsets)
open FifthPrintedGateWiring (accepts incompleteTrees)
open FifthPrintedStoppedSource (rawFromInverse)
open FifthSourceIncidence (pointSlope)
open MainInternalChildLoop (Outcome ordered)
open MainInternalRequestLoop (Word)
open MainInternalDepthFirst (budgetScale)
open RetimedMainCallbackCm (Plan Limits)
open MainHybridFairReaderCm (inner child frame)
open MainHybridFrameDebitCm (failed Prices)
open MainHybridTrialLawCm (RatTape domain code)
open MainHybridMarkedGateCm (rationalPoints ordinaryPoints AlgebraicBudget)
open MainHybridChildBookCm (Book book law)
open RoutedSourceTransaction (algebraicCap candidateCap)
open ReachedProductMeanDraft (avg)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 6200000

variable {N k : ℕ}

structure Local (r : Request N) (s : ZMod r.s.q) (invAlg invRaw : ℕ) (K : Finset Point) : Prop where
  positive : 0 < N
  prime : r.s.q.Prime
  slope : r.s.slope=s.val
  entered : FieldIncidences.isRoot r.F r.s.q s.val
  Q : r.s.Q ∈ fieldPrimes r.s.M
  r₀ : r.s.r ∈ offsets r.s.M
  room : r.params.room=N.size+1
  box : 16≤r.s.M*r.s.V
  base : 8≤r.params.base
  algPos : 0 < invAlg
  rawPos : 0 < invRaw
  clean : K⊆ordinaryPoints r s
  pointBounds : ∀ v∈K, (r.task true v).a≤N^3 ∧ (r.task true v).b≤N^3
  rational : ∀ a, 0<a → a≤N^3 →
    16*(incompleteTrees N r.params.y (MainExecutedRationalGate.report N r.params.y a)).card≤Fintype.card (RatTape r)
  algebraic : AlgebraicBudget r K
  prices : Prices invAlg invRaw (domain r s) (rationalPoints r s) (ordinaryPoints r s) K

private theorem child_count (c : Plan N) (a : Setting k N) (inside : Bool) (h j q : ℕ) (s : ZMod q)
    (debit : (child c a inside h j q s).mean failed ≤ 1/(budgetScale N:ℝ)) :
    budgetScale N*((univ : Finset (Book c a inside h j)).filter
      (fun t => (book c a inside h j q s t).failedFlag=true)).card ≤ Fintype.card (Book c a inside h j) := by
  let inhabited := MainInternalRecursiveExecution.tapeNonempty Bool (MainHybridChildBookCm.depth c a inside h j)
  rw [law,avg] at debit
  have count : (∑ t : Book c a inside h j, failed (book c a inside h j q s t)) =
      (((univ : Finset (Book c a inside h j)).filter
        (fun t => (book c a inside h j q s t).failedFlag=true)).card:ℝ) := by
    unfold failed
    rw [←Finset.sum_filter]
    simp
  rw [count] at debit
  have cp : 0<(Fintype.card (Book c a inside h j):ℝ) := by positivity
  have bp : 0<(budgetScale N:ℝ) := by unfold budgetScale; positivity
  have paid := (div_le_div_iff₀ cp bp).mp debit
  rw [one_mul,mul_comm] at paid
  exact_mod_cast paid

theorem local_debit (c : Plan N) (a : Setting k N) (h j : ℕ)
    (r : Request N) (s : ZMod r.s.q) {invAlg invRaw : ℕ} {K : Finset Point}
    (ready : Local r s invAlg invRaw K)
    (next : ∀ v∈K, ∀ fs, accepts r.params.Y (r.task true v).b fs →
      ∀ q∈ordered r.params.base r.params.bad fs,
        (child c a true h j q (pointSlope q v)).mean failed ≤ 1/(budgetScale N:ℝ)) :
    (frame r a.rh a.grh (child c a true h j) true (rawFromInverse invRaw N)
      (algebraicCap N invAlg) (candidateCap N)).mean failed ≤ 1/(budgetScale N:ℝ) := by
  let inhabited := MainInternalRecursiveExecution.tapeNonempty Bool (MainHybridChildBookCm.depth c a true h j)
  have bounds := MainHybridMarkedGateCm.gates r s ready.prime ready.entered ready.Q ready.r₀ ready.positive
    ready.base ready.room ready.clean (book c a true h j) ready.pointBounds ready.rational ready.algebraic
    (fun v hv fs hf q hq => child_count c a true h j q (pointSlope q v) (next v hv fs hf q hq))
  exact MainHybridFrameDebitCm.debit r a.rh a.grh (child c a true h j) true ready.algPos ready.rawPos
    (code r s true (book c a true h j))
    (MainHybridTrialLawCm.once_mean r a.rh a.grh true s ready.slope ready.prime.pos ready.Q ready.r₀ ready.box
      (child c a true h j) (book c a true h j) (law c a true h j))
    bounds (MainInternalSearchRanks.subset ready.prime s)
    (MainHybridMarkedGateCm.ordinary_subset r s ready.prime ready.Q ready.r₀ ready.entered) ready.clean ready.prices

theorem reached (c : Plan N) (a : Setting k N) (h j q : ℕ) (s : ZMod q)
    (range : q≤2^(c.level (j+1)).bits) (live : 2^(c.level (j+1)).frame.cut < q)
    (regular : (c.cut (j+1)).next ≠ c.schedule.terminal)
    {invAlg invRaw : ℕ} {K : Finset Point}
    (limits : (c.cut (j+1)).limits = ⟨rawFromInverse invRaw N,algebraicCap N invAlg,candidateCap N⟩)
    (ready : Local (c.later a q s h (j+1)) s invAlg invRaw K)
    (next : ∀ v∈K, ∀ fs, accepts (c.later a q s h (j+1)).params.Y ((c.later a q s h (j+1)).task true v).b fs →
      ∀ p∈ordered (c.later a q s h (j+1)).params.base (c.later a q s h (j+1)).params.bad fs,
        (child c a true h (j+1) p (pointSlope p v)).mean failed ≤ 1/(budgetScale N:ℝ)) :
    (inner c a (h+1) j q s).mean failed ≤ 1/(budgetScale N:ℝ) := by
  rw [MainHybridFairReaderCm.inner,ite_eq_left range,ite_eq_right (not_le_of_gt live),ite_eq_right regular,limits]
  apply local_debit c a h (j+1) _ s _ next
  exact ⟨ready.positive,ready.prime,ready.slope,ready.entered,ready.Q,ready.r₀,ready.room,ready.box,ready.base,
    ready.algPos,ready.rawPos,ready.clean,ready.pointBounds,ready.rational,ready.algebraic,ready.prices⟩

end MainHybridMarkedDebitCm

#print axioms MainHybridMarkedDebitCm.reached
