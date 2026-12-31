/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridMarkedCleanCm
public import MainHybridMarkedRankPriceCm
public import MainMarkedCounterBudgetCm

@[expose] public section

/-! Close the reached regular marked reader from measured rational,
ordinary and erased counts on the same resident field. -/
noncomputable section
namespace MainHybridMarkedCloseCm

open BitTape.Private.Entry (Setting)
open FifthPrintedGateWiring (incompleteTrees)
open FifthPrintedStoppedSource (rawFromInverse)
open MainInternalDepthFirst (budgetScale)
open MainHybridFrameDebitCm (failed)
open MainHybridTrialLawCm (RatTape)
open MainHybridMarkedGateCm (rationalPoints ordinaryPoints AlgebraicBudget)
open MainHybridMarkedCleanCm (clean loss)
open MainRetimedMarkedReserveCm (plan)
open RoutedSourceTransaction (algebraicCap candidateCap)

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 6200000

variable {N k : ℕ}

def bad (c : RetimedMainCallbackCm.Plan N) (a : Setting k N) (h j q : ℕ) (s : ZMod q) : Prop :=
  1/(budgetScale N:ℝ) < (MainHybridFairReaderCm.child c a true h j q s).mean failed

theorem limits (N : ℕ) (B : ℚ) (j : ℕ) :
    ((plan N B).cut j).limits =
      ⟨rawFromInverse (LatePrivateCutoffs.units (MainMarkedCounterBudgetCm.raw B ((plan N B).cut j).fast) N) N,
        algebraicCap N (LatePrivateCutoffs.units (MainMarkedCounterBudgetCm.alg B ((plan N B).cut j).fast) N),
        candidateCap N⟩ := by
  unfold plan MainTenQuotaNumeralsCm.numbered MainMarkedCounterBudgetCm.raw MainMarkedCounterBudgetCm.alg
  dsimp only
  split <;> simp [*,MainTenQuotaNumeralsCm.fast,MainTenQuotaNumeralsCm.ordinary]

theorem reached (B : ℚ) (a : Setting k N) (h j q : ℕ) (s : ZMod q)
    (geometry : MainHybridParityCm.Geometry a) (positive : 0<N) (prime : q.Prime)
    (mark : FieldIncidences.isRoot (BitYSetup.Field.Guard.F a.s) q s.val) :
    let c := plan N B
    let r := c.later a q s h (j+1)
    let fast := (c.cut (j+1)).fast
    let invAlg := LatePrivateCutoffs.units (MainMarkedCounterBudgetCm.alg B fast) N
    let invRaw := LatePrivateCutoffs.units (MainMarkedCounterBudgetCm.raw B fast) N
    let K := clean r s (bad c a h (j+1))
    q≤2^(c.level (j+1)).bits → 2^(c.level (j+1)).frame.cut<q →
    (c.cut (j+1)).next≠c.schedule.terminal → 8≤r.params.base → r.params.Y≤r.s.V/2 →
    (∀ v∈K, (r.task true v).a≤N^3 ∧ (r.task true v).b≤N^3) →
    (∀ x, 0<x → x≤N^3 →
      16*(incompleteTrees N r.params.y (MainExecutedRationalGate.report N r.params.y x)).card≤Fintype.card (RatTape r)) →
    AlgebraicBudget r K → ∀ μ rd ad : ℝ,
    0<ad → 0<rd → 1≤(invAlg:ℝ)*ad → 8≤(invRaw:ℝ)*rd*ad →
    μ/2≤((ordinaryPoints r s).card:ℝ) → ((ordinaryPoints r s).card:ℝ)≤3*μ/2 → loss r s (bad c a h (j+1))≤μ/4 →
    ((r.s.V:ℝ)^2/r.s.q)*rd/2≤((rationalPoints r s).card:ℝ) →
    ((rationalPoints r s).card:ℝ)*ad≤μ →
    (MainHybridFairReaderCm.inner c a (h+1) j q s).mean failed≤1/(budgetScale N:ℝ) := by
  intro c r fast invAlg invRaw K range entered regular base gap args gate alg μ rd ad ad0 rd0 aPay rPay
    ordinaryLow ordinaryHigh erased carrier mean
  have box : 16≤r.s.M*r.s.V := geometry.height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have cleanLower : μ/4≤(K.card:ℝ) := MainHybridMarkedCleanCm.clean_count r s _ ordinaryLow erased
  have volume : (1:ℝ)≤(r.s.V:ℝ)^2/r.s.q := MainHybridMarkedRankPriceCm.width_volume c a q s h (j+1) prime.pos range
  have prices := MainHybridMarkedRankPriceCm.prices r s prime volume ad0 rd0 aPay rPay cleanLower ordinaryHigh carrier mean
  have ready : MainHybridMarkedDebitCm.Local r s invAlg invRaw K :=
    ⟨positive,prime,rfl,mark,geometry.Q,geometry.r,rfl,box,base,Nat.pow_pos (by decide),Nat.pow_pos (by decide),
      MainHybridMarkedCleanCm.subset r s _,args,gate,alg,prices⟩
  apply MainHybridMarkedDebitCm.reached c a h j q s range entered regular (limits N B (j+1)) ready
  intro v hv fs accepted p needed
  exact le_of_not_gt (MainHybridMarkedCleanCm.ordered_good r s _ prime geometry.Q geometry.r mark gap hv accepted needed).2.2.2

end MainHybridMarkedCloseCm

#print axioms MainHybridMarkedCloseCm.reached
