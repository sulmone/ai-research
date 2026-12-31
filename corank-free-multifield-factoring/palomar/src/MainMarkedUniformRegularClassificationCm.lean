/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedRegularObservationsCm
public import MainMarkedUniformRegularGateCm
public import MainMarkedLateStepCm

@[expose] public section

/-! At a reached regular Main frame, the paid numerical gate turns
a reader failure into the exact own-count or child-erasure flag. -/
noncomputable section
namespace MainMarkedUniformRegularClassificationCm

open BitTape.Private.Entry (Setting)
open MainHybridMarkedGateCm (rationalPoints)
open MainHybridMarkedCleanCm (clean)
open MainRetimedMarkedReserveCm (plan level)
open MainMarkedLateStepCm (own center)
open MainMarkedLateParentPaymentCm (loss)
open MainInternalDepthFirst (budgetScale)
open MainHybridFrameDebitCm (failed)
open CantorPointCountFibres (LPPPointCountFibres)
open FastEllipticTargetOnly (TargetTriples)
open FifthIncomingPublic (marked)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 7600000

theorem implies (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : LPPPointCountFibres)
    {ε : ℝ} (ep : 0 < ε) (models : TargetTriples ε) :
    ∃ cutoff : ℕ,∀ {N k p : ℕ} [Fact p.Prime] (B : ℚ) (a : Setting k N) (h j : ℕ) (s : ZMod p)
      (_geometry : MainHybridParityCm.Geometry a) (_positive : 0 < N) (_len : a.s.xs.length=a.s.n+2)
      (_mark : marked a.s.Q a.s.r a.s.f s a.s.xs) (mask : ∀ q : ℕ,ZMod q→Prop),
    let c := plan N B
    let r := c.later a p s h (j+1)
    let e := level N B (j+1)
    let e' := level N B (j+2)
    let fast := (c.cut (j+1)).fast
    let invAlg := LatePrivateCutoffs.units (MainMarkedCounterBudgetCm.alg B fast) N
    let invRaw := LatePrivateCutoffs.units (MainMarkedCounterBudgetCm.raw B fast) N
    let K := clean r s mask
    let μ := center (N:=N) B e e' a.s.Q a.s.r a.s.f s
    p≤2^(c.level (j+1)).bits → 2^(c.level (j+1)).frame.cut < p →
    (c.cut (j+1)).next≠c.schedule.terminal → 8≤r.params.base → r.params.Y≤r.s.V/2 →
    cutoff≤r.params.base → r.params.base≤r.params.Y → cutoff≤r.params.y → r.params.live=true →
    (∀ q (u : ZMod q), MainHybridMarkedCloseCm.bad c a h (j+1) q u → mask q u) →
    (∀ q (u : ZMod q), NumericalPrimeBands.bad q → mask q u) →
    (∀ v∈K, (r.task true v).a≤N^3 ∧ (r.task true v).b≤N^3) →
    ∀ rd ad : ℝ,0 < ad → 0 < rd → 1≤(invAlg:ℝ)*ad → 8≤(invRaw:ℝ)*rd*ad →
    ((r.s.V:ℝ)^2/r.s.q)*rd/2≤((rationalPoints r s).card:ℝ) → ((rationalPoints r s).card:ℝ)*ad≤μ →
    1/(budgetScale N:ℝ) < (MainHybridFairReaderCm.inner c a (h+1) j p s).mean failed →
    own (N:=N) B e e' a.s.Q a.s.r a.s.f s a.s.xs ∨ μ/4 < loss B N e e' a.s.Q a.s.r a.s.f s a.s.xs mask := by
  obtain ⟨cutoff,gate⟩ := MainMarkedUniformRegularGateCm.reached rh grh lpp ep models
  refine ⟨cutoff,?_⟩
  intro N k p hp B a h j s geometry positive len mark mask c r e e' fast invAlg invRaw K μ range entered regular base gap
    baseMin sub rationalMin live runtime intrinsic args rd ad ad0 rd0 aPay rPay carrier mean rejected
  have prime : p.Prime := Fact.out
  obtain ⟨count,erasure,root⟩ := MainMarkedRegularObservationsCm.reached B a h (j+1) s geometry len mark mask
  by_contra! notClassified
  obtain ⟨good,less⟩ := notClassified
  have ordinary : |((MainHybridMarkedGateCm.ordinaryPoints r s).card:ℝ)-μ|≤μ/2 := by
    rw [←count]
    exact le_of_not_gt (fun fail=>good (Or.inr fail))
  have ordLo : μ/2≤((MainHybridMarkedGateCm.ordinaryPoints r s).card:ℝ) := by
    linarith only [(abs_le.mp ordinary).1]
  have ordHi : ((MainHybridMarkedGateCm.ordinaryPoints r s).card:ℝ)≤3*μ/2 := by
    linarith only [(abs_le.mp ordinary).2]
  have losses : MainHybridMarkedCleanCm.loss r s mask≤μ/4 := by rw [←erasure]; exact less
  exact (not_lt_of_ge (gate B a h j s geometry positive prime root mask range entered regular base gap
    baseMin sub rationalMin live runtime intrinsic args μ rd ad ad0 rd0 aPay rPay ordLo ordHi losses carrier mean)) rejected

end MainMarkedUniformRegularClassificationCm

#print axioms MainMarkedUniformRegularClassificationCm.implies
