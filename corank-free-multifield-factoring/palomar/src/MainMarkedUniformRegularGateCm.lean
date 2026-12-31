/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedUniformCleanRecognizableCm
public import MainHybridMarkedCloseCm

@[expose] public section

/-! The actual regular Main reader may use a smaller clean set:
erase both failing descendants and the exceptional prime labels
needed by its fast numerical report. -/
noncomputable section
namespace MainMarkedUniformRegularGateCm

open BitTape.Private.Entry (Setting)
open BitYSource.Rank (Request)
open FifthPrintedStoppedSource (rawFromInverse)
open MainInternalDepthFirst (budgetScale)
open MainHybridFrameDebitCm (failed)
open MainHybridMarkedGateCm (rationalPoints ordinaryPoints)
open MainHybridMarkedCleanCm (clean loss)
open MainRetimedMarkedReserveCm (plan)
open RoutedSourceTransaction (algebraicCap candidateCap)
open CantorPointCountFibres (LPPPointCountFibres)
open FastEllipticTargetOnly (TargetTriples)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6900000

theorem reached (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : LPPPointCountFibres)
    {ε : ℝ} (ep : 0 < ε) (models : TargetTriples ε) :
    ∃ cutoff : ℕ,∀ {N k q : ℕ} (B : ℚ) (a : Setting k N) (h j : ℕ) (s : ZMod q)
      (_geometry : MainHybridParityCm.Geometry a) (_positive : 0 < N) (_prime : q.Prime)
      (_mark : FieldIncidences.isRoot (BitYSetup.Field.Guard.F a.s) q s.val)
      (mask : ∀ p : ℕ,ZMod p→Prop),
    let c := plan N B
    let r := c.later a q s h (j+1)
    let fast := (c.cut (j+1)).fast
    let invAlg := LatePrivateCutoffs.units (MainMarkedCounterBudgetCm.alg B fast) N
    let invRaw := LatePrivateCutoffs.units (MainMarkedCounterBudgetCm.raw B fast) N
    let K := clean r s mask
    q≤2^(c.level (j+1)).bits → 2^(c.level (j+1)).frame.cut < q →
    (c.cut (j+1)).next≠c.schedule.terminal → 8≤r.params.base → r.params.Y≤r.s.V/2 →
    cutoff≤r.params.base → r.params.base≤r.params.Y → cutoff≤r.params.y → r.params.live=true →
    (∀ p (u : ZMod p), MainHybridMarkedCloseCm.bad c a h (j+1) p u → mask p u) →
    (∀ p (u : ZMod p), NumericalPrimeBands.bad p → mask p u) →
    (∀ v∈K, (r.task true v).a≤N^3 ∧ (r.task true v).b≤N^3) →
    ∀ μ rd ad : ℝ,0 < ad → 0 < rd → 1≤(invAlg:ℝ)*ad → 8≤(invRaw:ℝ)*rd*ad →
    μ/2≤((ordinaryPoints r s).card:ℝ) → ((ordinaryPoints r s).card:ℝ)≤3*μ/2 →
    loss r s mask≤μ/4 → ((r.s.V:ℝ)^2/r.s.q)*rd/2≤((rationalPoints r s).card:ℝ) →
    ((rationalPoints r s).card:ℝ)*ad≤μ →
    (MainHybridFairReaderCm.inner c a (h+1) j q s).mean failed≤1/(budgetScale N:ℝ) := by
  obtain ⟨cutoff,gate⟩ := MainMarkedUniformCleanRecognizableCm.gates rh grh lpp ep models
  refine ⟨cutoff,?_⟩
  intro N k q B a h j s geometry positive prime mark mask c r fast invAlg invRaw K range entered regular base gap
    baseMin sub rationalMin live runtime intrinsic args μ rd ad ad0 rd0 aPay rPay ordinaryLow ordinaryHigh erased carrier mean
  obtain ⟨rational,algebraic⟩ := gate N r s mask positive baseMin sub rationalMin live prime geometry.Q geometry.r
    mark gap (fun v hv=>(args v hv).2) intrinsic
  have box : 16≤r.s.M*r.s.V := geometry.height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  have cleanLower : μ/4≤(K.card:ℝ) := MainHybridMarkedCleanCm.clean_count r s mask ordinaryLow erased
  have volume : (1:ℝ)≤(r.s.V:ℝ)^2/r.s.q := MainHybridMarkedRankPriceCm.width_volume c a q s h (j+1) prime.pos range
  have prices := MainHybridMarkedRankPriceCm.prices r s prime volume ad0 rd0 aPay rPay cleanLower ordinaryHigh carrier mean
  have ready : MainHybridMarkedDebitCm.Local r s invAlg invRaw K :=
    ⟨positive,prime,rfl,mark,geometry.Q,geometry.r,rfl,box,base,Nat.pow_pos (by decide),Nat.pow_pos (by decide),
      MainHybridMarkedCleanCm.subset r s mask,args,rational,algebraic,prices⟩
  apply MainHybridMarkedDebitCm.reached c a h j q s range entered regular (MainHybridMarkedCloseCm.limits N B (j+1)) ready
  intro v hv fs accepted p needed
  have allowed := (MainHybridMarkedCleanCm.ordered_good r s mask prime geometry.Q geometry.r mark gap hv accepted needed).2.2.2
  exact le_of_not_gt (fun fail=>allowed (runtime p _ fail))

end MainMarkedUniformRegularGateCm

#print axioms MainMarkedUniformRegularGateCm.reached
