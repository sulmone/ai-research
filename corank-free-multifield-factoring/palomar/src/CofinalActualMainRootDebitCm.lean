/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainTenSourceQuotaCm

@[expose] public section

/-! Combine the measured clean, ordinary and rational counts with the
checked unmarked gate on the actual first Main request. -/
noncomputable section
namespace CofinalActualMainRootDebitCm

open BitTape Finset
open BitTape.Private.Entry (Setting)
open BitYSource.Rank (Request)
open FifthIncoming
open FifthPrintedGateWiring (accepts misses incompleteTrees)
open FifthPrintedStoppedSource (rawFromInverse)
open FieldIncidences (Point)
open MainTenSourceGateCm (Ready ordinary rational)
open MainTenSourceCleanCm (clean orderedGood)
open MainHybridTrialLawCm (RatTape AlgTape)
open MainHybridFairReaderCm (root child)
open MainHybridFrameDebitCm (failed)
open MainInternalDepthFirst (budgetScale)
open RetimedMainCallbackCm (routes)
open LatePrivateCutoffs (units)
open RoutedSourceTransaction (algebraicCap candidateCap)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 6800000

abbrev A (N : ℕ) := units (3335/10000) N
abbrev I (N : ℕ) := units (3341/10000) N

structure Shape {N : ℕ} (r : Request N) (s : ZMod r.s.q) : Prop where
  positive : 0<N
  same : r.s.q=r.params.p
  prime : r.params.p.Prime
  below : r.params.p<r.s.Q
  slope : s=(r.s.r:ZMod r.s.q)*(r.s.Q:ZMod r.s.q)⁻¹
  storedSlope : r.s.slope=s.val
  field : r.s.Q∈fieldPrimes r.s.M
  address : r.s.r∈offsets r.s.M
  box : 16≤r.s.M*r.s.V
  base : 8≤r.params.base
  room : r.params.room=N.size+1
  fit : r.params.Y≤r.s.V/2

structure Counts {N : ℕ} (r : Request N) (bad : ∀ q : ℕ,ZMod q→Prop)
    (μ rd ad : ℝ) : Prop where
  positive : 0<μ
  adPositive : 0<ad
  alg : 1≤(A N:ℝ)*ad
  raw : 8≤(I N:ℝ)*rd*ad
  cleanLower : μ/4≤((clean r bad).card:ℝ)
  ordinaryUpper : ((ordinary r).card:ℝ)≤3*μ/2
  carrier : ((r.s.V:ℝ)^2/r.params.p)*rd/2≤((rational r).card:ℝ)
  mean : ((rational r).card:ℝ)*ad≤μ

theorem ready {N : ℕ} (r : Request N) (s : ZMod r.s.q) (shape : Shape r s)
    (bad : ∀ q : ℕ,ZMod q→Prop) {μ rd ad : ℝ} (counts : Counts r bad μ rd ad)
    (arguments : ∀ v∈clean r bad,(r.task false v).a≤N^3 ∧ (r.task false v).b≤N^3)
    (rationalPaid : ∀ a, 0<a → a≤N^3 →
      16*(incompleteTrees N r.params.y (MainExecutedRationalGate.report N r.params.y a)).card≤Fintype.card (RatTape r))
    (algebraicPaid : ∀ v∈clean r bad,16*(misses N r.params.Y (r.task false v).b
      (MainHybridTrialLawCm.algebraicBook (r.task false v))).card≤Fintype.card (AlgTape r)) :
    Ready r s (A N) (I N) (clean r bad) := by
  obtain ⟨nonempty,prices⟩ := MainTenSourceQuotaCm.prices r s shape.same shape.slope shape.prime
    shape.field shape.address shape.below bad counts.positive counts.adPositive counts.alg counts.raw
    counts.cleanLower counts.ordinaryUpper counts.carrier counts.mean
  exact ⟨shape.positive,shape.same,shape.prime,shape.below,shape.slope,shape.storedSlope,shape.field,
    shape.address,shape.box,shape.base,shape.room,Nat.pow_pos (by decide),Nat.pow_pos (by decide),
    MainTenSourceCleanCm.subset r bad,nonempty,arguments,rationalPaid,algebraicPaid,prices⟩

theorem reached {N k : ℕ} (B : ℚ) (a : Setting k N) (p : ℕ) :
    let c := MainRetimedMarkedReserveCm.plan N B
    let h := N.size.size
    let j := routes (c.tag p)
    let r := MainHybridReaderCm.withChild (c.first a p) (MainHybridReaderCm.branch c a false h j)
    ∀ (s : ZMod r.s.q) (_shape : Shape r s) (bad : ∀ q : ℕ,ZMod q→Prop) {μ rd ad : ℝ},
      Counts r bad μ rd ad →
      (∀ v∈clean r bad,(r.task false v).a≤N^3 ∧ (r.task false v).b≤N^3) →
      (∀ x, 0<x → x≤N^3 →
        16*(incompleteTrees N r.params.y (MainExecutedRationalGate.report N r.params.y x)).card≤Fintype.card (RatTape r)) →
      (∀ v∈clean r bad,16*(misses N r.params.Y (r.task false v).b
        (MainHybridTrialLawCm.algebraicBook (r.task false v))).card≤Fintype.card (AlgTape r)) →
      (∀ q, q.Prime → q∈MainHybridMarkedCleanCm.keys r → ∀ slope : ZMod q,
        FieldIncidences.isRoot r.F q slope.val → ¬bad q slope →
          (child c a false h j q slope).mean failed≤1/(budgetScale N:ℝ)) →
      (root c a p).mean failed≤1/(budgetScale N:ℝ) := by
  intro c h j r s shape bad μ rd ad counts bounded rationalPaid algebraicPaid children
  have rootPrice : c.root (c.tag p)=⟨rawFromInverse (I N) N,algebraicCap N (A N),candidateCap N⟩ := rfl
  apply MainTenSourceGateCm.reached c a p rootPrice s (ready r s shape bad counts bounded rationalPaid algebraicPaid)
  intro v found fs accepted q known
  obtain ⟨prime,key,isRoot,good⟩ :=
    orderedGood r bad shape.prime shape.field shape.address shape.fit found accepted known
  exact children q prime key _ isRoot good

end CofinalActualMainRootDebitCm

#print axioms CofinalActualMainRootDebitCm.ready
#print axioms CofinalActualMainRootDebitCm.reached
