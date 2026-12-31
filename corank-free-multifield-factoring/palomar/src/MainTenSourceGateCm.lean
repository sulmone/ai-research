/- SPDX-License-Identifier: MIT -/
/- Portions adapted from the Brown formalization, Copyright (c) 2026 Adam Brown. -/
module

public import MainTenSourceRankCm
public import MainHybridMarkedDebitCm
public import MainTenCounterBudgetCm
public import Batteries.Tactic.OpenPrivate
import all MainHybridMarkedDebitCm

@[expose] public section

/-! The real unmarked Main root charges the padded congruence rank,
complete rational and algebraic reports, and the reached child suffix. -/
noncomputable section
namespace MainTenSourceGateCm

open Finset FifthIncoming FifthOwnRationalPopulation
open FifthChildRationalPopulation (rawBox)
open FifthPrintedGateWiring (accepts acceptsSmooth rawChecks rationalArgument misses incompleteTrees missesFromTrees)
open BitYSource.Rank (Request)
open BitTape.Private.Entry (Setting)
open RetimedMainCallbackCm (Plan routes)
open MainInternalChildLoop (Outcome ordered)
open MainInternalRequestLoop (Word)
open MainInternalDepthFirst (budgetScale)
open MainHybridTrialLawCm (RatTape AlgTape domain code)
open MainHybridFrameDebitCm (failed Prices)
open MainHybridChildBookCm (Book book law)
open MainHybridFairReaderCm (child frame)
open RoutedSourceTransaction (GateBounds algebraicCap candidateCap)
open FifthPrintedStoppedSource (rawFromInverse)
open FieldIncidences (Point)
open AuxiliaryExecutedGatePrice (orderedSmall childLoop32)
open private child_count from MainHybridMarkedDebitCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6800000

theorem rationalVerifiedPoint {y M V p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes M)
    (hr : r∈offsets M) (pQ : p<Q) {v : Point} (hv : v∈rawBox p M V Q r ((r:ZMod p)*(Q:ZMod p)⁻¹))
    (basic : rawChecks v) {L : SmallPart.Factors}
    (checked : accepts y (rationalArgument p Q r v) L) :
    v∈points y M V p Q r := by
  let _ : Fact p.Prime := ⟨pp⟩
  let h := r*v.2-Q*v.1
  let k := rationalArgument p Q r v
  simp only [FifthChildRationalPopulation.rawBox,mem_filter,mem_product] at hv
  with_reducible rcases hv with ⟨⟨av,bv⟩,lt,lo,hi,phase,_⟩
  have q0 : (Q:ZMod p)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr
    (primeCoprime pp (fieldPrimeData hQ).1 pQ).symm).ne_zero
  have congruence : (Q:ZMod p)*(v.1:ZMod p)=(r:ZMod p)*(v.2:ZMod p) := by
    rw [phase]
    field_simp [q0]
  have d : p∣h := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp only [h]
    rw [Nat.cast_sub lt.le]
    push_cast
    rw [congruence,sub_self]
  have mul : p*k=h := Nat.mul_div_cancel' d
  have phaseEq : Q*v.1+p*k=r*v.2 := by rw [mul,Nat.add_sub_of_le lt.le]
  have num : k∈nums y M V p := by
    unfold nums tagNumerators SmoothDenominatorMarginal.numerators
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,acceptsSmooth checked,Nat.coprime_one_right _⟩
    · apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide : 0<16) pp.pos)).mpr
      have e : k*(16*p)=16*h := by rw [←mul]; ring
      rw [e]
      omega
    · apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<8) pp.pos)).mpr
      have e : k*(8*p)=8*h := by rw [←mul]; ring
      rw [e]
      exact hi
  have r1 : 1≤r := by have m := (mem_Ioc.mp hr).1; omega
  have aa : v.1<r*V+1 := by
    have b := (Nat.mul_le_mul_right V r1)
    rw [one_mul] at b
    exact ((mem_range.mp av).trans_le b).trans (Nat.lt_succ_self _)
  unfold points FifthOwnRationalPopulation.dens RationalPointInverse.raw
  apply Finset.mem_filter.mpr
  simp only [childDenominators,PhysicalRationalHistogram.numerator]
  have bp : v.2.Prime := basic.1
  dsimp only [k,rationalArgument] at num phaseEq
  with_reducible
    exact ⟨mem_product.mpr ⟨mem_range.mpr aa,mem_filter.mpr ⟨bv,bp⟩⟩,num,phaseEq,Subsingleton.elim _ _⟩


variable {N k : ℕ}

def rational (r : Request N) : Finset Point := points r.params.y r.s.M r.s.V r.params.p r.s.Q r.s.r

def ordinary (r : Request N) : Finset Point :=
  (rational r).filter fun v=>SmoothIntervals.smooth r.params.Y (FieldIncidences.norm r.F v)

structure Ready (r : Request N) (s : ZMod r.s.q) (A I : ℕ) (K : Finset Point) : Prop where
  positive : 0<N
  q : r.s.q=r.params.p
  prime : r.params.p.Prime
  below : r.params.p<r.s.Q
  slope : s=(r.s.r:ZMod r.s.q)*(r.s.Q:ZMod r.s.q)⁻¹
  storedSlope : r.s.slope=s.val
  Q : r.s.Q∈fieldPrimes r.s.M
  address : r.s.r∈offsets r.s.M
  box : 16≤r.s.M*r.s.V
  base : 8≤r.params.base
  room : r.params.room=N.size+1
  algebraicPositive : 0<A
  rawPositive : 0<I
  readyPoints : K⊆ordinary r
  nonempty : (rational r).Nonempty
  argumentBounds : ∀ v∈K,(r.task false v).a≤N^3 ∧ (r.task false v).b≤N^3
  rationalPaid : ∀ a,0<a → a≤N^3 →
    16*(incompleteTrees N r.params.y (MainExecutedRationalGate.report N r.params.y a)).card≤Fintype.card (RatTape r)
  algebraicPaid : ∀ v∈K,16*(misses N r.params.Y (r.task false v).b
    (MainHybridTrialLawCm.algebraicBook (r.task false v))).card≤Fintype.card (AlgTape r)
  prices : Prices A I (domain r s) (rational r) (ordinary r) K

theorem local_debit (c : Plan N) (a : Setting k N) (h j : ℕ)
    (r : Request N) (s : ZMod r.s.q) {A I : ℕ} {K : Finset Point}
    (ready : Ready r s A I K)
    (next : ∀ v∈K,∀ fs,accepts r.params.Y (r.task false v).b fs →
      ∀ q∈ordered r.params.base r.params.bad fs,
        (child c a false h j q (FifthSourceIncidence.pointSlope q v)).mean failed≤1/(budgetScale N:ℝ)) :
    (frame r a.rh a.grh (child c a false h j) false (rawFromInverse I N)
      (algebraicCap N A) (candidateCap N)).mean failed≤1/(budgetScale N:ℝ) := by
  let inhabited := MainInternalRecursiveExecution.tapeNonempty Bool (MainHybridChildBookCm.depth c a false h j)
  let C := Book c a false h j
  let S := code r s false (book c a false h j)
  have d : domain r s = rawBox r.params.p r.s.M r.s.V r.s.Q r.s.r
      ((r.s.r:ZMod r.params.p)*(r.s.Q:ZMod r.params.p)⁻¹) := by
    rw [ready.slope]
    unfold domain
    rw [ready.q]
  have raw (v : Point) : (r.task false v).a=rationalArgument r.params.p r.s.Q r.s.r v := by
    unfold Request.task rationalArgument
    simp [ready.q]
  have norm (v : Point) : (r.task false v).b=FieldIncidences.norm r.F v := by
    simp [Request.task,BitPrivateInternalInput.norm_eq]
  have sub : ordinary r⊆rational r := filter_subset _ _
  have good (v : Point) (hv : v∈K) :
      rawChecks v ∧ SmoothIntervals.smooth r.params.y (r.task false v).a ∧
        SmoothIntervals.smooth r.params.Y (r.task false v).b := by
    obtain ⟨inR,sm⟩ := mem_filter.mp (ready.readyPoints hv)
    have point := physical ready.prime.pos ready.Q ready.address inR
    obtain ⟨_,_,primitive,_,hb,e,he,eq⟩ := point
    have rat : rationalArgument r.params.p r.s.Q r.s.r v=e := by
      unfold rationalArgument
      rw [←eq,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ ready.prime.pos]
    rw [raw,rat,norm]
    exact ⟨⟨(denominatorData hb).1,primitive⟩,(tagData ready.prime.pos he).2.2.2.1,sm⟩
  have gates : GateBounds S (rational r) (ordinary r) K := by
    refine ⟨?_,?_,fun v hv=>(good v hv).1,?_,?_,?_⟩
    · intro v hv h fs accepted
      exact rationalVerifiedPoint ready.prime ready.Q ready.address ready.below (d ▸ hv) h (raw v ▸ accepted)
    · intro v hv fs accepted
      exact mem_filter.mpr ⟨hv,acceptsSmooth (norm v ▸ accepted)⟩
    · intro _ v hv
      have sm := (good v hv).2.1
      exact (Nat.mul_le_mul_left _ (missesFromTrees N r.params.y
        (MainExecutedRationalGate.report N r.params.y (r.task false v).a) sm)).trans
        (ready.rationalPaid _ (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm)) (ready.argumentBounds v hv).1)
    · intro _ v _ hv _ _
      exact ready.algebraicPaid v hv
    · intro state v g j' hv accepted
      let fs := ((S.algebraic state v g) j').factors
      let qs := ordered r.params.base r.params.bad fs
      let call (_ : Unit) (q : ℕ) (b : C) := ((),book c a false h j q (FifthSourceIncidence.pointSlope q v) b)
      have len : qs.length≤N.size+1 := orderedSmall ready.base accepted (ready.argumentBounds v hv).2
      have after (q : ℕ) (qMem : q∈qs) (u : Unit) :
          budgetScale N*((univ : Finset C).filter (fun t=>(call u q t).2.failedFlag=true)).card≤Fintype.card C :=
        child_count c a false h j q (FifthSourceIncidence.pointSlope q v) (next v hv fs accepted q qMem)
      have bound := childLoop32 call qs len ready.positive after
      cases state
      revert bound
      rw [←ready.room]
      intro bound
      exact (Nat.mul_le_mul_right _ (by decide : 16≤32)).trans bound
  have rank : rational r⊆domain r s := by
    rw [d]
    exact (MainTenSourceRankCm.strip ready.prime ready.Q ready.address ready.below ready.nonempty).1
  exact MainHybridFrameDebitCm.debit r a.rh a.grh (child c a false h j) false ready.algebraicPositive ready.rawPositive
    S (MainHybridTrialLawCm.once_mean r a.rh a.grh false s ready.storedSlope
      (ready.q.symm ▸ ready.prime.pos) ready.Q ready.address ready.box _ _ (law c a false h j))
    gates rank sub ready.readyPoints ready.prices

theorem reached (c : Plan N) (a : Setting k N) (p : ℕ)
    {A I : ℕ} {K : Finset Point}
    (limits : c.root (c.tag p)=⟨rawFromInverse I N,algebraicCap N A,candidateCap N⟩) :
    let j := routes (c.tag p)
    let h := N.size.size
    let r := MainHybridReaderCm.withChild (c.first a p) (MainHybridReaderCm.branch c a false h j)
    ∀ s : ZMod r.s.q,Ready r s A I K →
    (∀ v∈K,∀ fs,accepts r.params.Y (r.task false v).b fs →
      ∀ q∈ordered r.params.base r.params.bad fs,
        (child c a false h j q (FifthSourceIncidence.pointSlope q v)).mean failed≤1/(budgetScale N:ℝ)) →
    (MainHybridFairReaderCm.root c a p).mean failed≤1/(budgetScale N:ℝ) := by
  intro j h r s ready next
  unfold MainHybridFairReaderCm.root
  rw [limits]
  exact local_debit c a h j r s ready next

end MainTenSourceGateCm

#print axioms MainTenSourceGateCm.reached
