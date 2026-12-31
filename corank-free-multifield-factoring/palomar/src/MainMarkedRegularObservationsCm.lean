/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedRegularGateCm
public import MainMarkedLateParentPaymentCm

@[expose] public section

/-! Identify the actual ordinary point count and erasure sum of the
mounted regular Main request with their measured same-field terms. -/
noncomputable section
namespace MainMarkedRegularObservationsCm

open FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation (rationalCutoff)
open Wave3GPrivateTenMainInputs (fieldHeight width)
open MainRetimedMarkedReserveCm (plan level)
open MainHybridMarkedGateCm (ordinaryPoints rationalPoints)
open MainParentChildIncidences (tapeForm)
open BitTape.Private.Entry (Setting)

set_option autoImplicit false
set_option maxRecDepth 29500
set_option maxHeartbeats 6200000

variable {N k p : ℕ} [Fact p.Prime]

theorem reached (B : ℚ) (a : Setting k N) (h j : ℕ) (s : ZMod p)
    (geom : MainHybridParityCm.Geometry a) (len : a.s.xs.length=a.s.n+2)
    (mark : marked a.s.Q a.s.r a.s.f s a.s.xs) (mask : ∀ q : ℕ,ZMod q→Prop) :
    let c := plan N B
    let r := c.later a p s h j
    let e := level N B j
    let e' := level N B (j+1)
    let x := PhysicalFiniteSampler.decode (a.s.n+2) a.s.xs
    MainMarkedCountTailCm.count (y:=rationalCutoff N) (cut:=2^e') (M:=fieldHeight N) (V:=width N B e)
      (Q:=a.s.Q) (r:=a.s.r) a.s.f s x=((ordinaryPoints r s).card:ℝ) ∧
    MainMarkedLateParentPaymentCm.loss B N e e' a.s.Q a.s.r a.s.f s a.s.xs mask=MainHybridMarkedCleanCm.loss r s mask ∧
    FieldIncidences.isRoot (BitYSetup.Field.Guard.F a.s) p s.val := by
  intro c r e e' x
  have xRoot := ((FifthIncomingDebit.markSupport a.s.f s mark.1 len).mp mark).2
  have norm := MainParentChildIncidences.onMark a.s.f s a.s.xs len mark
  have same : tapeForm a.s.Q a.s.r a.s.f a.s.xs=BitYSetup.Field.Guard.F a.s := rfl
  have root : FieldIncidences.isRoot (BitYSetup.Field.Guard.F a.s) p s.val := by
    rw [←same,norm]
    exact mark.2.2
  refine ⟨?_,?_,root⟩
  · have got := MainMarkedOrdinaryCountCm.count (y:=rationalCutoff N) (cut:=2^e') (V:=width N B e)
      a.s.f s geom.Q geom.r x xRoot
    change _ = ((FieldIncidences.candidates (tapeForm a.s.Q a.s.r a.s.f a.s.xs)
      (MainParentChildIncidences.carrier (rationalCutoff N) (fieldHeight N) (width N B e) a.s.Q a.s.r)
      (2^e') p s.val).card:ℝ) at got
    change _ = ((FieldIncidences.candidates (BitYSetup.Field.Guard.F a.s)
      (MainParentChildIncidences.carrier (rationalCutoff N) (fieldHeight N) (width N B e) a.s.Q a.s.r)
      (2^e') p s.val).card:ℝ)
    rw [←same]
    exact got
  · unfold MainMarkedLateParentPaymentCm.loss MainHybridMarkedCleanCm.loss MainHybridMarkedCleanCm.keys
    have floor : r.params.base=LatePrivateCutoffs.units B N := c.floor_eq
    rw [same,floor]
    rfl

end MainMarkedRegularObservationsCm

#print axioms MainMarkedRegularObservationsCm.reached
