/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GroupedAuxTargetLossCm
public import NarrowCensusCensorCm

@[expose] public section

/-! Pay the census cap, the unit guard, and address exhaustion
before applying coefficient and group amplification. -/
noncomputable section
namespace GroupedAuxCensoredMissCm

open Filter Real FiniteExpectation FifthIncoming IntegerInputScales
open FairStoppedSuffix.Reader
open GroupedAuxFairCm (Address Coefficients selected hit group)
open scoped Classical

set_option maxRecDepth 29500
set_option maxHeartbeats 5100000

private theorem guard {A : Type} (P : Law A) (good unit : A → Prop) :
    P.prob good ≤ P.prob (fun a=>good a ∧ unit a)+P.prob (fun a=>¬unit a) := by
  unfold Law.prob
  rw [←P.mean_add]
  apply P.mono
  intro a _
  by_cases g : good a <;> by_cases u : unit a <;> simp [g,u]

theorem address {N M n m b : ℕ} [NeZero N] (positive : 0 < N.size)
    (correct : ∀ q, NativeLiteralPrimeTest.test q=true ↔ q.Prime)
    (room : 0 < envSize M) (good : Address → Prop) (source bulk : Address → ℕ)
    (mp : 0 < m) (bp : 0 < b)
    (heads : (1/2:ℝ) ≤ (PhysicalUnmarkedLaw.rational M room).prob good)
    (debt : (PhysicalUnmarkedLaw.rational M room).mean (fun a=>(source a:ℝ))/(m:ℝ)+
      (PhysicalUnmarkedLaw.rational M room).mean (fun a=>(bulk a:ℝ))/(b:ℝ) ≤ 1/8)
    (nonunit : (PhysicalUnmarkedLaw.rational M room).prob (fun a=>¬IsUnit (a.1:ZMod N)) ≤ 1/8)
    (live : (1/2:ℝ) ≤ PhysicalRationalEpochTape.live M N.size) :
    let P := PhysicalUnmarkedLaw.rational M room
    let keeps := fun a=>a ∈ P.support ∧ NarrowCensusCensorCm.admitted good source bulk m b a
    (1/8:ℝ) ≤ (FreshAddressTapeCm.reader N M).mean (selected keeps) := by
  intro P keeps
  have estimate := NarrowCensusCensorCm.mass P good source bulk mp bp
  have large : (3/8:ℝ) ≤ P.prob (NarrowCensusCensorCm.admitted good source bulk m b) := by
    linarith only [heads,debt,estimate]
  have bounded := guard P (NarrowCensusCensorCm.admitted good source bulk m b)
    (fun a=>IsUnit (a.1:ZMod N))
  have kept : (1/4:ℝ) ≤ P.prob (fun a=>NarrowCensusCensorCm.admitted good source bulk m b a ∧
      IsUnit (a.1:ZMod N)) := by linarith only [large,bounded,nonunit]
  have same : P.prob (fun a=>keeps a ∧ IsUnit (a.1:ZMod N)) =
      P.prob (fun a=>NarrowCensusCensorCm.admitted good source bulk m b a ∧ IsUnit (a.1:ZMod N)) := by
    unfold Law.prob
    apply P.congr
    intro a h
    by_cases yes : NarrowCensusCensorCm.admitted good source bulk m b a ∧ IsUnit (a.1:ZMod N) <;> simp [keeps,h,yes]
  rw [GroupedAuxFairCm.address_mean (n:=n) positive correct room keeps]
  change _ ≤ PhysicalRationalEpochTape.live M N.size * P.prob (fun a=>keeps a ∧ IsUnit (a.1:ZMod N))
  rw [same]
  exact (show (1/8:ℝ)=(1/2:ℝ)*(1/4:ℝ) by norm_num).le.trans
    (mul_le_mul live kept (by norm_num) (by linarith only [live]))

theorem eventual {η : ℚ} {margin : ℝ} (mp : 0 < margin) (ηp : 0 < (η:ℝ))
    (lifting : Coppersmith.eta_copp-3*margin/8 ≤ (η:ℝ)) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ [NeZero N] (M n lower cap : ℕ) (bits : 0 < N.size)
      (_correct : ∀ q, NativeLiteralPrimeTest.test q=true ↔ q.Prime)
      (room : 0 < envSize M) (good : Address → Prop) (source bulk : Address → ℕ)
      (test : Address → Coefficients → Prop),
      let P := PhysicalUnmarkedLaw.rational M room
      0 < lower → 0 < cap → (1/2:ℝ) ≤ P.prob good →
      P.mean (fun a=>(source a:ℝ))/(lower:ℝ)+P.mean (fun a=>(bulk a:ℝ))/(cap:ℝ) ≤ 1/8 →
      P.prob (fun a=>¬IsUnit (a.1:ZMod N)) ≤ 1/8 →
      (1/2:ℝ) ≤ PhysicalRationalEpochTape.live M N.size →
      (∀ a ∈ P.support, good a → exp (-((Coppersmith.eta_copp-margin/2)*H N))≤
        (SharedRootDrawCm.coefficientLaw N n bits).prob (test a)) →
      (FreshAuxPaidPoolCm.pool (group N M n (LatePrivateCutoffs.units η N)) (8*N.size)).mean
        (fun gs=>if ∀ g ∈ gs, ¬hit test g then (1:ℝ) else 0) ≤ exp (-(K*H N)) := by
  filter_upwards [GroupedAuxTargetLossCm.eventual_groups mp ηp lifting K] with N paid
  intro inst M n lower cap bits correct room good source bulk test P lp cp heads clipped unit live success
  let keeps := fun a=>a ∈ P.support ∧ NarrowCensusCensorCm.admitted good source bulk lower cap a
  have enough : N.size ≤ 8*N.size := by omega
  apply paid M n (8*N.size) bits enough keeps test
  · exact address (n:=n) bits correct room good source bulk lp cp heads clipped unit live
  · exact fun a h=>success a h.1 h.2.1

end GroupedAuxCensoredMissCm

#print axioms GroupedAuxCensoredMissCm.eventual
