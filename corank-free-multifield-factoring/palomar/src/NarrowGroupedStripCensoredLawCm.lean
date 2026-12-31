/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripRationalSoundCm

@[expose] public section

/-! Use the measured source count and both actual bulk parity counts
in the scheduled Lane 2 miss bound. Both parity walks share the
single bulk-cap debit through their maximum. -/
noncomputable section
namespace NarrowGroupedStripCensoredLawCm

open Filter Real BitTape BitXCode FiniteExpectation FifthIncoming IntegerInputScales AuxiliaryPrintedScales
open Coppersmith CoppersmithUnaryPeeling NarrowScheduledCapsCm
open GroupedAuxFairCm (Address Coefficients hit group)
open scoped Classical

set_option maxRecDepth 29000
set_option maxHeartbeats 5200000

abbrev Replies := List (Option (T×T))

def accepted (answers : Replies) := answers.countP Option.isSome

def bulk (even odd : Address→Replies) (a : Address) := max (accepted (even a)) (accepted (odd a))

theorem eligible (N : ℕ) (good : Address→Prop) (source even odd : Address→Replies) (a : Address) :
    NarrowCensusCensorCm.admitted good (fun a=>accepted (source a)) (bulk even odd) (sourceCap N) (bulkCap N) a ↔
      good a ∧ accepted (source a)≤ sourceCap N ∧ accepted (even a)≤bulkCap N ∧ accepted (odd a)≤bulkCap N := by
  simp only [NarrowCensusCensorCm.admitted,bulk,max_le_iff]

theorem band (rh : RiemannHypothesis) {η : ℚ} {B margin : ℝ} {s : PeelingStepR}
    (mp : 0 < margin) (ηp : 0 < (η : ℝ))
    (lifting : eta_copp - 3 * margin / 8 ≤ (η : ℝ))
    (close : b_copp < B) (Bcap : B ≤ 24 / 25) (incoming : B ≤ s.pLo)
    (width : s.pHi - s.pLo ≤ margin / 8)
    (valid : PeelingStepValidAt B kappa_u eta_copp margin s) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n p : ℕ) (bits : 0 < N.size)
      (_correct : ∀ q, NativeLiteralPrimeTest.test q = true ↔ q.Prime)
      (room : 0 < envSize (height kappa_u N)) (good : Address → Prop)
      (source even odd : Address → Replies) (test : Address → Coefficients → Prop),
      let M := height kappa_u N
      let P := PhysicalUnmarkedLaw.rational M room
      alphabet kappa_u s.pLo N ≤ p → p ≤ alphabet kappa_u s.pHi N →
      (∀ a∈P.support,accepted (source a)≤NarrowScheduledCapsCm.sourceCount B s.pLo s.pHi N p a) →
      (∀ a∈P.support,accepted (even a)≤bulkCount B s.pLo N a) →
      (∀ a∈P.support,accepted (odd a)≤bulkCount B s.pLo N a) →
      (1/2:ℝ)≤P.prob good →
      P.prob (fun a=>¬IsUnit (a.1:ZMod N))≤1/8 →
      (1/2:ℝ)≤PhysicalRationalEpochTape.live M N.size →
      (∀ a∈P.support,good a → exp (-((eta_copp-margin/2)*H N))≤
        (SharedRootDrawCm.coefficientLaw N n bits).prob (test a)) →
      (FreshAuxPaidPoolCm.pool (group N M n (LatePrivateCutoffs.units η N)) (8*N.size)).mean
        (fun gs=>if ∀ g∈gs,¬hit test g then (1:ℝ) else 0)≤exp (-(K*H N)) := by
  filter_upwards [NarrowScheduledGroupedMissCm.band rh mp ηp lifting close Bcap incoming width valid K] with N debit
  intro nz n p bits correct room good source even odd test M P low high src evenFit oddFit selected nonunit reached success
  exact debit n p bits correct room good (fun a=>accepted (source a)) (bulk even odd) test low high src
    (fun a member=>max_le (evenFit a member) (oddFit a member)) selected nonunit reached success

end NarrowGroupedStripCensoredLawCm

#print axioms NarrowGroupedStripCensoredLawCm.eligible
#print axioms NarrowGroupedStripCensoredLawCm.band
