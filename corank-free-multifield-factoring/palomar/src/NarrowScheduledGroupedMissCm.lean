/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowScheduledCapsCm

@[expose] public section

noncomputable section
namespace NarrowScheduledGroupedMissCm

open Filter Real FiniteExpectation FifthIncoming IntegerInputScales AuxiliaryPrintedScales
open Coppersmith CoppersmithUnaryPeeling NarrowScheduledCapsCm
open GroupedAuxFairCm (Address Coefficients hit group)
open scoped Classical

/-- The reached counts may be smaller than the rational carriers. -/
theorem band (rh : RiemannHypothesis) {η : ℚ} {B margin : ℝ} {s : PeelingStepR}
    (mp : 0 < margin) (ηp : 0 < (η : ℝ))
    (lifting : eta_copp - 3 * margin / 8 ≤ (η : ℝ))
    (close : b_copp < B) (Bcap : B ≤ 24 / 25) (incoming : B ≤ s.pLo)
    (width : s.pHi - s.pLo ≤ margin / 8)
    (valid : PeelingStepValidAt B kappa_u eta_copp margin s) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n p : ℕ) (bits : 0 < N.size)
      (_correct : ∀ q, NativeLiteralPrimeTest.test q = true ↔ q.Prime)
      (room : 0 < envSize (height kappa_u N)) (good : Address → Prop)
      (source bulk : Address → ℕ) (test : Address → Coefficients → Prop),
      let M := height kappa_u N
      let P := PhysicalUnmarkedLaw.rational M room
      alphabet kappa_u s.pLo N ≤ p → p ≤ alphabet kappa_u s.pHi N →
      (∀ a ∈ P.support, source a ≤ sourceCount B s.pLo s.pHi N p a) →
      (∀ a ∈ P.support, bulk a ≤ bulkCount B s.pLo N a) →
      (1 / 2 : ℝ) ≤ P.prob good →
      P.prob (fun a => ¬IsUnit (a.1 : ZMod N)) ≤ 1 / 8 →
      (1 / 2 : ℝ) ≤ PhysicalRationalEpochTape.live M N.size →
      (∀ a ∈ P.support, good a → exp (-((eta_copp - margin / 2) * H N)) ≤
        (SharedRootDrawCm.coefficientLaw N n bits).prob (test a)) →
      (FreshAuxPaidPoolCm.pool (group N M n (LatePrivateCutoffs.units η N)) (8 * N.size)).mean
        (fun gs => if ∀ g ∈ gs, ¬hit test g then (1 : ℝ) else 0) ≤ exp (-(K * H N)) := by
  filter_upwards [band_debt rh close Bcap incoming width valid,
    GroupedAuxCensoredMissCm.eventual mp ηp lifting K] with N census amplify
  intro nz n p bits correct room good source bulk test M P pLo pHi hSource hBulk
    heads nonunit live success
  have sourceMean : P.mean (fun a => (source a : ℝ)) ≤
      P.mean (fun a => (sourceCount B s.pLo s.pHi N p a : ℝ)) :=
    P.mono (fun a ha => by exact_mod_cast hSource a ha)
  have bulkMean : P.mean (fun a => (bulk a : ℝ)) ≤
      P.mean (fun a => (bulkCount B s.pLo N a : ℝ)) :=
    P.mono (fun a ha => by exact_mod_cast hBulk a ha)
  have debt := (add_le_add
      (div_le_div_of_nonneg_right sourceMean (Nat.cast_nonneg (sourceCap N)))
      (div_le_div_of_nonneg_right bulkMean (Nat.cast_nonneg (bulkCap N)))).trans
    (census p room pLo pHi)
  exact amplify M n (sourceCap N) (bulkCap N) bits correct room good source bulk test
    (sourceCap_pos N) (bulkCap_pos N) heads debt nonunit live success

end NarrowScheduledGroupedMissCm

#print axioms NarrowScheduledGroupedMissCm.band
