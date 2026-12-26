/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PhysicalCrtGuardTransfer
import all PhysicalCrtGuardTransfer
import all OriginalPhysicalSetupPool

@[expose] public section

namespace Link1PrintedGuard

open Filter Real FifthWindowCase FifthIncoming FifthIncomingPublic
open IntegerInputScales FifthOwnRationalPopulation
open CompatibleFiniteRoots PhysicalAcceptedMoments PhysicalRootGuardPrice AuxiliaryPrintedScales
open scoped Topology Classical

open private conditions from PhysicalCrtGuardTransfer
open private slotOverhead from OriginalPhysicalSetupPool

/-- At the printed width the exact CRT-conditioned coefficient law
loses at most an arbitrarily fixed exponential rate to the field guard.
Any degree fitting the sample is allowed. -/
theorem rejection (K C : ℝ) (hK : 0 < K) (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Odd N → MainPrivateGenusLimit.Rough N →
      ∀ {n M Q r : ℕ}, n + 2 ≤ N.size →
      ∀ {b : Polynomial (ZMod 2)} (base : BaseFamily N n M b),
      Q ∈ fieldPrimes M → r ∈ offsets M → IsUnit (Q : ZMod N) →
      ∀ {ι : Type} [Fintype ι] (g : System ι (n+2)),
      (∀ i, 0 < g.r i) → log (g.index : ℝ) ≤ C * H N →
      ∀ jp : 0 < N.size,
        1 - (rootLaw g (noise N) N.size (Nat.pow_pos (by decide)) jp).prob
          (accept (N:=N) Q r (base.form Q r)) ≤ exp (-(K * H N)) := by
  filter_upwards [PhysicalRootGuardPrice.aux K C hK hC, slotOverhead,
    scaleTop.eventually_ge_atTop (2*C+1), timeTop.eventually_gt_atTop 0,
    mainRanges, InputDegreeScale.sizeTop.eventually_ge_atTop 4096,
    AuxiliaryPhysicalPair.noiseDominates 1 (C+1) (by norm_num) (by linarith only [hC])]
    with N price bits scale Hpos ranges large noisePrice
  intro nz odd rough n M Q r degree b base hQ hr qu ι fin g nonempty cap jp
  have room : (2*C+1)*H N ≤ workScale N := mul_le_mul_of_nonneg_right scale Hpos.le
  have idx : log (g.index : ℝ) ≤ log (Y N) := by
    rw [Y, log_pow]
    nlinarith only [ranges.1, room, cap, Hpos, mul_nonneg hC Hpos.le]
  have mi := PhysicalCrtGuardTransfer.mod_le_index g nonempty
  have md := (log_le_log (Nat.cast_pos.mpr g.modPos : (0:ℝ)<g.modulus) (Nat.cast_le.mpr mi)).trans cap
  have sp : 0 < noise N := Nat.pow_pos (by decide)
  obtain ⟨cop, flat, width, imax⟩ := conditions g rough large degree sp bits idx mi
    (by linarith only [md, noisePrice.1])
  exact (PhysicalAcceptedMoments.rejection base hQ hr qu odd g cop N.size (noise N)
    ((by decide : 64≤4096).trans large) sp degree flat width imax (Y N)
    (pow_pos (by norm_num) _) (prime_floor rough)).trans (price _ g.modPos md)

end Link1PrintedGuard

#print axioms Link1PrintedGuard.rejection
