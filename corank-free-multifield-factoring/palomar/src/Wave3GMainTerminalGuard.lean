/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Link1PrintedGuard
import all PhysicalCrtGuardTransfer
import all OriginalPhysicalSetupPool

@[expose] public section

namespace Wave3GMainTerminalGuard

open Filter Real FifthWindowCase FifthIncoming FifthIncomingPublic
open IntegerInputScales FifthOwnRationalPopulation
open CompatibleFiniteRoots PhysicalAcceptedMoments PhysicalRootGuardPrice AuxiliaryPrintedScales
open scoped Topology Classical

open private conditions from PhysicalCrtGuardTransfer
open private slotOverhead from OriginalPhysicalSetupPool

/-- The guard debit is monotone in the noise width, so the
retimed Main sample keeps the same bound as the auxiliary sample. -/
theorem rejection (K C : ℝ) (hK : 0 < K) (hC : 0 ≤ C)
    (σ : ℕ→ℕ) (above : ∀ᶠ N in atTop, noise N ≤ σ N) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      Odd N → MainPrivateGenusLimit.Rough N →
      ∀ {n M Q r : ℕ}, n + 2 ≤ N.size →
      ∀ {b : Polynomial (ZMod 2)} (base : BaseFamily N n M b),
      Q ∈ fieldPrimes M → r ∈ offsets M → IsUnit (Q : ZMod N) →
      ∀ {ι : Type} [Fintype ι] (g : System ι (n+2)),
      (∀ i, 0 < g.r i) → log (g.index : ℝ) ≤ C * H N →
      ∀ (_wider : noise N ≤ σ N) (jp : 0 < N.size),
        1 - (rootLaw g (σ N) N.size ((Nat.pow_pos (by decide) : 0<noise N).trans_le _wider) jp).prob
          (accept (N:=N) Q r (base.form Q r)) ≤ exp (-(K * H N)) := by
  filter_upwards [PhysicalRootGuardPrice.aux K C hK hC, slotOverhead,
    scaleTop.eventually_ge_atTop (2*C+1), timeTop.eventually_gt_atTop 0,
    mainRanges, InputDegreeScale.sizeTop.eventually_ge_atTop 4096,
    AuxiliaryPhysicalPair.noiseDominates 1 (C+1) (by norm_num) (by linarith only [hC]),above]
    with N price bits scale Hpos ranges large noisePrice σa
  intro nz odd rough n M Q r degree b base hQ hr qu ι fin g nonempty cap wider jp
  have room : (2*C+1)*H N ≤ workScale N := mul_le_mul_of_nonneg_right scale Hpos.le
  have idx : log (g.index : ℝ) ≤ log (Y N) := by
    rw [Y, log_pow]
    nlinarith only [ranges.1, room, cap, Hpos, mul_nonneg hC Hpos.le]
  have mi := PhysicalCrtGuardTransfer.mod_le_index g nonempty
  have md := (log_le_log (Nat.cast_pos.mpr g.modPos : (0:ℝ)<g.modulus) (Nat.cast_le.mpr mi)).trans cap
  have basePos : 0 < noise N := Nat.pow_pos (by decide)
  have sp : 0 < σ N := basePos.trans_le wider
  have positive : (0:ℝ)<noise N := Nat.cast_pos.mpr basePos
  have wideLog := log_le_log positive (Nat.cast_le.mpr σa)
  obtain ⟨cop, flat, width, imax⟩ := conditions g rough large degree sp bits idx mi
    (by linarith only [md, noisePrice.1,wideLog])
  have mono : PhysicalAcceptedMoments.debit N (σ N) N.size g.modulus (Y N) ≤ PhysicalAcceptedMoments.debit N (noise N) N.size g.modulus (Y N) := by
    unfold PhysicalAcceptedMoments.debit
    have div := div_le_div_of_nonneg_left (Nat.cast_nonneg g.modulus) positive (Nat.cast_le.mpr wider)
    gcongr
  exact (PhysicalAcceptedMoments.rejection base hQ hr qu odd g cop N.size (σ N)
    ((by decide : 64≤4096).trans large) sp degree flat width imax (Y N)
    (pow_pos (by norm_num) _) (prime_floor rough)).trans (mono.trans (price _ g.modPos md))

end Wave3GMainTerminalGuard

#print axioms Wave3GMainTerminalGuard.rejection
