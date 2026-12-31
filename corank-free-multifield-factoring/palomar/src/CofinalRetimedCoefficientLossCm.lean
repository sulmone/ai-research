/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedMainExactSetupCm
public import Wave3GResidentMainPoint
public import Wave3GMainTerminalGuard
public import PhysicalUnmarkedMainGuard
public import CofinalIdealWinningFloorCm
import all PhysicalUnmarkedMainGuard

@[expose] public section

/-! Debit the actual retimed coefficient reader at a reached unit
address. Charge the empty-root conditioning loss and retain proper
early factors as successes of this step. -/
noncomputable section
namespace CofinalRetimedCoefficientLossCm

open Filter Real IntegerInputScales Polynomial
open FifthIncoming FifthIncomingPublic
open FiniteExpectation OriginalFieldLaw OriginalFiniteCoefficientLaw
open CompatibleFiniteRoots PhysicalAcceptedMoments PhysicalAuxiliaryCountLaw
open PhysicalFiniteSampler
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted finish)
open BitYSetup.Field (baseForm)
open FairStoppedSuffix (Reader)
open CofinalIdealWinningFloorCm (Word readEvent read_mass)
open PrivateVirtualUniform (prob)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6500000

def missed {N n : ℕ} (o : Outcome N (Accepted n)) : ℝ :=
  if o.failedFlag then 1 else 0

theorem at_address {B : ℚ} (positive : (0 : ℝ) < B) (K : ℝ) (gain : 0 < K) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
    ∀ {n M Q r : ℕ}, n + 2 ≤ N.size → 4 ≤ M →
    Q ∈ fieldPrimes M → r ∈ offsets M → IsUnit (Q : ZMod N) →
      (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma N B) N n Q r).mean missed ≤
        3 * exp (-(K * H N)) := by
  filter_upwards [Wave3GMainTerminalGuard.rejection K 0 gain le_rfl
    (fun N => Wave3GPrivateTenMainInputs.sigma N B) (Wave3GResidentMainPoint.noise_above positive),
    Wave3GResidentMainPoint.noise_above positive, InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    AuxiliaryActualRootLaw.wide K gain] with N guard wider large largeExponent
  intro nz odd rough n M Q r degree height hQ hr unit
  let seed := BitOrderedBaseSeed.seed N n M odd height
  let σ := Wave3GPrivateTenMainInputs.sigma N B
  let sp : 0 < σ := Wave3GPrivateTenMainInputs.sigma_pos B large
  let jp : 0 < N.size := (by decide : 0 < 64).trans_le large
  let g := emptySystem (n + 2)
  let P := vectors σ N.size sp jp (n + 2)
  let S := accepts id g.event
  let A := accept (N := N) Q r (seed.base.form Q r)
  have form : seed.base.form Q r = baseForm N n Q r := rfl
  have idx : log (g.index : ℝ) ≤ (0 : ℝ) * H N := by
    have index : g.index = 1 := by simp [g, CompatibleFiniteRoots.System.index]
    rw [index, Nat.cast_one, log_one, zero_mul]
  have conditional : 1 - (rootLaw g σ N.size sp jp).prob A ≤ exp (-(K * H N)) :=
    guard odd rough degree seed.base hQ hr unit g (fun i => Fin.elim0 i) idx wider jp
  have remove := NativeEmptyCrtGuard.removeCondition P S A
  change 1 - P.prob A ≤ (1 - P.prob S) + (1 - (rootLaw g σ N.size sp jp).prob A) at remove
  have mass : P.prob S = FifthOwnFieldCount.finiteMean σ N.size (n + 2) (fun _ => 1) := by
    dsimp only [P, S, g]
    rw [emptyEvent, PhysicalMarkedGuardMeasure.mass]
    simp only [OriginalSignedRootTape.finiteMass, Set.indicator_univ, FifthOwnFieldCount.finiteMean]
  have exhaust := FifthOwnFieldCount.exhaustionBound σ N.size (n + 2) large sp degree
  have sizeOne : (1 : ℝ) ≤ N.size := Nat.one_le_cast.mpr ((by decide : 1 ≤ 64).trans large)
  have sq : sqrt (N.size : ℝ) ≤ (N.size : ℝ) :=
    sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, le_self_pow₀ sizeOne (by decide : (2 : ℕ) ≠ 0)⟩
  have tail : exp (-((N.size : ℝ)^10)) ≤ exp (-(K * H N)) :=
    exp_le_exp.mpr (neg_le_neg (largeExponent.trans
      (sq.trans (le_self_pow₀ sizeOne (by decide : (10 : ℕ) ≠ 0)))))
  have small : 1 - P.prob S ≤ 2 * exp (-(K * H N)) := by
    rw [mass]
    exact exhaust.trans (mul_le_mul_of_nonneg_left tail (by norm_num))
  have native : (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma N B) N n Q r).mean missed =
      P.mean (fun xs => missed (SharedRootDrawCm.result (N := N) (baseForm N n) Q r xs)) :=
    RetimedMainNoiseSlotCm.reader_mean σ N n Q r sp jp missed
  have bounded : P.mean (fun xs => missed (SharedRootDrawCm.result (N := N) (baseForm N n) Q r xs)) ≤
      P.prob (fun xs => ¬ A xs) := by
    unfold Law.prob
    apply P.mono
    intro xs _
    by_cases accepted : A xs
    · have got := accepted
      change PhysicalFieldSetup.run (N := N) Q r (seed.base.form Q r) xs =
        .row (MainParentChildIncidences.tapeForm Q r (seed.base.form Q r) xs) at got
      rw [form] at got
      have zero : missed (SharedRootDrawCm.result (N := N) (baseForm N n) Q r xs) = 0 := by
        simp [SharedRootDrawCm.result, finish, got, missed, Outcome.failedFlag]
      rw [zero, ite_eq_right (fun no : ¬ A xs => no accepted)]
    · rw [ite_eq_left accepted]
      unfold missed
      split <;> norm_num
  have complement := AcceptedCountTransfer.complement P A
  rw [native]
  apply bounded.trans
  linarith only [remove, small, conditional, complement]

theorem main {B : ℚ} (positive : (0 : ℝ) < B) (K : ℝ) (gain : 0 < K) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
    ∀ {n Q r fuel : ℕ}, n + 2 = Wave3GPrivateTenMainInputs.degree N →
    Q ∈ fieldPrimes (Wave3GPrivateTenMainInputs.fieldHeight N) →
    r ∈ offsets (Wave3GPrivateTenMainInputs.fieldHeight N) →
    IsUnit (Q : ZMod N) →
    (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma N B) N n Q r).depth ≤ fuel →
      prob (fun word : Word fuel =>
        readEvent (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma N B) N n Q r)
          (fun o => o.failedFlag = true) (List.ofFn word)) ≤ 3 * exp (-(K * H N)) := by
  have degreeRate : 0 < Wave3GPrivateTenMainInputs.δ := by
    norm_num [Wave3GPrivateTenMainInputs.δ, TenScreenSchedule.delta_10]
  filter_upwards [at_address positive K gain,
    NativeProbeActualMetadata.degree_half_eventually degreeRate.le,
    (AuxiliaryFieldGeometry.heightTop Wave3GPrivateTenMainInputs.δ degreeRate).eventually_ge_atTop 4]
    with N paid dim height
  intro nz odd rough n Q r fuel degree hQ hr unit fits
  have fit : n + 2 ≤ N.size := by
    change 2 * Wave3GPrivateTenMainInputs.degree N ≤ N.size at dim
    omega
  rw [read_mass _ _ _ fits]
  have point : (fun a : Outcome N (Accepted n) =>
      PrivateVirtualUniform.indicator (a.failedFlag = true)) = missed := by
    funext a
    cases seen : a.failedFlag <;> simp [PrivateVirtualUniform.indicator, missed, seen]
  rw [point]
  exact paid odd rough fit height hQ hr unit

end CofinalRetimedCoefficientLossCm

#print axioms CofinalRetimedCoefficientLossCm.at_address
#print axioms CofinalRetimedCoefficientLossCm.main
