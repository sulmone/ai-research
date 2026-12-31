/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalRetimedFieldLawCm
public import CofinalIdealWinningFloorCm
public import FreshAuxPaidSlotCm
public import Batteries.Tactic.OpenPrivate
import all Wave3GAuxSourcePopulation

@[expose] public section

/-! Charge the missing field in the literal retimed Main reader. -/
noncomputable section
namespace CofinalRetimedFieldMissCm

open Filter Real FiniteExpectation OriginalFieldLaw IntegerInputScales
open FifthIncoming
open FifthOwnRationalPopulation hiding fieldHeight
open Wave3GPrivateTenMainInputs (fieldHeight)
open AuxiliaryPrintedScales (height)
open FairStoppedSuffix.Reader
open CofinalRetimedFieldLawCm (Raw reader)
open CofinalIdealWinningFloorCm (readEvent)
open private height_sq from Wave3GAuxSourcePopulation
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6800000

theorem exact_mass {N M n σ : ℕ} [NeZero N] (noise : 0 < σ) (positive : 0 < N.size)
    (correct : ∀ q, NativeLiteralPrimeTest.test q = true ↔ q.Prime)
    (env : 0 < envSize M) :
    (reader N M n σ).mean (fun a => if a = none then (1 : ℝ) else 0) =
      (1-PhysicalRationalEpochTape.live M N.size) +
      PhysicalRationalEpochTape.live M N.size *
        (PhysicalUnmarkedLaw.rational M env).prob (fun a => ¬IsUnit (a.1 : ZMod N)) := by
  let R := reader N M n σ
  let L := PhysicalUnmarkedLaw.rational M env
  let live := PhysicalRationalEpochTape.live M N.size
  let bad := fun a : ℕ×ℕ => ¬IsUnit (a.1 : ZMod N)
  have partition : R.mean (fun a => if a = none then (1 : ℝ) else 0) +
      R.mean (fun a => a.elim 0 (fun _ => (1 : ℝ))) = 1 := by
    rw [←R.mean_add]
    have pointwise : (fun a : Option Raw => (if a = none then (1 : ℝ) else 0) +
        a.elim 0 (fun _ => (1 : ℝ))) = fun _ => 1 := by
      funext a
      cases a <;> simp
    rw [pointwise,R.mean_const]
  have accepted : R.mean (fun a => a.elim 0 (fun _ => (1 : ℝ))) =
      live * (1 - L.prob bad) := by
    dsimp only [R]
    rw [CofinalRetimedFieldLawCm.exact_mean noise positive correct env]
    congr 1
    rw [jointMean]
    have marginal : (fun a : ℕ×ℕ =>
        (OriginalFiniteCoefficientLaw.vectors σ N.size noise positive (n+2)).mean
          (fun _ => if IsUnit (a.1 : ZMod N) then (1 : ℝ) else 0)) =
        fun a => (1 : ℝ) - (if bad a then 1 else 0) := by
      funext a
      rw [Law.mean_const]
      by_cases unit : IsUnit (a.1 : ZMod N) <;> simp [bad,unit]
    rw [marginal]
    change L.mean (fun a => (1 : ℝ) - (if bad a then 1 else 0)) = _
    rw [L.mean_sub,L.mean_const,Law.prob]
    congr!
  change R.mean _ = (1-live)+live*L.prob bad
  rw [accepted] at partition
  linarith only [partition]

private theorem slot_exponential (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,PhysicalRationalEpochRate.slotPrice N ≤ exp (-(K*H N)) := by
  let scale := 16*(max K 0+1)
  have sp : 0 < scale := mul_pos (by norm_num) (by have := le_max_right K (0:ℝ); linarith)
  filter_upwards [AuxiliaryActualRootLaw.wide scale sp,timeTop.eventually_ge_atTop (log 2),
    InputDegreeScale.sizeTop.eventually_ge_atTop 1] with N room time size
  have H0 : 0 ≤ H N := (log_nonneg (by norm_num : (1 : ℝ)≤2)).trans time
  have one : (1:ℝ) ≤ N.size := Nat.one_le_cast.mpr size
  have size2 : (N.size:ℝ) ≤ (N.size:ℝ)^2 := le_self_pow₀ one (by decide)
  have root : sqrt (N.size:ℝ) ≤ (N.size:ℝ) :=
    sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,size2⟩
  have paid := mul_le_mul_of_nonneg_right (le_max_left K 0) H0
  have enough := room.trans (root.trans size2)
  dsimp only [scale] at enough
  unfold PhysicalRationalEpochRate.slotPrice
  rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add]
  exact exp_le_exp.mpr (by linarith only [enough,time,paid])

theorem finite_main (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∃ env : 0 < envSize (fieldHeight N),
      ∀ [NeZero N] (n fuel : ℕ) (B : ℚ) (large : 64 ≤ N.size),
        let R := reader N (fieldHeight N) n (RetimedMainExactSetupCm.sigma N B)
        R.depth ≤ fuel →
        PrivateVirtualUniform.prob (fun word : Fin fuel→Bool =>
          readEvent R (fun a => a = none) (List.ofFn word)) ≤ 2*exp (-(K*H N)) := by
  let δ := Wave3GPrivateTenMainInputs.δ
  have dp : 0 < δ := by norm_num [δ,Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [FreshAuxUnitDebitCm.eventual rh dp K,slot_exponential K,
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually_ge_atTop 32,
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually AuxiliaryFieldGeometry.priceSmall,
    eventually_gt_atTop (0:ℕ)] with N unit slot heightLarge price pos
  obtain ⟨env,bad⟩ := unit
  refine ⟨env,?_⟩
  intro _ n fuel B large R fits
  rw [CofinalIdealWinningFloorCm.read_mass R (fun a => a = none) fuel fits]
  change R.mean (fun a => PrivateVirtualUniform.indicator (a = none)) ≤ _
  have ind : (fun a : Option Raw => PrivateVirtualUniform.indicator (a = none)) =
      (fun a : Option Raw => if a = none then (1 : ℝ) else 0) := by
    funext a
    by_cases h : a = none <;> simp [PrivateVirtualUniform.indicator,h]
  rw [ind]
  dsimp only [R]
  rw [exact_mass (M := Wave3GPrivateTenMainInputs.fieldHeight N) (n := n)
    (σ := RetimedMainExactSetupCm.sigma N B)
    (Wave3GPrivateTenMainInputs.sigma_pos B large)
    ((by decide : 0 < 64).trans_le large) (NativeLiteralPrimeTest.correct rh grh) env]
  have heightPos : 0 < height δ N := (by decide : 0<32).trans_le heightLarge
  have heightLe : height δ N ≤ N := (Nat.le_mul_of_pos_right _ heightPos).trans
    (by simpa only [pow_two] using height_sq (κ := δ) pos)
  have loss : 1 - PhysicalRationalEpochTape.live (Wave3GPrivateTenMainInputs.fieldHeight N) N.size ≤
      exp (-(K*H N)) :=
    (PhysicalRationalEpochRate.slot_loss rh heightLarge heightLe price env).trans slot
  have live := PhysicalRationalEpochRate.live_bounds (Wave3GPrivateTenMainInputs.fieldHeight N) N.size
  have bad' : ((PhysicalUnmarkedLaw.rational (Wave3GPrivateTenMainInputs.fieldHeight N) env).prob
      (fun a => ¬IsUnit (a.1 : ZMod N))) ≤ exp (-(K*H N)) := bad
  have badScaled := (mul_le_mul_of_nonneg_left bad' live.1).trans
    (mul_le_of_le_one_left (exp_pos _).le live.2)
  linarith only [loss,badScaled]

end CofinalRetimedFieldMissCm

#print axioms CofinalRetimedFieldMissCm.exact_mass
#print axioms CofinalRetimedFieldMissCm.finite_main
