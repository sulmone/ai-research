/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FreshAuxUnitDebitCm
public import Wave3GAuxSourcePopulation
public import Batteries.Tactic.OpenPrivate
import all Wave3GAuxSourcePopulation

@[expose] public section

/-! Pay the address exhaustion and modulus guard against the ideal
auxiliary hit floor. -/
noncomputable section
namespace FreshAuxPaidSlotCm

open Real Filter FiniteExpectation OriginalFieldLaw IntegerInputScales
open FifthIncoming FifthOwnRationalPopulation AuxiliaryPrintedScales Coppersmith
open FairStoppedSuffix.Reader
open private height_sq from Wave3GAuxSourcePopulation
open scoped Classical

set_option maxHeartbeats 5700000
set_option maxRecDepth 26000

private theorem clipped_debit {N : ℕ} [NeZero N] {F : Type} (address : Law (ℕ×ℕ))
    (word : (ℕ×ℕ) → Law F) (score : (ℕ×ℕ) → F → ℝ)
    (bounded : ∀ a x, score a x ≤ 1) :
    (joint address word).mean (fun x => score x.1 x.2) ≤
      (joint address word).mean (fun x => if IsUnit (x.1.1 : ZMod N) then score x.1 x.2 else 0) +
        address.prob (fun a => ¬IsUnit (a.1 : ZMod N)) := by
  rw [jointMean, jointMean]
  unfold Law.prob
  rw [←address.mean_add]
  apply address.mono
  intro a _
  by_cases good : IsUnit (a.1 : ZMod N)
  · simp [good]
  · have cap := ((word a).mono (g := fun _ => 1) (fun x _ => bounded a x)).trans_eq
      ((word a).mean_const 1)
    simpa only [good, not_false_eq_true, ite_true, ite_false, Law.mean_const, zero_add] using cap

private theorem half_from_debit {r full clipped debt : ℝ}
    (lower : r ≤ full) (bad : full ≤ clipped + debt) (small : debt ≤ r/2) : r/2 ≤ clipped := by
  linarith only [lower, bad, small]

theorem eventual (rh : RiemannHypothesis) {δ margin : ℝ} (dp : 0 < δ) (marginPos : 0 < margin) :
    ∀ᶠ N : ℕ in atTop, ∃ room : 0 < envSize (height δ N),
    ∀ [NeZero N] (n : ℕ) (positive : 0 < N.size)
      (_correct : ∀ q, NativeLiteralPrimeTest.test q = true ↔ q.Prime)
      (f : FreshAuxReachedLawCm.Raw → ℝ),
      (∀ x, f x ≤ 1) →
      exp (-((eta_copp-7*margin/16)*H N)) ≤
        (joint (PhysicalUnmarkedLaw.rational (height δ N) room)
          (fun _ => SharedRootDrawCm.coefficientLaw N n positive)).mean (fun x => f (x.1, x.2)) →
      exp (-((eta_copp-13*margin/32)*H N)) ≤
        (FreshAuxReachedLawCm.reader N (height δ N) n).mean (fun x => x.elim 0 f) := by
  have eighth : 0 < margin/32 := by positivity
  filter_upwards [FreshAuxUnitDebitCm.eventual rh dp (eta_copp+1),
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually_ge_atTop 32,
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually AuxiliaryFieldGeometry.priceSmall,
    eventually_ge_atTop (2^16 : ℕ), eventually_gt_atTop (0:ℕ),
    timeTop.eventually_ge_atTop (log 4/(margin/32)),
    timeTop.eventually_ge_atTop (log 2)] with N debt large price size pos extra Hbig
  obtain ⟨room, debt⟩ := debt
  refine ⟨room, ?_⟩
  intro inst n positive correct f bounded ideal
  let M := height δ N
  let address := PhysicalUnmarkedLaw.rational M room
  let coef := fun _ : ℕ×ℕ => SharedRootDrawCm.coefficientLaw N n positive
  let exponent := eta_copp-7*margin/16
  let r := exp (-(exponent * H N))
  let cut := (joint address coef).mean (fun x => if IsUnit (x.1.1 : ZMod N) then f (x.1, x.2) else 0)
  have M0 : 0 < M := (by decide : 0 < 32).trans_le large
  have Mle : M ≤ N := (Nat.le_mul_of_pos_right M M0).trans (by simpa only [pow_two] using height_sq (κ := δ) pos)
  have survive := PhysicalRationalEpochRate.slot_loss rh large Mle price room
  have wide : (16:ℝ) ≤ N.size := by
    exact_mod_cast (Nat.lt_size.mpr size).le
  have err : PhysicalRationalEpochRate.slotPrice N ≤ 1/2 := by
    have logRoom : log 4 ≤ (N.size:ℝ)^2/16 := by
      have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
      nlinarith only [h, wide, sq_nonneg ((N.size:ℝ)-16)]
    unfold PhysicalRationalEpochRate.slotPrice
    apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg logRoom)) (by norm_num)).trans_eq
    rw [exp_neg,exp_log (by norm_num : (0:ℝ)<4)]
    norm_num
  have live : (1/2:ℝ) ≤ PhysicalRationalEpochTape.live M N.size := by linarith only [survive, err]
  have H0 : 0 ≤ H N := (log_nonneg (by norm_num : (1:ℝ)≤2)).trans Hbig
  have pay : exp (-((eta_copp+1)*H N)) ≤ r/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    rw [mul_comm, ←exp_log (by norm_num : (0:ℝ)<2), ←exp_add, exp_le_exp]
    dsimp only [r, exponent]
    linarith only [Hbig, mul_nonneg marginPos.le H0]
  let full := (joint address coef).mean (fun x => f (x.1, x.2))
  let lost := address.prob (fun a => ¬IsUnit (a.1 : ZMod N))
  have compare : full ≤ cut + lost :=
    clipped_debit (N := N) address coef (fun a x => f (a,x)) (fun a x => bounded (a,x))
  have lower : r ≤ full := ideal
  have small : lost ≤ r/2 := debt.trans pay
  have retained : r/2 ≤ cut := half_from_debit lower compare small
  have base : exp (-((eta_copp-13*margin/32)*H N)) ≤ r/4 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    rw [mul_comm, ←exp_log (by norm_num : (0:ℝ)<4), ←exp_add, exp_le_exp]
    have logRoom := (div_le_iff₀ eighth).mp extra
    dsimp only [r, exponent]
    linarith only [logRoom]
  rw [FreshAuxReachedLawCm.exact_mean positive correct room f]
  calc
    _ ≤ r/4 := base
    _ = (1/2:ℝ)*(r/2) := by ring
    _ ≤ PhysicalRationalEpochTape.live M N.size * cut :=
      mul_le_mul live retained (div_nonneg (exp_pos _).le (by norm_num)) ((by norm_num : (0:ℝ) ≤ 1/2).trans live)

end FreshAuxPaidSlotCm

#print axioms FreshAuxPaidSlotCm.eventual
