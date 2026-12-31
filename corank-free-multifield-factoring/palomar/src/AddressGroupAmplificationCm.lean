/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GroupedAuxTargetLossCm
public import Wave3GAuxFieldAmplification
public import RetimedMainFloorRateCm
public import Batteries.Tactic.OpenPrivate
import all GroupedAuxTargetLossCm
import all Wave3GAuxFieldAmplification
import all GroupedAuxFairCm

@[expose] public section

namespace AddressGroupAmplificationCm
noncomputable section

open Real Filter IntegerInputScales FiniteExpectation
open FifthOwnRationalPopulation (timeTop)
open FairStoppedSuffix.Reader
open GroupedAuxFairCm (Address Coefficients selected hit group words)
open FreshAuxPaidPoolCm (pool all_bad complementary)
open private coefficient_mean from GroupedAuxFairCm
open private groups_decay from GroupedAuxTargetLossCm
open private units_upper from Wave3GAuxFieldAmplification
open scoped Classical

def groups (N : ℕ) := 8 * N.size

theorem groups_rate : RetimedMainFloorRateCm.Rate0 groups :=
  (BitYBackend.Rate.c 8).left BitYBackend.Rate.bits

theorem miss {N M n count : ℕ} [NeZero N] (good : Address → Prop)
    (test : Address → Coefficients → Prop)
    (address : (1/2:ℝ) ≤ (FreshAddressTapeCm.reader N M).mean (selected good))
    (conditional : ∀ a, good a →
      (1-(words N n).mean (fun w => if test a w then (1:ℝ) else 0))^count ≤ 1/2) :
    (pool (group N M n count) (groups N)).mean
      (fun gs => if ∀ g∈gs, ¬hit test g then (1:ℝ) else 0) ≤ (3/4:ℝ)^(groups N) := by
  let one := group N M n count
  have power : (1/4:ℝ) ≤ one.mean (fun g => if hit test g then 1 else 0) :=
    ((show (1/4:ℝ) = (1/2:ℝ)*(1/2:ℝ) by norm_num).le.trans
      (mul_le_mul_of_nonneg_left address (by norm_num))).trans
        (GroupedAuxFairCm.per_group good test conditional)
  have bad := all_bad one (fun g => ¬hit test g) (groups N)
  have each := complementary one (hit test)
  have eq : (fun gs => if ∀ g∈gs, ¬hit test g then (1:ℝ) else 0) =
      (fun gs => @ite ℝ (∀ g∈gs, ¬hit test g)
        (@List.decidableBAll _ _ (fun _ => Classical.propDecidable _) gs) 1 0) := by
    funext gs
    exact congrArg (fun b => @ite ℝ (∀ g∈gs, ¬hit test g) b 1 0) (Subsingleton.elim _ _)
  rw [eq,bad]
  have nonnegative := PrintedDovetailRound.mean_mono one (f:=fun _=>0)
    (g:=fun g=>if ¬hit test g then (1:ℝ) else 0) (fun _=>by split <;> norm_num)
  rw [mean_const,each] at nonnegative
  have same : (fun g => @ite ℝ (¬hit test g) (Classical.propDecidable _) 1 0) =
      (fun g => if ¬hit test g then (1:ℝ) else 0) := by
    funext g
    exact congrArg (fun b => @ite ℝ (¬hit test g) b 1 0) (Subsingleton.elim _ _)
  rw [same,each]
  exact pow_le_pow_left₀ nonnegative (by linarith only [power]) _

theorem eventual {η : ℚ} {margin : ℝ} (mp : 0 < margin)
    (ηp : 0<(η:ℝ)) (lifting : Coppersmith.eta_copp-3*margin/8≤(η:ℝ)) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (M n : ℕ) (bits : 0<N.size)
      (good : Address → Prop) (test : Address → Coefficients → Prop),
      (1/2:ℝ)≤(FreshAddressTapeCm.reader N M).mean (selected good) →
      (∀ a, good a → exp (-((Coppersmith.eta_copp-margin/2)*H N))≤
        (SharedRootDrawCm.coefficientLaw N n bits).prob (test a)) →
      (pool (group N M n (LatePrivateCutoffs.units η N)) (groups N)).mean
        (fun gs => if ∀ g∈gs, ¬hit test g then (1:ℝ) else 0) ≤ exp (-(K*H N)) := by
  filter_upwards [timeTop.eventually_ge_atTop (log 2),
    Wave3GAuxFieldAmplification.miss ηp mp lifting 1, groups_decay K] with N Hlarge inner outer
  intro inst M n bits good test address site
  have conditional (a) (ha : good a) :
      (1-(words N n).mean (fun w => if test a w then (1:ℝ) else 0))^LatePrivateCutoffs.units η N ≤ 1/2 := by
    rw [coefficient_mean N n bits]
    let coeff := SharedRootDrawCm.coefficientLaw N n bits
    change (1-coeff.prob (test a))^LatePrivateCutoffs.units η N≤1/2
    have cap := coeff.mono (f:=fun w => if test a w then (1:ℝ) else 0) (g:=fun _=>1)
      (fun _ _=>by split <;> norm_num)
    rw [Law.mean_const] at cap
    have small : exp (-(1*H N)) ≤ 1/2 := by
      rw [one_mul]
      exact (exp_le_exp.mpr (neg_le_neg Hlarge)).trans_eq
        (by rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2)]; norm_num)
    exact (inner _ cap (site a ha)).trans small
  refine (miss good test address conditional).trans (le_trans ?_ outer)
  unfold groups
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem polynomial_miss (N : ℕ) (pos : 0 < N) :
    (3/4:ℝ) ^ groups N ≤ ((N:ℝ)^3)⁻¹ := by
  have hn : (N:ℝ) ≤ (2:ℝ)^N.size := by exact_mod_cast (Nat.lt_size_self N).le
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr pos
  calc
    _ = ((3/4:ℝ)^8)^N.size := by rw [groups,pow_mul]
    _ ≤ (((2:ℝ)^3)⁻¹)^N.size := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (((2:ℝ)^N.size)^3)⁻¹ := by
      calc
        _ = (((2:ℝ)^3)^N.size)⁻¹ := inv_pow _ _
        _ = _ := congrArg Inv.inv (pow_right_comm _ _ _)
    _ ≤ _ := inv_anti₀ (pow_pos np _) (pow_le_pow_left₀ np.le hn _)

theorem column_gap {A η : ℚ} {B margin : ℝ}
    (a : 0 < (A : ℝ)) (e : 0 < (η : ℝ)) (pos : 0 < margin)
    (gap : (A : ℝ)+(η : ℝ) ≤ B-margin/8) :
    ∀ᶠ N : ℕ in atTop, (groups N : ℝ) * LatePrivateCutoffs.units η N *
      LatePrivateCutoffs.units A N ≤ exp ((B-margin/16)*H N) := by
  have small : 0 < margin/48 := by positivity
  filter_upwards [groups_rate.bound _ small, units_upper a small, units_upper e small,
    timeTop.eventually_ge_atTop 0] with N groupBound col pool H0
  have g := groupBound ()
  rw [zero_add] at g
  calc
    _ ≤ (exp ((margin/48)*H N)*exp (((η:ℝ)+margin/48)*H N)) *
        exp (((A:ℝ)+margin/48)*H N) := by
      exact mul_le_mul (mul_le_mul g pool (Nat.cast_nonneg _) (exp_pos _).le) col
        (Nat.cast_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [←exp_add,←exp_add,exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right gap H0]

end
end AddressGroupAmplificationCm

#print axioms AddressGroupAmplificationCm.groups_rate
#print axioms AddressGroupAmplificationCm.miss
#print axioms AddressGroupAmplificationCm.eventual
#print axioms AddressGroupAmplificationCm.column_gap

#print axioms AddressGroupAmplificationCm.polynomial_miss
