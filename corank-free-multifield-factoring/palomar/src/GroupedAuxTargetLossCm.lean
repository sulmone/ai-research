/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GroupedAuxFairCm
public import AuxiliaryActualRootLaw
public import Batteries.Tactic.OpenPrivate
import all GroupedAuxFairCm
import all AuxiliaryActualRootLaw

@[expose] public section

/-! A polynomial number of independent address groups buys any fixed
target-miss exponent while preserving the coefficient-pool rate. -/
noncomputable section
namespace GroupedAuxTargetLossCm

open Real Filter IntegerInputScales FiniteExpectation
open FifthOwnRationalPopulation (timeTop)
open FairStoppedSuffix.Reader
open GroupedAuxFairCm (Address Coefficients selected hit group words)
open FreshAuxPaidPoolCm (pool all_bad complementary amplify)
open private coefficient_mean from GroupedAuxFairCm
open scoped Classical Topology

set_option maxRecDepth 28000
set_option maxHeartbeats 5900000

private theorem groups_decay (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, (15/16:ℝ)^N.size ≤ exp (-(K*H N)) := by
  let large := 16*max K 1
  have big : 0 < large := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_right _ _))
  filter_upwards [AuxiliaryActualRootLaw.wide large big, timeTop.eventually_ge_atTop 0,
    InputDegreeScale.sizeTop.eventually_ge_atTop 1] with N scale Hp one
  have root : sqrt (N.size:ℝ) ≤ (N.size:ℝ) :=
    sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, le_self_pow₀ (Nat.one_le_cast.mpr one) (by decide)⟩
  have paid := mul_le_mul_of_nonneg_right (le_max_left K 1) Hp
  have enough := scale.trans root
  have k : K*H N ≤ (1/16:ℝ)*N.size := by dsimp only [large] at enough; linarith only [enough,paid]
  calc
    _ ≤ (exp (-(1/16:ℝ)))^N.size :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp (-(1/16:ℝ))]) _
    _ ≤ _ := by rw [←exp_nat_mul]; exact exp_le_exp.mpr (by linarith only [k])

theorem eventual_groups {η : ℚ} {margin : ℝ} (mp : 0 < margin)
    (ηp : 0<(η:ℝ)) (lifting : Coppersmith.eta_copp-3*margin/8≤(η:ℝ)) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (M n groups : ℕ) (bits : 0<N.size) (_enough : N.size≤groups)
      (good : Address → Prop) (test : Address → Coefficients → Prop),
      (1/8:ℝ)≤(FreshAddressTapeCm.reader N M).mean (selected good) →
      (∀ a, good a → exp (-((Coppersmith.eta_copp-margin/2)*H N))≤
        (SharedRootDrawCm.coefficientLaw N n bits).prob (test a)) →
      (pool (group N M n (LatePrivateCutoffs.units η N)) groups).mean
        (fun gs => if ∀ g∈gs, ¬hit test g then (1:ℝ) else 0) ≤ exp (-(K*H N)) := by
  let loss := Coppersmith.eta_copp-margin/2
  have gap : loss < (η:ℝ) := by dsimp only [loss]; linarith only [lifting,mp]
  filter_upwards [timeTop.eventually_ge_atTop (log 2), amplify ηp gap 1, groups_decay K]
    with N Hlarge inner outer
  intro inst M n groups bp enough good test address site
  let coeff := SharedRootDrawCm.coefficientLaw N n bp
  have conditional (a) (ha : good a) :
      (1-(words N n).mean (fun w => if test a w then (1:ℝ) else 0))^LatePrivateCutoffs.units η N ≤ 1/2 := by
    rw [coefficient_mean N n bp]
    change (1-coeff.prob (test a))^LatePrivateCutoffs.units η N≤1/2
    have cap := coeff.mono (f:=fun w => if test a w then (1:ℝ) else 0) (g:=fun _=>1)
      (fun _ _=>by split <;> norm_num)
    rw [Law.mean_const] at cap
    have small : exp (-(1*H N)) ≤ 1/2 := by
      rw [one_mul]
      exact (exp_le_exp.mpr (neg_le_neg Hlarge)).trans_eq (by rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2)]; norm_num)
    exact (inner _ cap (site a ha)).trans small
  let one := group N M n (LatePrivateCutoffs.units η N)
  have power : (1/16:ℝ)≤ one.mean (fun g => if hit test g then 1 else 0) :=
    ((show (1/16:ℝ)=(1/2:ℝ)*(1/8:ℝ) by norm_num).le.trans
      (mul_le_mul_of_nonneg_left address (by norm_num))).trans (GroupedAuxFairCm.per_group good test conditional)
  have bad := all_bad one (fun g => ¬hit test g) groups
  have each := complementary one (hit test)
  have eq : (fun gs => if ∀ g∈gs, ¬hit test g then (1:ℝ) else 0) =
      (fun gs => @ite ℝ (∀ g∈gs, ¬hit test g) (@List.decidableBAll _ _ (fun _=>Classical.propDecidable _) gs) 1 0) := by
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
  have monotone : (15/16:ℝ)^groups ≤ (15/16:ℝ)^N.size := by
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le enough
    rw [pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  exact (pow_le_pow_left₀ nonnegative (by linarith only [power] : 1-_ ≤ (15/16:ℝ)) _).trans
    (monotone.trans outer)

theorem eventual {η : ℚ} {margin : ℝ} (mp : 0 < margin)
    (ηp : 0<(η:ℝ)) (lifting : Coppersmith.eta_copp-3*margin/8≤(η:ℝ)) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (M n : ℕ) (bits : 0<N.size)
      (good : Address → Prop) (test : Address → Coefficients → Prop),
      (1/8:ℝ)≤(FreshAddressTapeCm.reader N M).mean (selected good) →
      (∀ a, good a → exp (-((Coppersmith.eta_copp-margin/2)*H N))≤
        (SharedRootDrawCm.coefficientLaw N n bits).prob (test a)) →
      (pool (group N M n (LatePrivateCutoffs.units η N)) N.size).mean
        (fun gs => if ∀ g∈gs, ¬hit test g then (1:ℝ) else 0) ≤ exp (-(K*H N)) := by
  filter_upwards [eventual_groups mp ηp lifting K] with N bound
  intro inst M n bits good test address site
  exact bound M n N.size bits le_rfl good test address site

end GroupedAuxTargetLossCm

#print axioms GroupedAuxTargetLossCm.eventual
#print axioms GroupedAuxTargetLossCm.eventual_groups
