/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3FCleanWitness

@[expose] public section

namespace Wave3FFieldPools

open FiniteExpectation OriginalFieldLaw Finset Filter Real
open Link1SubpoolClosure (Pool independent allBad)
open FifthOwnRationalPopulation (timeTop)
open IntegerInputScales
open scoped Classical Topology

/-- With the rational environment fixed, a single coefficient pool
can serve every target. Different targets can test the same draws. -/
theorem missing_target {I F : Type*} (p : Law F) (targets : Finset I)
    (hit : I → F → Prop) (fields : ℕ) (chance : ℝ) (h0 : 0 ≤ chance) (h1 : chance ≤ 1)
    (one : ∀ i ∈ targets, chance ≤ p.prob (hit i)) :
    (independent p fields).prob (fun draws => ∃ i ∈ targets, allBad (fun f => ¬hit i f) fields draws)
      ≤ (targets.card : ℝ)*exp (-(fields : ℝ)*chance) := by
  apply (Wave3DBatchLaws.finite_target_union _ targets _).trans
  calc
    _ ≤ ∑ _i ∈ targets, exp (-(fields : ℝ)*chance) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Link1SubpoolClosure.all_bad_probability]
      have miss : p.prob (fun f => ¬hit i f) ≤ 1-chance := by
        have total := AcceptedCountTransfer.complement p (hit i)
        linarith only [total, one i hi]
      have nonneg : 0 ≤ p.prob (fun f => ¬hit i f) :=
        p.mean_nonneg (fun _ _ => by split <;> norm_num)
      exact (pow_le_pow_left₀ nonneg miss fields).trans
        (PaleyZygmundBoosting.one_sub_pow_le_exp_neg chance h0 h1 fields)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Charge exceptional setups once, then amplify on the common
environment. The target set can depend on the environment. -/
theorem missing_with_setup {E I F : Type*} (setup : Law E) (draw : E → Law F)
    (good : E → Prop) (targets : E → Finset I) (hit : E → I → F → Prop)
    (fields : ℕ) (chance setupPrice poolPrice : ℝ)
    (h0 : 0 ≤ chance) (h1 : chance ≤ 1) (poolNonneg : 0 ≤ poolPrice)
    (setupBound : setup.prob (fun e => ¬good e) ≤ setupPrice)
    (one : ∀ e ∈ setup.support, good e → ∀ i ∈ targets e, chance ≤ (draw e).prob (hit e i))
    (count : ∀ e ∈ setup.support, good e →
      ((targets e).card : ℝ)*exp (-(fields : ℝ)*chance) ≤ poolPrice) :
    (joint setup (fun e => independent (draw e) fields)).prob
      (fun run => ¬good run.1 ∨ ∃ i ∈ targets run.1, allBad (fun f => ¬hit run.1 i f) fields run.2)
        ≤ setupPrice + poolPrice := by
  classical
  change (joint setup _).mean _ ≤ _
  rw [jointMean]
  have compare :
      setup.mean (fun e => (independent (draw e) fields).prob
        (fun w => ¬good e ∨ ∃ i ∈ targets e, allBad (fun f => ¬hit e i f) fields w))
        ≤ setup.prob (fun e => ¬good e) + poolPrice := by
    have conditional : setup.prob (fun e => ¬good e) =
        setup.mean (fun e => if ¬good e then 1 else 0) := by
      apply setup.congr
      intro e _
      by_cases g : good e <;> simp [g]
    rw [conditional, ←(setup.mean_const poolPrice), ←setup.mean_add]
    apply setup.mono
    intro e he
    by_cases g : good e
    · simp only [g, not_true_eq_false, false_or, ite_false, zero_add]
      exact (missing_target (draw e) (targets e) (hit e) fields chance h0 h1 (one e he g)).trans
        (count e he g)
    · have certain : (independent (draw e) fields).prob
          (fun w => ¬good e ∨ ∃ i ∈ targets e, allBad (fun f => ¬hit e i f) fields w) = 1 := by
        simp only [Law.prob, g, not_false_eq_true, true_or, ite_true, Law.mean_const]
      rw [certain, ite_eq_left g]
      linarith only [poolNonneg]
  exact compare.trans (add_le_add setupBound le_rfl)

/-- A fixed exponent reserve in the number of draws beats any fixed
exponential target count. The 3/80 debit leaves room for a 1/16 debit
inside a phase budget of 1/10. -/
theorem eventual_pool_price {T reserve rate : ℝ} (reservePos : 0 < reserve) :
    ∀ᶠ N : ℕ in atTop, ∀ (targets fields : ℕ),
      (targets : ℝ) ≤ exp (T*H N) → exp (rate*H N) ≤ (fields : ℝ) →
      (targets : ℝ)*exp (-(fields : ℝ)*exp (-((rate-reserve)*H N))) ≤ 3/80 := by
  filter_upwards [timeTop.eventually_ge_atTop (2*(|T|+1)/reserve^2),
    timeTop.eventually_ge_atTop (log (80/3)), timeTop.eventually_ge_atTop 0] with N room large H0
  intro targets fields count enough
  have product := mul_le_mul_of_nonneg_right enough (exp_pos (-((rate-reserve)*H N))).le
  rw [←exp_add, show rate*H N + -((rate-reserve)*H N) = reserve*H N by ring] at product
  have room' := (div_le_iff₀ (sq_pos_of_pos reservePos)).mp room
  have price : (T+1)*H N ≤ exp (reserve*H N) := by
    have q := quadratic_le_exp_of_nonneg (mul_nonneg reservePos.le H0)
    have c := mul_le_mul_of_nonneg_right room' H0
    have absBound := mul_le_mul_of_nonneg_right (le_abs_self T) H0
    nlinarith only [q, c, absBound, mul_nonneg reservePos.le H0]
  calc
    _ ≤ exp (T*H N)*exp (-(fields : ℝ)*exp (-((rate-reserve)*H N))) :=
      mul_le_mul_of_nonneg_right count (exp_pos _).le
    _ = exp (T*H N-(fields : ℝ)*exp (-((rate-reserve)*H N))) := by
      rw [←exp_add]
      congr 1
      ring
    _ ≤ exp (-(log (80/3))) := exp_le_exp.mpr (by linarith only [product, price, large])
    _ = _ := by rw [exp_neg, exp_log (by norm_num : 0 < (80/3 : ℝ))]; norm_num

end Wave3FFieldPools

#print axioms Wave3FFieldPools.missing_target
#print axioms Wave3FFieldPools.missing_with_setup
#print axioms Wave3FFieldPools.eventual_pool_price
