/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSourcePrimeBudget
public import Wave3GTerminalNorm
public import SharedRootDrawCm

@[expose] public section

noncomputable section
namespace Wave3GSourceTagCap

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open scoped Classical Topology

/-- The broad physical norm cap N³ is enough to pay the
number of source tags against the exact-fibre miss debit. -/
theorem tail (a : ℝ) (a0 : 0  <  a) :
    ∀ᶠ N in atTop, ∀ (m : ℕ), 0 < m → m ≤ N^3 → ∀ (S : Finset ℕ) (b : ℕ),
    0 < b → (∀q∈S, q.Prime ∧ q∣m ∧ exp (a*H N) ≤ (q:ℝ)) →
    (S.card:ℝ)*(1/(D N)^(6*b)) ≤ 1/4 := by
  filter_upwards [geometry,timeTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ),
    Dtop.eventually_ge_atTop (12/a)] with N geo H0 N0 big
  intro m m0 cap S b b0 marks
  let x := rootScale N
  have D1 : 1 ≤ D N := geo.1
  have Dp : 0 < D N := zero_lt_one.trans_le D1
  have xmax : x ≤ D N := (rpow_le_rpow_of_exponent_le D1 (by norm_num : (1/3:ℝ) ≤ 1)).trans_eq
    (rpow_one _)
  have logCap := log_le_log (Nat.cast_pos.mpr m0) (show (m:ℝ) ≤ (N:ℝ)^3 by exact_mod_cast cap)
  rw [log_pow,Nat.cast_ofNat,←rootIdentity geo.1 geo.2.1] at logCap
  have logBound : log (m:ℝ) ≤ (3*x)*workScale N := by
    change log (m:ℝ) ≤ 3*rootScale N*workScale N
    linarith only [logCap]
  have count := Wave3GSourcePrimeBudget.count N m m0 S a (3*x) a0 H0
    (fun q hq => (marks q hq).2.2) (fun q hq => ⟨(marks q hq).1,(marks q hq).2.1⟩) logBound
  have cc : (S.card:ℝ) ≤ (3/a)*(D N)^2 := by
    apply count.trans
    calc
      _ = (3/a)*x^2 := by ring
      _  ≤  _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rpow_nonneg Dp.le _) xmax 2) (by positivity)
  have power : (D N)^6 ≤ (D N)^(6*b) :=
    pow_le_pow_right₀ D1 (by omega)
  have div : (1:ℝ)/(D N)^(6*b) ≤ 1/(D N)^6 :=
    one_div_le_one_div_of_le (pow_pos Dp _) power
  apply (mul_le_mul cc div (by positivity) (by positivity)).trans
  rw [show (3/a)*(D N)^2*(1/(D N)^6)=(3/a)/(D N)^4 by field_simp]
  apply (div_le_iff₀ (pow_pos Dp _)).mpr
  have d : (12/a:ℝ) ≤ (D N)^4 := big.trans (le_self_pow₀ D1 (by decide))
  rw [show (12/a:ℝ)=4*(3/a) by ring] at d
  linarith only [d]

end Wave3GSourceTagCap

#print axioms Wave3GSourceTagCap.tail
