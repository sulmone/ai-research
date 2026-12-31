/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSourcePrimeBudget

@[expose] public section

noncomputable section
namespace Wave3GSourceEighth

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open scoped Topology Classical

/-- The physical cubic norm cap pays a sharper exact-fibre debit,
leaving room for the separate central representative guard. -/
theorem actual (a : ℝ) (ap : 0<a) :
    ∀ᶠ N : ℕ in atTop,∀(m : ℕ),0 < m → m≤N^3 → ∀ (S : Finset ℕ) (b : ℕ),
    0<b → (∀q∈S,q.Prime ∧ q∣m ∧ exp (a*H N)≤(q:ℝ)) →
    (S.card:ℝ)*(1/(D N)^(6*b))≤1/8 := by
  filter_upwards [geometry,timeTop.eventually_gt_atTop 0,Dtop.eventually_ge_atTop (24/a)]
    with N geo Hp large
  intro m mp cap S b bp marks
  let D' := D N
  let x := rootScale N
  have D1 : 1≤D' := geo.1
  have Dp := zero_lt_one.trans_le D1
  have xD : x≤D' := (rpow_le_rpow_of_exponent_le D1 (by norm_num : (1/3:ℝ)≤1)).trans_eq (rpow_one _)
  have logCap := log_le_log (Nat.cast_pos.mpr mp) (show (m:ℝ)≤(N:ℝ)^3 by exact_mod_cast cap)
  rw [log_pow,Nat.cast_ofNat,←rootIdentity geo.1 geo.2.1] at logCap
  have count := Wave3GSourcePrimeBudget.count N m mp S a (3*x) ap Hp
    (fun q hq => (marks q hq).2.2) (fun q hq => ⟨(marks q hq).1,(marks q hq).2.1⟩) (by simpa only [mul_assoc,x] using logCap)
  have budget : (S.card:ℝ)≤(3/a)*D'^2 := by
    apply count.trans
    calc
      _ = (3/a)*x^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rpow_nonneg Dp.le _) xD 2) (by positivity)
  have dq : 1/D'^(6*b)≤1/D'^6 :=
    one_div_le_one_div_of_le (pow_pos Dp _) (pow_le_pow_right₀ D1 (by omega))
  apply (mul_le_mul budget dq (by positivity) (by positivity)).trans
  rw [show (3/a)*D'^2*(1/D'^6)=(3/a)/D'^4 by field_simp]
  apply (div_le_iff₀ (pow_pos Dp _)).mpr
  have p : (24/a:ℝ)≤D'^4 := large.trans (le_self_pow₀ D1 (by decide))
  rw [show (24/a:ℝ)=8*(3/a) by ring] at p
  linarith only [p]

end Wave3GSourceEighth

#print axioms Wave3GSourceEighth.actual
