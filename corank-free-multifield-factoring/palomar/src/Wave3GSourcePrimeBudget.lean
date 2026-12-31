/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCollisionRate

@[expose] public section

noncomputable section
namespace Wave3GSourcePrimeBudget

open Real Finset IntegerInputScales
open FifthOwnRationalPopulation (rootScale workScale)
open scoped Classical

/-- The source norm can contribute only O(rootScale) distinct activated
primes. The actual set is a subset of its prime divisors, including when
one is also the chosen parent. -/
theorem count (N m : ℕ) (mp : 0 < m) (S : Finset ℕ) (a A : ℝ)
    (ap : 0<a) (Hp : 0 < H N) (large : ∀p∈S,exp (a*H N)≤(p:ℝ))
    (divides : ∀p∈S,p.Prime ∧ p∣m) (cap : log (m:ℝ)≤A*workScale N) :
    (S.card:ℝ)≤(A/a)*rootScale N := by
  have subset : S⊆m.primeFactors := by
    intro p pm
    exact Nat.mem_primeFactors.mpr ⟨(divides p pm).1,(divides p pm).2,mp.ne'⟩
  have product : ∏p∈S,p ∣ m :=
    (prod_dvd_prod_of_subset _ _ _ subset).trans (Nat.prod_primeFactors_dvd m)
  have up : (∏p∈S,(p:ℝ))≤(m:ℝ) := by
    rw [←Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd mp product)
  have eLow : exp ((S.card:ℝ)*(a*H N))≤∏p∈S,(p:ℝ) := by
    rw [exp_nat_mul,←prod_const]
    exact prod_le_prod₀ (fun p _ => (exp_pos _).le) large
  have x := (Real.exp_le_exp.mp ((eLow.trans up).trans_eq (exp_log (Nat.cast_pos.mpr mp)).symm))
  have upper : (S.card:ℝ)*(a*H N)≤A*(rootScale N*H N) := x.trans cap
  have alt : (S.card:ℝ)*a≤A*rootScale N := by
    apply (mul_le_mul_iff_of_pos_right Hp).mp
    simpa only [mul_assoc] using upper
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ ap).mpr alt

end Wave3GSourcePrimeBudget

#print axioms Wave3GSourcePrimeBudget.count
