/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCollisionBudget
public import OriginalWeightedExcess
import all OriginalWeightedExcess

@[expose] public section

noncomputable section
namespace Wave3GCollisionRate

open Filter Real Finset IntegerInputScales FieldIncidences
open AuxiliaryPrintedScales Wave3GAncestorCofactor
open FifthOwnRationalPopulation (timeTop)
open scoped Topology Classical
set_option maxHeartbeats 2300000

/-- The finite determinant collision charge at the rounded Stage 3
widths. The number of relevant upper primes can grow quadratically in the
root scale, as supplied by the deterministic source norm cap. -/
theorem eventualCharge {κ W B a C ε : ℝ}
    (κ0 : 0<κ) (W0 : 0<W) (B0 : 0<B) (a0 : 0<a) (C0 : 0<C) (eps : 0<ε)
    (exponent0 : 0≤W+B-2*a) :
    ∀ᶠ N : ℕ in atTop, ∀ (v : Point) (S : Finset Point) (primes : Finset ℕ) (q : ℕ),
      let A := alphabet κ W N
      let V := alphabet κ B N
      let y := alphabet κ a N
      y≤q → (∀p∈primes, y≤p) → (primes.card:ℝ)≤C*D N →
      0<v.2 → v.1.Coprime v.2 → v.1≤A ∧ v.2≤A → V≤2*v.2 →
      (∀w∈S,w.1≤V ∧ w.2≤V) → (∀w∈S,(q:ℤ)∣determinant v w) →
      ((S.filter (fun w => ∃ p∈primes, (p:ℤ)∣determinant v w/(q:ℤ))).card:ℝ)≤
        exp ((W+B-2*a+ε)*H N) := by
  have topA := alphabetScale κ W κ0 W0
  have topB := alphabetScale κ B κ0 B0
  have cutoff := alphabetScale κ a κ0 a0
  have limit := (topA.add topB).sub (cutoff.const_mul 2)
  filter_upwards [limit.eventually (gt_mem_nhds (lt_add_of_pos_right (W+B-2*a) (half_pos eps))),
    OriginalWeightedExcess.exponentialReserve 0 1 (ε/4) (by norm_num) (by norm_num) (by positivity),
    timeTop.eventually_ge_atTop (log (9*C)/(ε/4)),timeTop.eventually_gt_atTop 0,geometry]
      with N ratios reserve countTime Hp geo
  intro v S primes q A V y qlo plo num vpos prim vA width sites marks
  have yPos : 0<y := Nat.pow_pos (by decide)
  have qPos : 0<q := yPos.trans_le qlo
  have charge := Wave3GCollisionBudget.collisionUnion v S primes qPos yPos plo vpos prim vA width sites marks
  have ar : 0<(A:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have vr : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have yr : 0<(y:ℝ) := Nat.cast_pos.mpr yPos
  let d := W+B-2*a+ε/2
  have d0 : 0≤d := by dsimp only [d]; linarith only [exponent0,eps]
  have lead : (A:ℝ)*(V:ℝ)/(y:ℝ)^2≤exp (d*H N) := by
    apply (log_le_iff_le_exp (div_pos (mul_pos ar vr) (sq_pos_of_pos yr))).mp
    rw [log_div (mul_pos ar vr).ne' (pow_ne_zero _ yr.ne'),log_mul ar.ne' vr.ne',log_pow,Nat.cast_ofNat]
    apply (div_le_iff₀ Hp).mp
    rw [sub_div,add_div,mul_div_assoc]
    exact ratios.le
  have quo : (A*V/(q*y):ℕ)≤A*V/(y*y) :=
    Nat.div_le_div_left (Nat.mul_le_mul_right y qlo) (Nat.mul_pos yPos yPos)
  have counted : ((A*V/(q*y):ℕ):ℝ)≤exp (d*H N) := by
    have quo' : ((A*V/(q*y):ℕ):ℝ)≤((A*V/(y*y):ℕ):ℝ) := Nat.cast_le.mpr quo
    have rat : ((A*V/(y*y):ℕ):ℝ)≤(A:ℝ)*(V:ℝ)/(y:ℝ)^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos yr)).mpr
      simpa only [Nat.cast_mul,pow_two] using
        (Nat.cast_le.mpr (Nat.div_mul_le_self (A*V) (y*y)) : ((A*V/(y*y)*(y*y):ℕ):ℝ)≤((A*V:ℕ):ℝ))
    exact quo'.trans (rat.trans lead)
  have E : 1≤exp (d*H N) := one_le_exp (mul_nonneg d0 Hp.le)
  have bound : (3*(2*((A*V/(q*y):ℕ):ℝ)+1))≤9*exp (d*H N) := by
    linarith only [counted,E]
  have D1 := geo.1
  have Dp := zero_lt_one.trans_le D1
  have DPay : D N≤exp ((ε/4)*H N) := by
    rw [zero_mul,zero_add,neg_mul,exp_neg,rpow_neg Dp.le,rpow_one,←one_div,←one_div] at reserve
    exact le_of_one_div_le_one_div (exp_pos _) reserve
  have cPos : 0<9*C := by positivity
  have CPay : 9*C≤exp ((ε/4)*H N) := (log_le_iff_le_exp cPos).mp (by
    rw [mul_comm (ε/4) (H N)]
    exact (div_le_iff₀ (by positivity : 0<ε/4)).mp countTime)
  have primesPay : 9*(primes.card:ℝ)≤exp ((ε/2)*H N) := by
    have h := mul_le_mul (CPay) DPay
      Dp.le
      (exp_pos _).le
    have q := mul_le_mul_of_nonneg_left num (by norm_num : (0:ℝ)≤9)
    rw [←exp_add] at h
    calc
      _ ≤ (9*C)*D N := q.trans_eq (by ring)
      _ ≤ _ := h.trans_eq (by congr 1; ring)
  calc
    _ ≤ (primes.card:ℝ)*(3*(2*((A*V/(q*y):ℕ):ℝ)+1)) := by exact_mod_cast charge
    _ ≤ (primes.card:ℝ)*(9*exp (d*H N)) := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)
    _ = (9*(primes.card:ℝ))*exp (d*H N) := by ring
    _ ≤ exp ((ε/2)*H N)*exp (d*H N) := mul_le_mul_of_nonneg_right primesPay (exp_pos _).le
    _ = _ := by rw [←exp_add]; congr 1; dsimp only [d]; ring

end Wave3GCollisionRate

#print axioms Wave3GCollisionRate.eventualCharge
