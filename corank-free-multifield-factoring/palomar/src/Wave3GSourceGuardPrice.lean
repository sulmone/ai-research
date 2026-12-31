/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSourceLabelDebit
public import Wave3GRationalBulkGrid

@[expose] public section

noncomputable section
namespace Wave3GSourceGuardPrice

open Real Filter IntegerInputScales Coppersmith CoppersmithUnaryPeeling
open FifthOwnRationalPopulation (timeTop)
open scoped Topology Classical
set_option maxHeartbeats 2400000

/-- The finite sum over activated primes, both terms of the label
multiplicity, and the normalized rational guard are paid relative to
the original source mean. -/
theorem debit {B margin ε L : ℝ} {s : PeelingStepR}
    (valid : PeelingStepValidAt B kappa_u eta_copp margin s)
    (stepGap : s.pHi-s.pLo+eta_copp≤3/10) 
    (small : 13*ε≤1/20) (H : ℝ) (H0 : 0≤H) :
    let b := 1/(3*kappa_u*s.pLo)
    let W := (s.pHi+B)/2
    let a := B-eta_copp
    exp ((s.a1+ε)*H)*
      (6*exp ((2*W-s.pLo-a+4*ε)*H)+3)*
      (3*exp (-((L-2*ε)*H)))*
      exp (-((2*B-s.a1-b-2*ε)*H))≤
    27*exp (((B-b-3*ε)-(L+ε)-1/20)*H) := by
  intro b W a
  obtain ⟨flat,angle⟩ := Wave3GSourceLabelDebit.exponent valid stepGap
  let Y := ((B-b-3*ε)-(L+ε)-1/20)*H
  let v := (s.a1+ε)*H+ (2*W-s.pLo-a+4*ε)*H - (L-2*ε)*H - (2*B-s.a1-b-2*ε)*H
  let w := (s.a1+ε)*H - (L-2*ε)*H - (2*B-s.a1-b-2*ε)*H
  have g : v≤Y := by
    have bill : (s.a1+ε)+(2*W-s.pLo-a+4*ε)-(L-2*ε)-(2*B-s.a1-b-2*ε)≤
        (B-b-3*ε)-(L+ε)-1/20 := by
      change 2*W-s.pLo-a+s.a1-(2*B-s.a1-b)-(B-b)≤-(1/10:ℝ) at angle
      linarith only [angle,small]
    calc
      _ = ((s.a1+ε)+(2*W-s.pLo-a+4*ε)-(L-2*ε)-(2*B-s.a1-b-2*ε))*H := by unfold v;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right bill H0
  have h : w≤Y := by
    have bill : (s.a1+ε)-(L-2*ε)-(2*B-s.a1-b-2*ε)≤(B-b-3*ε)-(L+ε)-1/20 := by
      change s.a1-(2*B-s.a1-b)-(B-b)≤-(2/5:ℝ) at flat
      linarith only [flat,small]
    calc
      _ = ((s.a1+ε)-(L-2*ε)-(2*B-s.a1-b-2*ε))*H := by unfold w;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right bill H0
  have ev : 18*exp v≤18*exp Y := mul_le_mul_of_nonneg_left (exp_le_exp.mpr g) (by norm_num)
  have ew : 9*exp w≤9*exp Y := mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (by norm_num)
  have p₁ : exp ((s.a1+ε)*H)*exp ((2*W-s.pLo-a+4*ε)*H)*exp (-((L-2*ε)*H))*
      exp (-((2*B-s.a1-b-2*ε)*H))=exp v := by
    rw [←exp_add,←exp_add,←exp_add]
    simp only [v,sub_eq_add_neg]
  have p₂ : exp ((s.a1+ε)*H)*exp (-((L-2*ε)*H))*exp (-((2*B-s.a1-b-2*ε)*H))=exp w := by
    rw [←exp_add,←exp_add]
    simp only [w,sub_eq_add_neg]
  calc
    _ = 18*(exp ((s.a1+ε)*H)*exp ((2*W-s.pLo-a+4*ε)*H)*exp (-((L-2*ε)*H))*
        exp (-((2*B-s.a1-b-2*ε)*H)))+
        9*(exp ((s.a1+ε)*H)*exp (-((L-2*ε)*H))*exp (-((2*B-s.a1-b-2*ε)*H))) := by ring
    _ = _ := by rw [p₁,p₂]
    _ ≤ _ := (add_le_add ev ew).trans_eq (by ring)

/-- The polynomial cost of both grid guards has zero H exponent.
This is the same actual printed angle bins and input-bit cube used
in the rational guard, with no independence or proxy stochasticity. -/
theorem grid_prefactor (C ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀j : ℕ,j=ShortDescent.angleBins N ∨ j=N.size^3 →
      C*(N.size:ℝ)^2*(j:ℝ)^4≤exp (ε*H N) := by
  filter_upwards [OriginalMainProxyRadial.sizePrice,geometry,Dtop.eventually_ge_atTop (max 2 C),
    OriginalWeightedExcess.exponentialReserve 0 90 (ε/2) (by norm_num) (by norm_num) (by positivity),
    OriginalWeightedExcess.meshPrices 0 0 (ε/8) le_rfl le_rfl (by positivity)]
    with N size geo big reserve mesh
  intro j h
  let d := D N
  let R := (N.size:ℝ)
  have d1 : 1≤d := geo.1
  have dp := zero_lt_one.trans_le d1
  have d2 : 2≤d := (le_max_left _ _).trans big
  have Cd : C≤d := (le_max_right _ _).trans big
  have R0 : 0≤R := Nat.cast_nonneg _
  have R6 : R≤d^6 := by
    apply size.trans
    rw [←rpow_natCast,rpow_def_of_pos dp,exp_le_exp]
    have LL : L N≤2*log d := by
      change log (2*d)≤_
      rw [log_mul (by norm_num) dp.ne']
      linarith only [log_le_log (by norm_num : (0:ℝ)<2) d2]
    norm_num only [Nat.cast_ofNat]
    linarith only [LL]
  have absorb : d^(90:ℝ)≤exp ((ε/2)*H N) := by
    have lo : exp (-(ε/2)*H N)≤d^(-(90:ℝ)) := by simpa only [zero_mul,zero_add] using reserve
    have cap := log_le_log (exp_pos _) lo
    rw [log_exp,log_rpow dp] at cap
    rw [rpow_def_of_pos dp,exp_le_exp]
    linarith only [cap]
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg dp.le _) (zero_le_one.trans geo.2.1)
  have coarse : C*R^2≤d^13 :=
    (mul_le_mul Cd (pow_le_pow_left₀ R0 R6 2) (sq_nonneg R) dp.le).trans_eq (by ring)
  rcases h with h|h
  · subst j
    let J := (ShortDescent.angleBins N:ℝ)
    have jP : 0<J := Nat.cast_pos.mpr mesh.1
    have jExp : J≤exp ((ε/8)*H N) := by
      have t := mesh.2.2
      change J*exp (-(ε/8)*H N)≤d^(-(0*B N+0)) at t
      simp only [zero_mul,zero_add,neg_zero,rpow_zero] at t
      rw [show -(ε/8)*H N=-((ε/8)*H N) by ring,exp_neg,←one_div,←div_eq_mul_one_div] at t
      exact (div_le_one (exp_pos _)).mp t
    have J4 : J^4≤exp ((ε/2)*H N) := by
      apply (pow_le_pow_left₀ jP.le jExp 4).trans_eq
      rw [←exp_nat_mul]
      congr 1
      push_cast
      ring
    have r : d^13≤exp ((ε/2)*H N) := by
      rw [←rpow_natCast]
      exact (rpow_le_rpow_of_exponent_le d1 (by norm_num)).trans absorb
    apply (mul_le_mul (coarse.trans r) J4 (pow_nonneg jP.le _) (exp_pos _).le).trans_eq
    rw [←exp_add]
    congr 1
    ring
  · subst j
    rw [Nat.cast_pow,←pow_mul]
    have p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ R0 R6 12) (pow_nonneg dp.le 13)
    have q := (mul_le_mul_of_nonneg_right coarse (pow_nonneg R0 12)).trans ((mul_comm (d^13) (R^12)).le.trans p)
    have degree : C*R^2*R^12≤d^85 := q.trans_eq (by rw [←pow_mul,←pow_add])
    have high : d^85≤d^(90:ℝ) := (pow_le_pow_right₀ d1 (show 85≤90 by decide)).trans_eq (by norm_num [rpow_natCast])
    exact degree.trans (high.trans
      (absorb.trans (exp_le_exp.mpr (by linarith only [mul_nonneg ep.le H0]))))

end Wave3GSourceGuardPrice

#print axioms Wave3GSourceGuardPrice.debit
#print axioms Wave3GSourceGuardPrice.grid_prefactor
