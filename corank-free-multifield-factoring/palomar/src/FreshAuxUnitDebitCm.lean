/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FreshAuxReachedLawCm
public import Wave3GSourceGuardPrice

@[expose] public section

/-! Charge nonunit auxiliary addresses by the number of prime divisors
of the original modulus. The bound applies uniformly to every score. -/
noncomputable section
namespace FreshAuxUnitDebitCm

open Real Finset FiniteExpectation FifthIncoming OriginalFieldLaw Filter IntegerInputScales
open AuxiliaryPrintedScales FifthOwnRationalPopulation
open scoped Classical

set_option maxRecDepth 21500
set_option maxHeartbeats 2700000

private def blocked (N M : ℕ) : Finset ℕ :=
  (fieldPrimes M).filter (fun q => ¬IsUnit (q : ZMod N))

private theorem divides {N M q : ℕ} (positive : 0 < N) (h : q ∈ blocked N M) :
    q ∈ N.primeFactors := by
  obtain ⟨field, bad⟩ := Finset.mem_filter.mp h
  have prime := (Finset.mem_filter.mp field).2
  have factor : q ∣ N := by
    by_contra miss
    apply bad
    exact (ZMod.isUnit_iff_coprime q N).mpr (prime.coprime_iff_not_dvd.mpr miss)
  exact Nat.mem_primeFactors.mpr ⟨prime, factor, positive.ne'⟩

private theorem card_bound {N M : ℕ} (positive : 0 < N) :
    (blocked N M).card ≤ N.size := by
  have subset : blocked N M ⊆ N.primeFactors := fun _ h =>
    divides positive h
  have product : ∏ q ∈ blocked N M, q ∣ N :=
    (prod_dvd_prod_of_subset _ _ id subset).trans (Nat.prod_primeFactors_dvd N)
  have floor : 2^(blocked N M).card ≤ ∏ q ∈ blocked N M, q := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod
      (s := blocked N M) (f := fun _ : ℕ => 2) (g := fun q => q)
      (fun q h => (Nat.prime_of_mem_primeFactors (subset h)).two_le)
  have size : 2^(blocked N M).card < 2^N.size :=
    (floor.trans (Nat.le_of_dvd positive product)).trans_lt (Nat.lt_size_self N)
  by_contra! big
  exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) big.le)) size

theorem unit_mass {N M : ℕ} (positive : 0 < N) (environment : 0 < envSize M) :
    (PhysicalUnmarkedLaw.rational M environment).prob (fun a => ¬IsUnit (a.1 : ZMod N)) ≤
      (N.size : ℝ) * M / envSize M := by
  have eq : (PhysicalUnmarkedLaw.rational M environment).prob (fun a => ¬IsUnit (a.1 : ZMod N)) =
      originalMean M (fun Q _ => if ¬IsUnit (Q : ZMod N) then (1:ℝ) else 0) := by
    unfold Law.prob
    rw [←PhysicalUnmarkedLaw.rationalMean M environment
      (fun Q _ => if ¬IsUnit (Q : ZMod N) then (1:ℝ) else 0)]
    apply (PhysicalUnmarkedLaw.rational M environment).congr
    intro a _
    by_cases h : IsUnit (a.1 : ZMod N) <;> simp [h]
  rw [eq]
  unfold originalMean
  have sum : (∑ Q ∈ fieldPrimes M, ∑ r ∈ offsets M,
      if ¬IsUnit (Q : ZMod N) then (1:ℝ) else 0) =
      ((blocked N M).card : ℝ) * ((offsets M).card : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [←Finset.sum_filter]
    simp [blocked]
  rw [sum]
  have offsets : (offsets M).card ≤ M := by
    unfold offsets
    rw [Nat.card_Ioc]
    omega
  exact div_le_div_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr (card_bound positive)) (Nat.cast_le.mpr offsets)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)) environment.le

theorem eventual (rh : RiemannHypothesis) {δ : ℝ} (dp : 0 < δ) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∃ room : 0 < envSize (height δ N),
      (PhysicalUnmarkedLaw.rational (height δ N) room).prob
        (fun a => ¬IsUnit (a.1 : ZMod N)) ≤ exp (-(K * H N)) := by
  let c := 1 / (2*δ)
  have cp : 0 < c := by positivity
  filter_upwards [AuxiliaryFieldGeometry.logHeightBound δ dp,
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually_ge_atTop 32,
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually AuxiliaryFieldGeometry.priceSmall,
    scaleTop.eventually_ge_atTop ((K+1)/c), scaleTop.eventually_ge_atTop (1/δ+1),
    timeTop.eventually_gt_atTop 0, geometry, eventually_gt_atTop (0:ℕ),
    Wave3GSourceGuardPrice.grid_prefactor 64 1 zero_lt_one]
    with N scale large price wide tall Hp geo Np pref
  let M := height δ N
  have Mone : (1:ℝ) < M := Nat.one_lt_cast.mpr ((by decide : 1 < 32).trans_le large)
  have logPos : 0 < log (M:ℝ) := log_pos Mone
  have heightPos := scale.1
  have bottom := envLower rh large price
  have room : 0 < envSize M := (by positivity : (0:ℝ) < (M:ℝ)^2/(64*log (M:ℝ))).trans_le bottom
  refine ⟨room, (unit_mass Np room).trans ?_⟩
  have bitSize : (log (M:ℝ)) ≤ N.size := by
    have wp : 0 ≤ workScale N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) Hp.le
    have mlog := scale.2.2.trans (mul_le_mul_of_nonneg_right tall wp)
    rw [rootIdentity geo.1 geo.2.1] at mlog
    have lt := log_le_log (Nat.cast_pos.mpr Np) (Nat.cast_le.mpr (Nat.lt_size_self N).le)
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at lt
    have two : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mlog.trans (lt.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) two))
  have volume : 64 * (N.size:ℝ)^2 ≤ exp (H N) := by
    have j : (1:ℝ) ≤ ((N.size^3:ℕ):ℝ) := Nat.one_le_cast.mpr
      (Nat.one_le_pow _ _ (Nat.size_pos.mpr Np))
    have more := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 4) j)
      (show 0 ≤ 64 * (N.size:ℝ)^2 by positivity)
    simpa only [mul_one, one_mul] using more.trans (pref (N.size^3) (Or.inr rfl))
  have numerator : 64 * (N.size:ℝ) * log (M:ℝ) ≤ exp (H N) := by
    apply le_trans (mul_le_mul_of_nonneg_left bitSize (by positivity)) _
    convert volume using 1; ring
  have heightFloor : exp ((K+1)*H N) ≤ (M:ℝ) := by
    apply (le_log_iff_exp_le heightPos).mp
    have cover := (div_le_iff₀ cp).mp wide
    have aligned : (K+1)*H N ≤ c*workScale N := by
      unfold workScale
      simpa only [mul_comm (rootScale N) c, mul_assoc] using mul_le_mul_of_nonneg_right cover Hp.le
    exact aligned.trans scale.2.1
  calc
    _ ≤ (N.size : ℝ)*M/((M:ℝ)^2/(64*log (M:ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) bottom
    _ = (64*(N.size:ℝ)*log (M:ℝ))/M := by
      field_simp [heightPos.ne', logPos.ne']
    _ ≤ exp (H N)/exp ((K+1)*H N) :=
      (div_le_div_of_nonneg_right numerator heightPos.le).trans
        (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) heightFloor)
    _ = _ := by rw [←exp_sub]; congr 1; ring

end FreshAuxUnitDebitCm

#print axioms FreshAuxUnitDebitCm.unit_mass
