/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenArrayRateCm

@[expose] public section

/-! Charge only the screens actually visited before an early private factor.
The existing finite charge accepts any reached prefix length. -/
noncomputable section
namespace NumericPrivateScreenPrefixRateCm

open Filter Finset Real IntegerInputScales
open FifthOwnRationalPopulation (timeTop)
open KalaiClassLaw (Reduced)
open MainPrivateScreenReports (State)
open ConfigurablePrivateScreensCm (Charged)
open TenScreenNumericCm (window)
open Wave3GPrivateTenCenteredPrefix (quotaForms)
open Wave3GPrivateTenCenteredVisit (raw rawRate capVisits before)
open scoped BigOperators Topology

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Use the raw array length only as an upper bound on the number of
local polynomials. The ten report sums use the actual reached norms. -/
theorem charged_prefix_rate {B ζ : ℚ} (base : (19/20 : ℝ) ≤ B) (extra : (0 : ℝ) < ζ) :
    ∀ᶠ N : ℕ in atTop, ∀ (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
      (rows : ℕ) (_prefixSize : rows ≤ raw N B ζ)
      (norm : Fin rows → Reduced N) (_fit : ∀ t, (norm t).a ≤ N)
      (work : Fin rows → ℕ),
      (∀ t, ∃ (s : State (norm t).a) (coins : List Bool) (out : Option (State (norm t).a))
        (tail : List Bool), Charged rh grh N (List.ofFn (window N)) s coins out tail (work t)) →
      (∀ i : Fin 10,
        MainPrivateQuotaRun.count (fun z => z ∈ quotaForms N (before i)) norm ≤ capVisits N B ζ i) →
      ((∑ t : Fin rows, (work t + 1 : ℕ)) : ℝ) ≤ exp ((2*(B + ζ/2 : ℚ) - 1/2000) * H N) := by
  obtain ⟨d, finite⟩ := TenScreenArrayClockCm.finite_charge
  let C : ℝ := 12 * 2^d
  let budget : ℝ := 2*(B + ζ/2 : ℚ) - 1/1000
  have raised : (19/20 : ℝ) ≤ (B + ζ/2 : ℚ) := by push_cast; linarith only [base, extra]
  have rawPos : (0 : ℝ) < rawRate B ζ := by unfold rawRate; push_cast; linarith only [base, extra]
  have rawLimit := (LatePrivateCutoffs.units_limit rawPos).eventually
    (gt_mem_nhds (show (rawRate B ζ : ℝ) < (rawRate B ζ : ℝ) + 1/100 by linarith))
  have spare : (rawRate B ζ : ℝ) + 1/100 + 1/100 ≤ budget := by
    unfold rawRate budget
    push_cast
    linarith only [base, extra]
  filter_upwards [TenScreenGatePriceCm.report_aggregate raised, rawLimit,
    LateInternalOverhead.polynomial (1/100) C (by norm_num) (by unfold C; positivity) d,
    timeTop.eventually_ge_atTop (2000 * log 2), timeTop.eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℕ)] with N gate rawUpper poly room Hp pos
  intro rh grh rows prefixSize norm fit work traces sites
  have charged := finite rh grh pos norm fit work traces
  have rowPos : 0 < (raw N B ζ : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have rawPrice : (raw N B ζ : ℝ) ≤ exp (((rawRate B ζ : ℝ) + 1/100) * H N) :=
    (log_le_iff_le_exp rowPos).mp ((div_lt_iff₀ Hp).mp rawUpper).le
  have localPrice : (11 * (N.size + 2)^d + 1 : ℝ) ≤ exp ((1/100 : ℝ) * H N) := by
    have one : (1 : ℝ) ≤ ((N.size : ℝ) + 2)^d :=
      one_le_pow₀ (by have n : (0 : ℝ) ≤ N.size := Nat.cast_nonneg _; linarith)
    have power : ((N.size : ℝ) + 2)^d ≤ (2 : ℝ)^d * ((N.size : ℝ) + 1)^d := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have n : (0 : ℝ) ≤ N.size := Nat.cast_nonneg _
      linarith
    apply le_trans _ poly
    unfold C
    calc
      _ ≤ 12 * ((N.size : ℝ) + 2)^d := by linarith only [one]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left power (by norm_num)
  have localTotal : (raw N B ζ : ℝ) * (11 * (N.size + 2)^d + 1) ≤ exp (budget * H N) := calc
    _ ≤ exp (((rawRate B ζ : ℝ) + 1/100) * H N) * exp ((1/100 : ℝ) * H N) :=
      mul_le_mul rawPrice localPrice (by positivity) (exp_pos _).le
    _ = exp (((rawRate B ζ : ℝ) + 1/100 + 1/100) * H N) := by rw [← exp_add]; congr 1; ring
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonneg_right spare Hp.le)
  have gateTotal := gate (fun i => MainPrivateQuotaRun.count (fun z => z ∈ quotaForms N (before i)) norm) sites
  have castCharge := Nat.cast_le (α := ℝ).mpr charged
  push_cast at castCharge
  have ratio : log 2 ≤ H N / 2000 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2000)).mpr
    (by linarith only [room])
  have twice : 2 * exp (budget * H N) ≤ exp ((2*(B + ζ/2 : ℚ) - 1/2000) * H N) := calc
    _ = exp (log 2) * exp (budget * H N) := by rw [exp_log (by norm_num : (0 : ℝ) < 2)]
    _ = exp (log 2 + budget * H N) := (exp_add _ _).symm
    _ ≤ _ := by
      apply exp_le_exp.mpr
      unfold budget
      linarith only [ratio]
  simp only [Nat.cast_add, Nat.cast_one]
  apply le_trans _ twice
  apply castCharge.trans
  have total := add_le_add localTotal gateTotal
  change _ ≤ exp (budget * H N) + exp (budget * H N) at total
  have prefixLocal : (rows : ℝ) * (11 * (N.size + 2)^d + 1) ≤
      (raw N B ζ : ℝ) * (11 * (N.size + 2)^d + 1) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr prefixSize) (by positivity)
  linarith only [total,prefixLocal]

end NumericPrivateScreenPrefixRateCm

#print axioms NumericPrivateScreenPrefixRateCm.charged_prefix_rate
