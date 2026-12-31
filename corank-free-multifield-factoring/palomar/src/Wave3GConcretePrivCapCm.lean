/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalScheduledWinsCm
public import CofinalPrivateSizeRatesCm
public import BitYCutoffCm
public import CoppersmithConstants

@[expose] public section

/-! Derive `(B privateRates : ℝ) < 1` directly from the clock-room hypothesis
`2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k` and `0 < z`. -/
noncomputable section
namespace Wave3GConcretePrivCapCm

open Real
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B)
open RationalBandSpecsCm (value)

set_option autoImplicit false

theorem C_m_lt_195 : Coppersmith.C_m < (195 / 100 : ℝ) := by
  have hsqrt : Real.sqrt 13 < (361 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hcube : Coppersmith.C_m ^ 3 < (195 / 100 : ℝ) ^ 3 := by
    have hcm3 : Coppersmith.C_m ^ 3 = (92 + 26 * Real.sqrt 13) / 27 := by
      unfold Coppersmith.C_m
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hcm3]
    linarith
  have hnn : (0 : ℝ) ≤ Coppersmith.C_m := Coppersmith.C_m_pos.le
  nlinarith [sq_nonneg Coppersmith.C_m, sq_nonneg (195 / 100 : ℝ),
    mul_nonneg hnn (by norm_num : (0 : ℝ) ≤ 195 / 100)]

theorem coefficient_lt_two (k : ℕ) : CofinalScheduledWinsCm.coefficient k < 2 := by
  change (BitYCutoffCm.coefficient (ScheduledNativeClockCm.gen k) : ℝ) < 2
  have hup := (BitYCutoffCm.coefficient_bounds (ScheduledNativeClockCm.gen k)).2
  have hpow : (1024 : ℝ) ≤ (2 : ℝ) ^ (ScheduledNativeClockCm.gen k + 10) := by
    have h1 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ (ScheduledNativeClockCm.gen k + 10) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 10 _)
    norm_num at h1 ⊢
    exact h1
  have hfrac : (17 : ℝ) / (2 : ℝ) ^ (ScheduledNativeClockCm.gen k + 10) ≤ 17 / 1024 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow
  linarith [C_m_lt_195, hup, hfrac]

theorem privCap_lt_one (privateRates : Parameters) (z : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ))
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k) :
    (B privateRates : ℝ) < 1 := by
  have h2 := coefficient_lt_two k
  change (value privateRates.base : ℝ) < 1
  linarith

end Wave3GConcretePrivCapCm

#print axioms Wave3GConcretePrivCapCm.C_m_lt_195
#print axioms Wave3GConcretePrivCapCm.coefficient_lt_two
#print axioms Wave3GConcretePrivCapCm.privCap_lt_one
