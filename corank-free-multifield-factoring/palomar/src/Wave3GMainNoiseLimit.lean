/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainTerminalBox
public import Wave3GPrivateTenMainInputs

@[expose] public section

noncomputable section
namespace Wave3GMainNoiseLimit

open Filter Real FifthOwnRationalPopulation FifthWindowCase
open Wave3GPrivateTenMainInputs (sigma base width)
open Wave3GMainTerminalRoom
open AuxiliaryPrintedScales (logBitCost)
open MainPrivateEntropyLimit (topRate topCutoff)
open scoped Topology

private theorem base_limit {B : ℚ} (bp : (0:ℝ)<B) :
    Tendsto (fun N => (base N B:ℝ)/workScale N) atTop (𝓝 0) := by
  have s := (LatePrivateCutoffs.units_limit bp).mul AuxiliaryPrintedEndpoint.timeFraction
  rw [mul_zero] at s
  have t := s.div_const (log 2)
  rw [zero_div] at t
  apply t.congr'
  filter_upwards [timeTop.eventually_gt_atTop 0] with N H0
  unfold base LatePrivateCutoffs.units
  rw [Nat.size_pow,Nat.add_sub_cancel,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  field_simp [H0.ne',(log_pos (by norm_num : (1:ℝ)<2)).ne']

/-- The stock outer top and the retimed base give the physical
logarithmic Main noise rate used by the terminal box. -/
theorem noise_scale {B : ℚ} (bp : (0:ℝ)<B) :
    Tendsto (fun N => log (sigma N B:ℝ)/workScale N) atTop (𝓝 mainNoiseRate) := by
  let d : ℕ→ℝ := fun N => (boxBits (topBits N) (base N B):ℝ)
  let L : ℕ→ℝ := fun N => (5001/10000:ℝ)*topBits N+(5099/10000:ℝ)*base N B
  have widthLo : ∀ N, L N≤d N := by
    intro N
    have b : 5001*topBits N+5099*base N B≤10000*boxBits (topBits N) (base N B) := by
      unfold boxBits
      omega
    have h : (5001:ℝ)*topBits N+5099*base N B≤10000*d N := by dsimp only [d]; exact_mod_cast b
    dsimp only [L]
    linarith only [h]
  have widthHi : ∀ N, d N≤L N+1 := by
    intro N
    have b : 10000*boxBits (topBits N) (base N B)≤5001*topBits N+5099*base N B+10000 := by
      unfold boxBits
      omega
    have h : (10000:ℝ)*d N≤5001*topBits N+5099*base N B+10000 := by dsimp only [d]; exact_mod_cast b
    dsimp only [L]
    linarith only [h]
  have constRate := (topCutoff.const_mul (5001/10000:ℝ)).add
    ((base_limit bp).const_mul (5099/10000:ℝ))
  rw [mul_zero,add_zero] at constRate
  have Lt : Tendsto (fun N => L N/workScale N) atTop (𝓝 ((5001/10000:ℝ)*topRate)) := by
    apply constRate.congr
    intro N
    simp only [L,add_div,mul_div_assoc]
  have Ut := Lt.add workTop.inv_tendsto_atTop
  rw [add_zero] at Ut
  have dt : Tendsto (fun N => d N/workScale N) atTop (𝓝 ((5001/10000:ℝ)*topRate)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' Lt Ut
    · filter_upwards [workTop.eventually_ge_atTop 0] with N W0
      exact div_le_div_of_nonneg_right (widthLo N) W0
    · filter_upwards [workTop.eventually_ge_atTop 0] with N W0
      change d N/workScale N ≤ L N/workScale N + (workScale N)⁻¹
      rw [←one_div,←add_div]
      exact div_le_div_of_nonneg_right (widthHi N) W0
  have sum := (dt.const_mul (2*log 2)).add (logBitCost.const_mul 10)
  rw [mul_zero,add_zero] at sum
  have constEq : (2*log 2)*((5001/10000:ℝ)*topRate) = mainNoiseRate := by
    unfold topRate mainNoiseRate
    field_simp [(log_pos (by norm_num : (1:ℝ)<2)).ne']
    ring
  rw [constEq] at sum
  apply sum.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N pos
  have sizeP : (0:ℝ)<N.size := Nat.cast_pos.mpr (Nat.size_pos.mpr pos)
  have powP : (0:ℝ)<width N B (Wave3GPrivateTenMainInputs.top N) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  unfold sigma
  push_cast
  rw [log_mul (pow_pos powP 2).ne' (pow_pos sizeP 10).ne',log_pow,log_pow,add_div]
  simp only [width,Wave3GPrivateTenMainInputs.top,Nat.cast_pow,Nat.cast_ofNat,log_pow,d]
  ring

end Wave3GMainNoiseLimit

#print axioms Wave3GMainNoiseLimit.noise_scale
