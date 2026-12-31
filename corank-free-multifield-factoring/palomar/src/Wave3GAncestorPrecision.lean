/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorPlaneLaw
public import PhysicalAuxiliaryLatticeTail
public import OriginalPhysicalSetupPool
import all PhysicalAuxiliaryLatticeTail
import all OriginalPhysicalSetupPool

@[expose] public section

noncomputable section
namespace Wave3GAncestorPrecision

open Filter Real IntegerInputScales GaussianFibres AuxiliaryPrintedScales
open FifthOwnRationalPopulation (timeTop)
open scoped Classical Topology
open private slotOverhead from OriginalPhysicalSetupPool

/-- A fixed exponential bound on a lattice column or residue-period
norm can be absorbed by Brown's printed width. The conditional
Gaussian comparison has an arbitrarily small exponential error. -/
theorem tilted (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ (d : ℕ) (W : ℝ),
      d ≤ N.size → 0 < W → W ≤ exp (C*H N) →
      let e := thetaError ((noise N:ℝ)/W)
      0 ≤ e ∧ e < 1 ∧ (1+e)^d/(1-e)^d-1 ≤ exp (-(K*H N))/16 := by
  have bitsTop : Tendsto (fun N : ℕ => (N.size:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp InputDegreeScale.sizeTop
  filter_upwards [AuxiliaryActualRootLaw.wide 1 zero_lt_one,
    PhysicalAuxiliaryLatticeTail.noiseDominates 1 1 (C+3) (by norm_num) (by norm_num)
      (by linarith only [hC]),
    slotOverhead, timeTop.eventually_ge_atTop 0, bitsTop.eventually_ge_atTop (K+2048)] with N wide noiseBound slots H0 big
  intro d W fit W0 Wcap e
  let j := (N.size:ℝ)
  let s := (noise N:ℝ)/W
  have j1 : 1 ≤ j := by linarith only [big, hK]
  have j2 : 2 ≤ j := by linarith only [big, hK]
  have j0 : 0 < j := zero_lt_one.trans_le j1
  have sigma : 0 < (noise N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have bigW : log W ≤ C*H N := (log_le_iff_le_exp W0).mpr Wcap
  have Hle : H N ≤ j := by
    have cap : H N ≤ sqrt j := by simpa only [one_mul] using wide
    exact cap.trans (sqrt_le_iff.mpr ⟨j0.le, le_self_pow₀ j1 (by decide : (2:ℕ)≠0)⟩)
  have logJ : log j ≤ H N := (log_le_iff_le_exp j0).mpr (by
    change j+1 ≤ exp (H N) at slots
    linarith only [slots])
  have wideS : j ≤ s := by
    exact (log_le_log_iff j0 (div_pos sigma W0)).mp (by
      rw [log_div sigma.ne' W0.ne']
      linarith only [logJ, bigW, noiseBound.1,H0])
  have s2 := j2.trans wideS
  have sd : (d:ℝ) ≤ j := Nat.cast_le.mpr fit
  have expArg : K*H N + log (1024*((d:ℝ)+1)) ≤ Real.pi*s^2 := by
    have pi : 1 ≤ Real.pi := by linarith only [Real.pi_gt_three]
    have jS := pow_le_pow_left₀ j0.le wideS 2
    have price := log_le_sub_one_of_pos (show 0 < 1024*((d:ℝ)+1) by positivity)
    have larger := mul_le_mul_of_nonneg_right big j0.le
    have Hpaid := mul_le_mul_of_nonneg_left Hle hK
    have sqPaid := le_mul_of_one_le_left (sq_nonneg s) pi
    nlinarith only [price, larger, Hpaid, sqPaid, jS, sd, j1]
  have eps0 : 0 ≤ e := thetaErrorNonneg (div_pos sigma W0)
  have flat : e ≤ 1/2 :=
    (thetaErrorAntitone (by norm_num : (0:ℝ)<2) s2).trans GaussianContent.flatTwo
  exact ⟨eps0, flat.trans_lt (by norm_num),
    GaussianErrorPrices.tilted d s (K*H N) (j0.trans_le wideS) (mul_nonneg hK H0) expArg⟩

end Wave3GAncestorPrecision

#print axioms Wave3GAncestorPrecision.tilted
