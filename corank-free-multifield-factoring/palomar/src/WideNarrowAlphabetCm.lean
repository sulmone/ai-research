/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideGeometryCm
public import AuxiliaryPrintedScales
import all AuxiliaryPrintedScales

@[expose] public section

/-! The wide rational cutoff lies inside the exact narrow band ceiling,
even though the two field degrees round their alphabets differently. -/
noncomputable section
namespace WideNarrowAlphabetCm

open Real Filter IntegerInputScales AuxiliaryPrintedScales
open FifthOwnRationalPopulation (timeTop)
open RetimedWideGeometryCm (degreeRate rationalCap)
open scoped Topology

theorem coverage {B : ℝ} (positive : 0 < B) :
    ∀ᶠ N : ℕ in atTop,
      alphabet (degreeRate B) rationalCap N ≤ alphabet Coppersmith.kappa_u (103/100) N := by
  have dp : 0 < degreeRate B := by unfold degreeRate; positivity
  have rp : 0 < rationalCap := by norm_num [rationalCap]
  have lower : rationalCap < (2059/2000:ℝ) := by norm_num [rationalCap]
  have upper : (2059/2000:ℝ) < 103/100 := by norm_num
  filter_upwards [(alphabetScale (degreeRate B) rationalCap dp rp).eventually (Iio_mem_nhds lower),
    (alphabetScale Coppersmith.kappa_u (103/100) Coppersmith.kappa_u_pos
      (by norm_num)).eventually (Ioi_mem_nhds upper), timeTop.eventually_gt_atTop 0]
    with N left right Hp
  have lp : 0 < (alphabet (degreeRate B) rationalCap N : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have rp' : 0 < (alphabet Coppersmith.kappa_u (103/100) N : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have edge := ((div_lt_iff₀ Hp).mp left).trans ((lt_div_iff₀ Hp).mp right)
  exact Nat.cast_le.mp ((log_lt_log_iff lp rp').mp edge).le

end WideNarrowAlphabetCm

#print axioms WideNarrowAlphabetCm.coverage
