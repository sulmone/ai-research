/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenCenteredVisit
public import FifthOwnRationalPopulation
public import IntegerInputScales
import all FifthOwnRationalPopulation
import all IntegerInputScales

@[expose] public section

/-! Eventual exponential bound `(raw N Bpriv ζ : ℝ) ≤ exp (3 * H N)`. -/
noncomputable section
namespace Wave3GConcreteRawRateBoundCm

open Filter Real IntegerInputScales
open Wave3GPrivateTenCenteredVisit (raw rawRate)
open scoped Topology

set_option autoImplicit false

theorem rawRate_lt_three {Bpriv ζ : ℚ} (hB : (Bpriv : ℝ) < 1)
    (hζ : (ζ : ℝ) ≤ 1 / 4000) :
    (rawRate Bpriv ζ : ℝ) < 3 := by
  unfold rawRate
  push_cast
  linarith only [hB, hζ]

theorem raw_le_exp_three {Bpriv ζ : ℚ} (hBp : (0 : ℝ) < Bpriv) (hB : (Bpriv : ℝ) < 1)
    (hζp : (0 : ℝ) < ζ) (hζ : (ζ : ℝ) ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (raw N Bpriv ζ : ℝ) ≤ Real.exp ((3 : ℝ) * H N) := by
  have hrate_pos : (0 : ℝ) < (rawRate Bpriv ζ : ℝ) := by
    unfold rawRate
    push_cast
    linarith only [hBp, hζp]
  have hrate_lt : (rawRate Bpriv ζ : ℝ) < 3 := rawRate_lt_three hB hζ
  have hlim := (LatePrivateCutoffs.units_limit hrate_pos).eventually (gt_mem_nhds hrate_lt)
  have hHpos : ∀ᶠ N : ℕ in Filter.atTop, (0 : ℝ) < H N :=
    FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0
  filter_upwards [hlim, hHpos] with N hlt hH
  by_cases hpos : (0 : ℝ) < (raw N Bpriv ζ : ℝ)
  · have hlog : Real.log (raw N Bpriv ζ : ℝ) < (3 : ℝ) * H N := (div_lt_iff₀ hH).mp hlt
    calc (raw N Bpriv ζ : ℝ) = Real.exp (Real.log (raw N Bpriv ζ : ℝ)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp ((3 : ℝ) * H N) := Real.exp_le_exp.mpr hlog.le
  · linarith only [hpos, Real.exp_pos ((3 : ℝ) * H N)]

end Wave3GConcreteRawRateBoundCm

#print axioms Wave3GConcreteRawRateBoundCm.rawRate_lt_three
#print axioms Wave3GConcreteRawRateBoundCm.raw_le_exp_three
