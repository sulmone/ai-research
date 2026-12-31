/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateQuotaPortsCm
public import MaterializedColumnRateCm

@[expose] public section

/-! A strict exponent gap pays the exact 32-fold row surplus required
by the marked sparse bound. -/
noncomputable section
namespace PrivateSurplusRateCm

open BitYBackend Filter Real IntegerInputScales
open scoped Topology

theorem columns {X : ℕ → Type} {count : Cost X} {a : ℝ} {B : ℚ}
    (bounded : Rate a count) (gap : a < (B : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N, count N x ≤ LatePrivateCutoffs.units B N := by
  let midpoint : ℝ := (a + B) / 2
  have first : a < midpoint := by unfold midpoint; linarith only [gap]
  have second : midpoint < (B : ℝ) := by unfold midpoint; linarith only [gap]
  have nonzero : (0 : ℝ) < B := bounded.sign.trans_lt gap
  have rate := (LatePrivateCutoffs.units_limit nonzero).eventually (lt_mem_nhds second)
  filter_upwards [bounded.bound (midpoint-a) (sub_pos.mpr first), rate,
    FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N price below scale
  intro x
  have left := price x
  rw [show a + (midpoint-a) = midpoint by ring] at left
  have right := exp_le_exp.mpr ((lt_div_iff₀ scale).mp below).le
  have positive : 0 < LatePrivateCutoffs.units B N := by unfold LatePrivateCutoffs.units; positivity
  rw [exp_log (Nat.cast_pos.mpr positive)] at right
  exact_mod_cast left.trans right

theorem retained {X : ℕ → Type} {count rows : Cost X} {a : ℝ} {B : ℚ}
    (bounded : Rate a count) (gap : a < (B : ℝ))
    (profitable : ∀ᶠ N : ℕ in atTop, ∀ x : X N, Wave3GPrivateTenRows32.target N B ≤ rows N x) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N, 32 * count N x ≤ rows N x := by
  filter_upwards [columns bounded gap, profitable] with N limits supply
  intro x
  exact (Nat.mul_le_mul_left 32 (limits x)).trans (supply x)

end PrivateSurplusRateCm

#print axioms PrivateSurplusRateCm.retained
