/-
Copyright (c) 2026 Diana Sulmone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diana Sulmone, Jarvis

Part of the F1 program (Child Branch B). This file depends on `lsernau/grh-lean` (Apache-2.0),
commit `72fead1`, modules `New.OneLift.LiftVolumeHeight`, `New.Reduction.PrimeSums` and
`New.Reduction.ShortAndEnough`.
-/
import New.OneLift.LiftVolumeHeight
import New.Reduction.PrimeSums
import New.Reduction.ShortAndEnough

/-!
# The family of trivial twists is not regular

The lower bound for the covolume in `grh-lean` (`New.Data.integral_forms_long`) uses a regular
family of twists (`New.Data.IsRegularFamily`): one twist for each prime `l` and each isomorphism
`ι : ℂ ≃ ℚ̄_l`, with small ratios of L-values and with denominators of the projections to the lifts
within the budget `D.denominatorBudget`.

This file proves that the family that takes the trivial twist at every `ι` is **not** regular.
So the theorems of `grh-lean` that take a regular family do not apply to the family of trivial
twists.

The proof has no new idea. For a regular family `θ`, the theorem
`New.Data.heightLe_liftDeterminant_ratio` bounds the height of the family
`Z_j(1) / Z_j(θ ι)` by `d k (log b · denominatorBudget - directionAmount)`. For the trivial family
this family is the constant `1`, and the height of the constant `1` is at least `0` by the
product formula (`New.HeightLe.neg_le_of_norm_map_le`). (This holds for the constant `1`, not
for every nonzero constant: the constant `2` has height at most `-log 2`.) So the direction
amount is at most `log b · denominatorBudget`, and the main amount is at most `f a (log b)⁴`.
But the main amount is at least `x⁴ f a` (`New.Data.le_mainAmount`), and `log b < x`.

Main statements.

* `F1.directionAmount_le_of_isRegularFamily_one`: if the trivial family is regular, then
  `directionAmount ≤ log b · denominatorBudget`.
* `F1.mainAmount_le_of_isRegularFamily_one`: if the trivial family is regular, then
  `mainAmount ≤ f a (log b)⁴`.
* `F1.not_isRegularFamily_one`: the trivial family is not regular.
* `F1.hasSmallRatios_one`: the trivial family has small ratios. So the property that fails is the
  bound for the denominators.
* `F1.exists_forall_not_isDenominatorBound_one`: for some lift index `j`, no numbers `γ l` within
  the budget satisfy `New.Data.IsDenominatorBound` for the family of trivial twists.

What this does not say. It does not say at which lift or at which prime the bound fails, or which
of the two parts of `New.Data.HasDenominatorsLe` fails. It does not give the size of the
denominators. It does not exclude a lower bound for untwisted lifts by another method.
-/

namespace F1

open New New.Data

variable {P : Parameters} (D : Data P)

open scoped ComplexOrder in
/-- If the family of trivial twists is regular, then the direction amount is at most `log b` times
the budget for denominators. (The order on `ℂ` is used in the proof only: the determinant
`Z_j(1)` is positive, so it is not zero.) -/
theorem directionAmount_le_of_isRegularFamily_one
    (h : D.IsRegularFamily fun _ : PrimePadicIso ↦ (1 : D.MFoldTwist)) :
    D.directionAmount ≤ D.logB * D.denominatorBudget := by
  have hm : (0 : ℝ) < D.m := HasLogBound.pos D
  have hk : (0 : ℝ) < D.k := Nat.cast_pos.2 D.k_pos
  have hd : (0 : ℝ) < D.targetDim := Nat.cast_pos.2 D.targetDim_pos
  -- The first lift.
  let j : D.LiftIndex := ⟨1, Set.mem_Icc.2 ⟨le_rfl, Nat.cast_pos.1 hm⟩⟩
  have h_height := D.heightLe_liftDeterminant_ratio h j
  have h_ne : D.liftDeterminant 1 j ≠ 0 := (D.liftDeterminant_pos 1 j).ne'
  -- For the trivial family the quotient `Z_j(1) / Z_j(1)` is the constant `1`.
  have h_const :
      HeightLe (D.targetDim * (D.k * (D.logB * D.denominatorBudget - D.directionAmount)))
        fun _ : PrimePadicIso ↦ (1 : ℂ) := by
    simpa only [div_self h_ne] using h_height
  -- The product formula: the height of the constant `1` is at least `0`.
  have h_le : -(D.targetDim * (D.k * (D.logB * D.denominatorBudget - D.directionAmount))) ≤
      (0 : ℝ) :=
    h_const.neg_le_of_norm_map_le one_ne_zero fun σ ↦ by simp
  by_contra h_lt
  have h_neg : D.logB * D.denominatorBudget - D.directionAmount < 0 := by
    linarith [not_le.1 h_lt]
  have h_prod := mul_neg_of_pos_of_neg hd (mul_neg_of_pos_of_neg hk h_neg)
  linarith

/-- If the family of trivial twists is regular, then the main amount `m k · directionAmount` is at
most `f a (log b)⁴`. -/
theorem mainAmount_le_of_isRegularFamily_one
    (h : D.IsRegularFamily fun _ : PrimePadicIso ↦ (1 : D.MFoldTwist)) :
    D.mainAmount ≤ D.f * D.a * D.logB ^ 4 := by
  have hm : (0 : ℝ) < D.m := HasLogBound.pos D
  have hk : (0 : ℝ) < D.k := Nat.cast_pos.2 D.k_pos
  have hmk : (D.m : ℝ) * D.k ≠ 0 := (mul_pos hm hk).ne'
  have h_dir := directionAmount_le_of_isRegularFamily_one D h
  have h_budget : D.denominatorBudget * (D.m * D.k) = D.f * D.a * D.logB ^ 3 :=
    div_mul_cancel₀ _ hmk
  have h_mul : (D.m : ℝ) * D.k * D.directionAmount ≤
      D.m * D.k * (D.logB * D.denominatorBudget) :=
    mul_le_mul_of_nonneg_left h_dir (mul_pos hm hk).le
  have h_eq : (D.m : ℝ) * D.k * (D.logB * D.denominatorBudget) = D.f * D.a * D.logB ^ 4 := by
    linear_combination D.logB * h_budget
  rw [mainAmount]
  exact h_mul.trans_eq h_eq

/-- **The family of trivial twists is not regular.** -/
theorem not_isRegularFamily_one :
    ¬ D.IsRegularFamily fun _ : PrimePadicIso ↦ (1 : D.MFoldTwist) := by
  intro h
  have h_main := mainAmount_le_of_isRegularFamily_one D h
  have h_pow : D.logB ^ 4 < D.x ^ 4 := D.lt_of_hasLogBound
  have h_fa : (0 : ℝ) < D.f * D.a := HasLogBound.pos D
  have h_lt := mul_lt_mul_of_pos_left h_pow h_fa
  linarith [D.le_mainAmount]

/-- The ratio of L-values of a pair at a power of the trivial twist is a quotient `c / c`: the
numerator and the denominator are the same number. -/
lemma exists_ratio_one_eq_div_self (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ) :
    ∃ c : ℂ, p.ratio ((1 : D.MFoldTwist).powTwist j) s = c / c := by
  refine ⟨(‖p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} p.z‖ : ℂ), ?_⟩
  show (‖(p.character * ((1 : AutChar D.E) ^ (j : ℕ)) ^ (s : ℤ))⁻¹.L
      ({w : FinPlace D.E | D.IsChosen w} ∪ ((∅ : Finset (FinPlace D.E)) : Set (FinPlace D.E)))
        p.z‖ / ‖p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} p.z‖ : ℂ) = _
  simp

/-- The family of trivial twists has small ratios (`New.Data.HasSmallRatios`): its modulus is
empty, and every ratio of L-values is a quotient of a number by itself. -/
theorem hasSmallRatios_one : D.HasSmallRatios fun _ : PrimePadicIso ↦ (1 : D.MFoldTwist) where
  coprime ι := by
    show Nat.Coprime _ (∏ w ∈ (∅ : Finset (FinPlace D.E)), w.q)
    simp
  height_le j p s _ := by
    have hx₁ : 0 ≤ D.x₁ := (Real.exp_pos _).le
    obtain ⟨c, hc⟩ := exists_ratio_one_eq_div_self D j p s
    simp only [hc]
    by_cases h0 : c = 0
    · have h_zero : HeightLe 0 fun _ : PrimePadicIso ↦ (c / c)⁻¹ :=
        HeightLe.of_le (e := 0) (by simp) (by simp [h0])
      exact h_zero.mono hx₁ fun _ ↦ le_rfl
    · have h_one : HeightLe 0 fun _ : PrimePadicIso ↦ (c / c)⁻¹ :=
        HeightLe.of_le (e := 0) (by simp) (by simp [div_self h0])
      exact h_one.mono hx₁ fun _ ↦ le_rfl

/-- **For the family of trivial twists, the bound for the denominators fails at some lift.** There
is an index `1 ≤ j ≤ m` such that no numbers `γ l` with sums at most `D.denominatorBudget` satisfy
`New.Data.IsDenominatorBound` for the family of trivial twists. That structure asks for both parts
of `New.Data.HasDenominatorsLe` at every `ι`: the bound `ClearsProjection` for the lifts from
`W_j`, and the bound for the main pairs. This theorem does not say which part fails. The theorem
`F1.not_isDenominatorBound_one` of the next file shows that the bound for the main pairs fails,
at every `j`. -/
theorem exists_forall_not_isDenominatorBound_one :
    ∃ j : D.LiftIndex, ∀ γ : ℕ → ℝ,
      ¬ D.IsDenominatorBound (fun _ : PrimePadicIso ↦ (1 : D.MFoldTwist)) j γ := by
  by_contra h
  push Not at h
  exact not_isRegularFamily_one D ⟨hasSmallRatios_one D, h⟩

end F1
