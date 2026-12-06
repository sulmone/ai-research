/-
Copyright (c) 2026 Diana Sulmone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diana Sulmone, Jarvis

Part of the F1 program (Child Branch B). This file depends on `lsernau/grh-lean` (Apache-2.0),
commit `72fead1`, module `New.OneLift.HeckeValues.TwistedValueHeights`.

The proof of `F1.heightLe_inv_ratio_of_mainPairLe` is the proof of `New.Data.heightLe_inv_ratio` in
`grh/src/New/OneLift/HeckeValues/TwistedValueHeights.lean` of that repository (Copyright 2026
Anthropic, PBC; Apache License, Version 2.0). Three lines are changed: the hypothesis
`IsRegularFamily` is replaced by the two parts of it that the proof uses.
-/
import F1.UntwistedFamily
import New.OneLift.HeckeValues.TwistedValueHeights

/-!
# The line of an untwisted lift: the bound for congruences fails at every step

The structure `New.Data.HasDenominatorsLe` of `grh-lean` has two fields. The field `mainPair` is
about rank one. Let `p = (ν, z)` be a main pair for the step `j`, and let `φ` be the lift of `ν ϑ`
from `U(1)` to the definite space of rank `2 z`. The field says: for two test forms `Ξ`, `Ξ'`, the
pairing of their projections to the line of `φ` has norm at most `exp β` at `ι`. The proof of
`New.Data.heightLe_inv_ratio` in `grh-lean` names this bound "few congruences".

This file proves that this bound fails for the trivial twist: at every step `j`, and for every
choice of numbers `γ l` whose sums are within the budget `D.denominatorBudget`.

* `F1.MainPairLe`: the field `mainPair` as a predicate, and `F1.hasDenominatorsLe_iff`.
* `F1.heightLe_inv_ratio_of_mainPairLe`: the theorem `New.Data.heightLe_inv_ratio` of `grh-lean`,
  with the hypotheses that its proof uses: small ratios, and the bound for the main pairs at the
  step `j`. The bound `ClearsProjection` for the spaces of higher rank is not used.
* `F1.exists_isMainPair`: every step has a main pair.
* `F1.exists_not_mainPairLe_one`: for the trivial twist, a step `j` and numbers `γ l` within the
  budget, the bound for the main pairs fails at some `ι`.
* `F1.not_isDenominatorBound_one`: for the family of trivial twists, at **every** step `j`, no
  numbers `γ l` within the budget bound the denominators (`New.Data.IsDenominatorBound`; the
  budget is a part of that structure). The part that fails is the bound for the main pairs.

The reason is the identity in the proof of `New.Data.heightLe_inv_ratio`. The inverse ratio of the
twisted and the untwisted L-value is, up to an integer, the product of four factors:
`‖φ₁‖²` for the untwisted lift `φ₁`, the pairing of the projections of `Ξ` and `Ξ'`, `1 / ρ²`, and
`ρ² / (⟪Ξ, φ⟫ ⟪φ, Ξ'⟫)`. The first factor has height at most `budget - ∑ jetSize`. The last factor
has height at most `2 budget + ∑ primeSum`. For the trivial twist the product is `1`, of height
`0`. So the pairing of the projections carries the whole direction amount
`∑ (jetSize - primeSum)`, up to `6 budget`.

What this does not say. It does not say at which place `ι` the bound fails, and it does not give
the size of the pairing at one place. It does not exclude a lower bound for untwisted lifts by
another method.
-/

namespace F1

open New New.Data
open Matrix Fintype Real Finset IsUltrametricDist Rows LValueData Submodule CriticalPair Exchange
  AutChar

variable {P : Parameters} (D : Data P)

/-- The field `mainPair` of `New.Data.HasDenominatorsLe`, as a predicate. For each main pair
`p = (ν, z)` for `j` and two test forms on the definite space of rank `2 z`, the inner product of
the projections to the line of the lift of `ν ϑ` has norm at most `exp β` at `ι`. -/
def MainPairLe {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (ϑ : D.Twist) (j : ℕ) (β : ℝ) :
    Prop :=
  ∀ (p : D.CriticalPair) (hp : p.IsMainPair j)
    {Ξ Ξ' : (p.lValueData hp.hasLiftRank ϑ).descentPair.FormV},
    (p.lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm ℓ Ξ →
    (p.lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm ℓ Ξ' →
      ‖ι (inner ℂ ((ℂ ∙ (p.lValueData hp.hasLiftRank ϑ).trivialLift).starProjection Ξ)
        ((ℂ ∙ (p.lValueData hp.hasLiftRank ϑ).trivialLift).starProjection Ξ'))‖ ≤ Real.exp β

/-- The structure `New.Data.HasDenominatorsLe` is the conjunction of `New.Data.ClearsProjection`
and `F1.MainPairLe`. -/
lemma hasDenominatorsLe_iff {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (ϑ : D.Twist) (j : ℕ)
    (β : ℝ) :
    D.HasDenominatorsLe ι ϑ j β ↔ D.ClearsProjection ι ϑ j β ∧ MainPairLe D ι ϑ j β := by
  constructor
  · intro h
    refine ⟨h.clearsProjection, ?_⟩
    intro p hp Ξ Ξ' hΞ hΞ'
    exact h.mainPair p hp hΞ hΞ'
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, ?_⟩
    intro p hp Ξ Ξ' hΞ hΞ'
    exact h₂ p hp hΞ hΞ'

/-- The theorem `New.Data.heightLe_inv_ratio` of `grh-lean`, with the hypotheses that its proof
uses. Let the family `θ` have small ratios (`New.Data.HasSmallRatios`). Let `1 ≤ j ≤ m`, and let
numbers `γ l` have sums at most `denominatorBudget`. Let the bound for the main pairs
(`F1.MainPairLe`) hold at every `ι` for the `j`-th power of `θ ι`, with `β = γ l`. Then, for a main
pair `p` for `j`, the family of the inverse ratios `(p.ratio ((θ ι) ^ j))⁻¹` has height at most
`6 denominatorBudget - directionAmount`. -/
theorem heightLe_inv_ratio_of_mainPairLe {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.HasSmallRatios θ) (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j)
    {γ : ℕ → ℝ}
    (h_sum : ∀ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) → ∑ ℓ ∈ T, γ ℓ ≤ D.denominatorBudget)
    (h_main : ∀ ι : PrimePadicIso, MainPairLe D ι.2 ((θ ι).powTwist j) j (γ ι.1)) :
    HeightLe (6 * D.denominatorBudget - D.directionAmount) fun ι : PrimePadicIso ↦
      (p.ratio ((θ ι).powTwist j))⁻¹ := by
  -- Up to a power of `N(Q)`, the inverse ratio is `‖φ₁‖² / ‖φ‖²` for the untwisted lift `φ₁` and
  -- the twisted lift `φ`. With test forms `Ξ`, `Ξ'` at `ι` and at its conjugate it is the product
  -- of four factors: `‖φ₁‖²`, `⟪pr Ξ, pr Ξ'⟫`, `1 / ρ²` and `ρ² / (⟪Ξ, φ⟫ ⟪φ, Ξ'⟫)`, where `pr`
  -- projects to the line of `φ` and `ρ = q₂.ratio`. Their heights add.
  have h_large : 10000 ≤ D.m := D.ten_thousand_le_m
  have h_rank : p.HasLiftRank (RankOneIndex p.z) := hp.hasLiftRank
  -- The pair `q₂` with empty row over `D.chiM` is ramified and gives the ratio `ρ`.
  have h_tame (w : FinPlace D.E) (hw : w ∉ D.finite_isChosen.toFinset) : D.chiMLocal w = 1 :=
    D.chiMLocal_eq_one_of_not_isChosen (by simpa using hw)
  have h_four_le : card (Fin 4) ≤ D.t := (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound
  obtain ⟨q₂, hχ₂, hq₂⟩ := D.exists_hasEmptyRow (Fin 4) (by simp) h_four_le (by simp)
    ⟨(D.chiM, D.chiMLocal), D.chiM_hasWeight, h_tame⟩
  have h_ram : q₂.IsRamified := by
    simpa [CriticalPair.IsRamified, hχ₂] using
      D.chiMLocal_zpow_ne_one_iff_isChosen 1 one_ne_zero (by omega)
  obtain ⟨c₀, hc₀_ne, hc₀_small, h_test⟩ := exists_isTestForm_le_norm_inner_trivialLift hp hq₂
  have h_budget : D.f * D.m / D.k * D.b + 3 * D.x ^ 34 ≤ D.denominatorBudget := D.le_of_hasLogBound
  have hc₀_le (σ : ℂ ≃+* ℂ) : ‖σ c₀‖ ≤ exp D.denominatorBudget :=
    (hc₀_small σ).trans (exp_le_exp.2 h_budget)
  let φ (ι : PrimePadicIso) := CriticalPair.trivialLift h_rank ((θ ι).powTwist j)
  let ρ (ι : PrimePadicIso) : ℂ := q₂.ratio ((θ ι).powTwist j)
  -- Multiply the bounds at `ι` and at its conjugate; `ρ` is real.
  have exists_tests (ι : PrimePadicIso) :
      ∃ Ξ Ξ', (lValueData h_rank ((θ ι).powTwist j)).descentPair.IsTestForm ι.1 Ξ ∧
        (lValueData h_rank ((θ ι).powTwist j)).descentPair.IsTestForm ι.1 Ξ' ∧
        ‖ι.2 (c₀ * star c₀ * ρ ι ^ 2)‖ * ((ι.1 : ℝ) ^ (-D.localPrimeSumTotal ι.1)) ^ 2 ≤
          ‖ι.2 (inner ℂ Ξ (φ ι) * inner ℂ (φ ι) Ξ')‖ := by
    obtain ⟨Ξ, hΞ, h_le⟩ := @h_test ι.1 _ ⟨complexToCp ι.2⟩ ((θ ι).powTwist j) (hθ.coprime ι)
    obtain ⟨Ξ', hΞ', h_le'⟩ := @h_test ι.1 _ ⟨(complexToCp ι.2).comp starRingAut.toRingHom⟩
      ((θ ι).powTwist j) (hθ.coprime ι)
    refine ⟨Ξ, Ξ', hΞ, hΞ', ?_⟩
    have h_mul : ‖ι.2 (c₀ * ρ ι)‖ * ι.1 ^ (-D.localPrimeSumTotal ι.1) *
        (‖ι.2 (star c₀ * ρ ι)‖ * ι.1 ^ (-D.localPrimeSumTotal ι.1)) ≤
        ‖ι.2 (inner ℂ Ξ (φ ι))‖ * ‖ι.2 (inner ℂ (φ ι) Ξ')‖ := by
      simpa [φ, ρ, star_ratio] using
        mul_le_mul h_le h_le' (by positivity) (norm_nonneg _)
    simp only [map_mul, map_pow, norm_mul, norm_pow] at h_mul ⊢
    linarith
  choose Ξ Ξ' hΞ hΞ' h_both using exists_tests
  have hρ (ι : PrimePadicIso) : ρ ι ≠ 0 := q₂.ratio_ne_zero ((θ ι).powTwist j) 1
  have h_pos (ι : PrimePadicIso) : 0 < ‖ι.2 (inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι))‖ := by
    have h_ne : ι.2 (c₀ * star c₀ * ρ ι ^ 2) ≠ 0 := by simp [hc₀_ne, hρ]
    exact lt_of_lt_of_le (by have := ι.1.2.pos; positivity) (h_both ι)
  -- The second factor: few congruences.
  have h_proj : HeightLe D.denominatorBudget fun ι ↦
      inner ℂ ((ℂ ∙ φ ι).starProjection (Ξ ι)) ((ℂ ∙ φ ι).starProjection (Ξ' ι)) := by
    refine .of_le h_sum fun ι ↦ ?_
    have h_line : (ℂ ∙ (lValueData h_rank ((θ ι).powTwist j)).trivialLift) = ℂ ∙ φ ι :=
      (span_singleton_smul_eq
        (left_ne_zero_of_smul (trivialLift_ne_zero h_rank .one)).isUnit _).symm
    simpa only [h_line] using h_main ι p hp (hΞ ι) (hΞ' ι)
  -- The fourth factor: small pairings, with the multiplier `c₀ * star c₀`.
  have h_pair : HeightLe (2 * D.denominatorBudget + ∑ τ, D.primeSum (D.weight τ) τ) fun ι ↦
      ρ ι ^ 2 / (inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι)) := by
    refine .of_mul_le (H := c₀ * star c₀) (α := D.denominatorBudget + D.denominatorBudget)
      (e := fun l ↦ 2 • (D.localPrimeSumTotal l * log l))
        (mul_ne_zero hc₀_ne (star_ne_zero.2 hc₀_ne))
      (fun σ ↦ ?_) (fun ι ↦ ?_) fun T hT ↦ ?_
    · rw [exp_add, map_mul]
      exact norm_mul_le_of_le (hc₀_le σ) (hc₀_le (.trans starRingAut σ))
    · have h_exp : ((ι.1 : ℝ) ^ (-D.localPrimeSumTotal ι.1)) ^ 2 =
          (exp (2 • (D.localPrimeSumTotal ι.1 * log ι.1)))⁻¹ := by
        rw [rpow_def_of_pos (mod_cast ι.1.2.pos), Real.exp_nsmul, ← inv_pow, ← Real.exp_neg,
          mul_neg, mul_comm]
      rw [← mul_div_assoc, map_div₀, norm_div, div_le_iff₀' (h_pos ι), ← div_le_iff₀ (exp_pos _),
        div_eq_mul_inv, ← h_exp]
      exact h_both ι
    · linarith [D.sum_localPrimeSumTotal_mul_log_le T hT]
  refine ((((heightLe_norm_trivialLift_sq hp).mul h_proj).mul
    ((hθ.height_le j q₂ 1 h_ram).pow 2)).mul h_pair).mono ?_ fun ι ↦ ?_
  · rw [directionAmount, sum_sub_distrib, Nat.cast_ofNat]
    linarith [(D.le_of_hasLogBound : D.x₁ ≤ D.denominatorBudget)]
  -- `‖φ‖²` is the product of the two pairings over the pairing of the projections.
  have h_ne : inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι) ≠ 0 := fun h ↦ by simpa [h] using h_pos ι
  have h_norm : inner ℂ ((ℂ ∙ φ ι).starProjection (Ξ ι)) ((ℂ ∙ φ ι).starProjection (Ξ' ι)) =
      inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι) / (‖φ ι‖ : ℂ) ^ 2 := by
    rw [inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.2 (starProjection_apply_mem ..), starProjection_singleton,
      inner_smul_right]
    simp [field]
  have h_four : (p.ratio ((θ ι).powTwist j))⁻¹ =
      (((θ ι).powTwist j).normQ ^ (card (RankOneIndex p.z) - 1) : ℕ) *
        ((‖CriticalPair.trivialLift h_rank .one‖ : ℂ) ^ 2 *
          inner ℂ ((ℂ ∙ φ ι).starProjection (Ξ ι)) ((ℂ ∙ φ ι).starProjection (Ξ' ι)) *
          (ρ ι)⁻¹ ^ 2 * (ρ ι ^ 2 / (inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι)))) := by
    have h_value : (p.ratio ((θ ι).powTwist j))⁻¹ =
        (((θ ι).powTwist j).normQ ^ (card (RankOneIndex p.z) - 1) : ℕ) *
          ((‖CriticalPair.trivialLift h_rank .one‖ : ℂ) ^ 2 / (‖φ ι‖ : ℂ) ^ 2) := by
      have h_one : (TameChar.one : D.TameChar).normQ = 1 := by
        simp [TameChar.normQ, toAutChar_one_and_toTwist_one_and_Q_one]
      rw [ratio_eq_algPart_div h_rank, inv_div, algPart, algPart, h_one, Nat.cast_one, one_pow,
        div_one, div_div_eq_mul_div, Nat.cast_pow, mul_comm, mul_div_assoc]
    have hρι : ρ ι ≠ 0 := hρ ι
    rw [h_value, h_norm]
    generalize inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι) = pairings at h_ne
    field_simp
  -- The power of `N(Q)` is an integer, so it has norm at most one.
  refine (congrArg (‖ι.2 ·‖) h_four).trans_le ?_
  rw [map_mul, norm_mul, map_natCast]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one ..)

/-- Every step `1 ≤ j ≤ m` has a main pair: the pair of the third exchange, at the point
`z_* = D.mainPairPoint`. -/
lemma exists_isMainPair (j : D.LiftIndex) : ∃ p : D.CriticalPair, p.IsMainPair j := by
  have h_lt : 7 * (D.m / 2) < D.mainPairPoint := by
    have h₁ : 10000 ≤ D.m := D.ten_thousand_le_m
    have h₂ : 100 * D.m ≤ D.k := D.hundred_mul_m_le_k
    rw [mainPairPoint]
    omega
  exact ⟨_, isMainPair_lowerPoint_exchangePair_none j (z := D.mainPairPoint)
    (Finset.mem_Ioc.2 ⟨h_lt, le_rfl⟩)⟩

/-- **For the trivial twist, the bound for the main pairs fails at every step.** Let `1 ≤ j ≤ m`
and let numbers `γ l` have sums at most `denominatorBudget`. Then at some `ι`, with prime `l`, the
bound `F1.MainPairLe` with `β = γ l` fails for the trivial twist: for some main pair `p` for `j`
and two test forms, the inner product of the projections to the line of the untwisted lift has
norm above `exp (γ l)` at `ι`. -/
theorem exists_not_mainPairLe_one (j : D.LiftIndex) {γ : ℕ → ℝ}
    (h_sum : ∀ T : Finset ℕ, (∀ ℓ ∈ T, ℓ.Prime) → ∑ ℓ ∈ T, γ ℓ ≤ D.denominatorBudget) :
    ∃ ι : PrimePadicIso, ¬ MainPairLe D ι.2 ((1 : D.MFoldTwist).powTwist j) j (γ ι.1) := by
  by_contra h
  push Not at h
  have hm : (0 : ℝ) < D.m := HasLogBound.pos D
  have hk : (0 : ℝ) < D.k := Nat.cast_pos.2 D.k_pos
  obtain ⟨p, hp⟩ := exists_isMainPair D j
  have h_height := heightLe_inv_ratio_of_mainPairLe D (hasSmallRatios_one D) j p hp h_sum h
  -- The ratio at the trivial twist is `c / c` and is not zero. So it is `1`.
  obtain ⟨c, hc⟩ := exists_ratio_one_eq_div_self D j p 1
  have h_ratio_ne : p.ratio ((1 : D.MFoldTwist).powTwist j) 1 ≠ 0 := p.ratio_ne_zero _ 1
  have hc_ne : c ≠ 0 := by
    rintro rfl
    exact h_ratio_ne (by rw [hc, div_zero])
  have h_one : (p.ratio ((1 : D.MFoldTwist).powTwist j) 1)⁻¹ = 1 := by
    rw [hc, div_self hc_ne, inv_one]
  have h_const : HeightLe (6 * D.denominatorBudget - D.directionAmount)
      fun _ : PrimePadicIso ↦ (1 : ℂ) := by
    simpa only [h_one] using h_height
  -- The product formula: the height of the constant `1` is at least `0`.
  have h_le : -(6 * D.denominatorBudget - D.directionAmount) ≤ (0 : ℝ) :=
    h_const.neg_le_of_norm_map_le one_ne_zero fun σ ↦ by simp
  -- So `m k · directionAmount ≤ 6 f a log³ b`. But `x⁴ f a ≤ mainAmount = m k · directionAmount`.
  have hmk : (D.m : ℝ) * D.k ≠ 0 := (mul_pos hm hk).ne'
  have h_budget : D.denominatorBudget * (D.m * D.k) = D.f * D.a * D.logB ^ 3 :=
    div_mul_cancel₀ _ hmk
  have h_dir : D.directionAmount ≤ 6 * D.denominatorBudget := by linarith
  have h_mul : (D.m : ℝ) * D.k * D.directionAmount ≤ D.m * D.k * (6 * D.denominatorBudget) :=
    mul_le_mul_of_nonneg_left h_dir (mul_pos hm hk).le
  have h_eq : (D.m : ℝ) * D.k * (6 * D.denominatorBudget) = D.f * D.a * (6 * D.logB ^ 3) := by
    linear_combination 6 * h_budget
  have h_pow : 6 * D.logB ^ 3 < D.x ^ 4 := D.lt_of_hasLogBound
  have h_fa : (0 : ℝ) < D.f * D.a := HasLogBound.pos D
  have h_lt := mul_lt_mul_of_pos_left h_pow h_fa
  have h_main := D.le_mainAmount
  rw [mainAmount] at h_main
  linarith

/-- **For the family of trivial twists, the bound for the denominators fails at every step.** For
every `1 ≤ j ≤ m`, no numbers `γ l` satisfy `New.Data.IsDenominatorBound` for the family of
trivial twists. That structure asks that the sums of the `γ l` are within the budget
`D.denominatorBudget`. So for numbers outside the budget the statement holds by definition. For
numbers within the budget, the part that fails is the bound for the main pairs
(`F1.exists_not_mainPairLe_one`). This theorem does not decide the bound `ClearsProjection`. -/
theorem not_isDenominatorBound_one (j : D.LiftIndex) (γ : ℕ → ℝ) :
    ¬ D.IsDenominatorBound (fun _ : PrimePadicIso ↦ (1 : D.MFoldTwist)) j γ := by
  intro h
  obtain ⟨ι, hι⟩ := exists_not_mainPairLe_one D j h.sum_le
  exact hι ((hasDenominatorsLe_iff D _ _ _ _).1 (h.hasDenominatorsLe ι)).2

end F1
