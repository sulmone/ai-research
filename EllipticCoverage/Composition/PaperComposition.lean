-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 Diana Sulmone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Finite-form composition and density-one assembly wired to
`EllipticCoverage.FinalTheorems`:

* exponent-transfer lemmas `sixteen_pow_le_log_pow` and `m_log_m_le` (the
  `o(1)` algebra of §5-6 of `elliptic_interval_sums.tex`, in explicit finite
  form: for `2 ≤ m ≤ ⌊c·loglog p/logloglog p⌋` and `p` large,
  `16^m ≤ (log p)^(max 1 c + ε)` and `m log m ≤ (c+ε)·loglog p`);
* `coverage_lower_main_finite` : the finite-form composition of `thm:main`'s
  coverage step on a density-one set of primes, with explicit constants;
* `coverage_upper_obstruction` : the sharp upper bound
  `|mF|/Gcard ≤ 2·(3e/m)^m` from the multiset bound + `prop_obstruction`;
* `factorial_two_sided_finite` : the finite-form factorial statement: given a
  collision-pair bound at level `δ`, `|mF| ≥ (1-δ)·choose(|F|+m-1, m)` together
  with the obstruction upper bound (finite form of `t:factorial`);
* the density layer: `union_bad_fraction_le`, `good_fraction_of_union`,
  `block_fractions_to_density_one` (wired to `theorem_1_9_prime_density_one`),
  and `diagonalized_finite_intersections` (the countable diagonalization over
  the paper's parameter family, wired to `density_one_diagonalize`).

Honesty note: the upstream capstone blocks supply the size/energy/collision
estimates only as *conditional averaging statements* (per-prime bounds given as
hypotheses, e.g. `theorem_1_7_dyadic_energy`), so the per-prime discharging of
those hypotheses from the bucket characteristic sums on the fixed model is NOT
assembled here; every theorem below is unconditional and axiom-clean, and the
remaining composition steps are documented in README.md.
-/
module

public import Mathlib.Tactic
public import EllipticCoverage.Composition.Coverage
public import EllipticCoverage.FinalTheorems

@[expose] public section

set_option linter.unusedSectionVars false

namespace EllipticCoverage.Composition

open Filter

/-! ### Exponent transfer (the `o(1)` algebra of §5-6, in finite form) -/

private lemma logloglog_tendsto :
    Tendsto (fun p : ℕ => Real.log (Real.log (Real.log (p : ℝ)))) atTop atTop := by
  have h1 : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp h1
  have h3 : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp h2
  exact Real.tendsto_log_atTop.comp h3

/-- **Exponent transfer 1.** For every fixed `c > 0`, `ε > 0` there is `N` such
that for all primes `p > 2` beyond `N` and all `m ≤ ⌊c·loglog p/logloglog p⌋`,
`16^m ≤ (log p)^(max 1 c + ε)`. This is the explicit finite form of the
`(2m)^{2m} X^{-1/48} = o(1)` and `16^m ≤ (log p)^{max(1,c)+ε}` steps in the
proof of `thm:main`. -/
theorem sixteen_pow_le_log_pow (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → 2 < p → ∀ m : ℕ,
      (m : ℕ) ≤ ⌊c * Real.log (Real.log (p:ℝ)) / Real.log (Real.log (Real.log (p:ℝ)))⌋ →
        (16 : ℝ) ^ m ≤ (Real.log (p:ℝ)) ^ (max 1 c + ε) := by
  have hL3t : Tendsto (fun p : ℕ => Real.log (Real.log (Real.log (p : ℝ)))) atTop atTop :=
    logloglog_tendsto
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    have h := Real.exp_one_lt_three
    have h' := Real.log_lt_log (Real.exp_pos 1) h
    rwa [Real.log_exp] at h'
  set A : ℝ := c * Real.log 16 / (max 1 c + ε) with hA
  have hkpos : 0 < max 1 c + ε := by linarith [le_max_left 1 c]
  have hApos : 0 < A := div_pos (by positivity) hkpos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hL3t.eventually_ge_atTop A)
  refine ⟨max N 3, ?_⟩
  intro p hp hp2 m hfloor
  have hpN : N ≤ p := le_trans (le_max_left _ _) hp
  have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hp
  have h3c : ((3:ℕ) : ℝ) ≤ (p:ℝ) := by exact_mod_cast hp3
  have hlogp : (1 : ℝ) < Real.log (p:ℝ) := by
    have hlt : Real.exp 1 < (p:ℝ) := lt_of_lt_of_le Real.exp_one_lt_three h3c
    have h' := Real.log_lt_log (Real.exp_pos 1) hlt
    rwa [Real.log_exp] at h'
  have hL2pos : 0 < Real.log (Real.log (p:ℝ)) := Real.log_pos hlogp
  set L2 : ℝ := Real.log (Real.log (p:ℝ)) with hL2def
  set L3 : ℝ := Real.log (Real.log (Real.log (p:ℝ))) with hL3def
  have hL3A : A ≤ L3 := hN p hpN
  have hL3pos : 0 < L3 := lt_of_lt_of_le hApos hL3A
  have hx : 0 ≤ c * L2 / L3 := le_of_lt (div_pos (mul_pos hc hL2pos) hL3pos)
  have hmle : ((m : ℕ) : ℝ) ≤ c * L2 / L3 := by
    have h1 : ((m:ℤ):ℝ) ≤ ((⌊c * L2 / L3⌋:ℤ):ℝ) := by exact_mod_cast hfloor
    have h2 : ((⌊c * L2 / L3⌋:ℤ):ℝ) ≤ c * L2 / L3 := Int.floor_le _
    have h3 : ((m:ℤ):ℝ) = ((m:ℕ):ℝ) := by push_cast; ring
    rw [← h3]; exact h1.trans h2
  have h3 : c * Real.log 16 / L3 ≤ max 1 c + ε := by
    rw [div_le_iff₀ hL3pos]
    have hAeq : c * Real.log 16 = A * (max 1 c + ε) := by rw [hA]; field_simp
    calc c * Real.log 16 = A * (max 1 c + ε) := hAeq
      _ ≤ L3 * (max 1 c + ε) := mul_le_mul_of_nonneg_right hL3A hkpos.le
      _ = (max 1 c + ε) * L3 := mul_comm _ _
  have h16 : 0 < Real.log 16 := Real.log_pos (by norm_num : (1:ℝ) < 16)
  have hstep : ((m : ℕ) : ℝ) * Real.log 16 ≤ (max 1 c + ε) * L2 := by
    calc ((m : ℕ) : ℝ) * Real.log 16
        ≤ (c * L2 / L3) * Real.log 16 := mul_le_mul_of_nonneg_right hmle h16.le
      _ = L2 * (c * Real.log 16 / L3) := by ring
      _ ≤ L2 * (max 1 c + ε) := mul_le_mul_of_nonneg_left h3 hL2pos.le
      _ = (max 1 c + ε) * L2 := mul_comm _ _
  have hiff : (Real.log ((16:ℝ)^m) ≤ Real.log ((Real.log (p:ℝ)) ^ (max 1 c + ε))) ↔
      ((16:ℝ)^m ≤ (Real.log (p:ℝ)) ^ (max 1 c + ε)) :=
    Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos (lt_trans zero_lt_one hlogp) _)
  rw [← hiff, Real.log_pow, Real.log_rpow (lt_trans zero_lt_one hlogp)]
  exact hstep

/-- **Exponent transfer 2.** For every fixed `c > 0`, `ε > 0` there is `N` such
that for all primes `p > 2` beyond `N` and all `2 ≤ m ≤ ⌊c·loglog p/logloglog p⌋`,
`m·log m ≤ (c+ε)·loglog p`. This is the explicit finite form of the
`m log m + O_E(m) ≤ (c+o(1)) loglog p` step in the proof of `thm:main`. -/
theorem m_log_m_le (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → 2 < p → ∀ m : ℕ, 2 ≤ m →
      (m : ℕ) ≤ ⌊c * Real.log (Real.log (p:ℝ)) / Real.log (Real.log (Real.log (p:ℝ)))⌋ →
        ((m : ℕ) : ℝ) * Real.log m ≤ (c + ε) * Real.log (Real.log (p:ℝ)) := by
  set B : ℝ := max 1 (c * max 0 (Real.log c) / ε) with hB
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (logloglog_tendsto.eventually_ge_atTop B)
  refine ⟨max N 3, ?_⟩
  intro p hp hp2 m hm2 hfloor
  have hpN : N ≤ p := le_trans (le_max_left _ _) hp
  have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hp
  have h3c : ((3:ℕ) : ℝ) ≤ (p:ℝ) := by exact_mod_cast hp3
  have hlogp : (1 : ℝ) < Real.log (p:ℝ) := by
    have hlt : Real.exp 1 < (p:ℝ) := lt_of_lt_of_le Real.exp_one_lt_three h3c
    have h' := Real.log_lt_log (Real.exp_pos 1) hlt
    rwa [Real.log_exp] at h'
  have hL2pos : 0 < Real.log (Real.log (p:ℝ)) := Real.log_pos hlogp
  set L2 : ℝ := Real.log (Real.log (p:ℝ)) with hL2def
  set L3 : ℝ := Real.log (Real.log (Real.log (p:ℝ))) with hL3def
  have hL3B : B ≤ L3 := hN p hpN
  have hL3pos : 0 < L3 := lt_of_lt_of_le hBpos hL3B
  have hL3ge1 : (1:ℝ) ≤ L3 := le_trans (le_max_left _ _) hL3B
  have hxx : 0 < c * L2 / L3 := div_pos (mul_pos hc hL2pos) hL3pos
  have hmpos : 0 < ((m : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hmle : ((m : ℕ) : ℝ) ≤ c * L2 / L3 := by
    have h1 : ((m:ℤ):ℝ) ≤ ((⌊c * L2 / L3⌋:ℤ):ℝ) := by exact_mod_cast hfloor
    have h2 : ((⌊c * L2 / L3⌋:ℤ):ℝ) ≤ c * L2 / L3 := Int.floor_le _
    have h3 : ((m:ℤ):ℝ) = ((m:ℕ):ℝ) := by push_cast; ring
    rw [← h3]; exact h1.trans h2
  have hlogm : 0 < Real.log ((m:ℕ):ℝ) := Real.log_pos (by exact_mod_cast hm2)
  have hterm : c * L2 * Real.log c / L3 ≤ ε * L2 := by
    rcases le_total 0 (Real.log c) with hlogc | hlogc
    · rw [div_le_iff₀ hL3pos]
      have hcle : c * Real.log c ≤ ε * L3 := by
        have h1 : c * max 0 (Real.log c) ≤ L3 * ε :=
          (div_le_iff₀ hε).1 (le_trans (le_max_right _ _) hL3B)
        have h2 : c * Real.log c ≤ c * max 0 (Real.log c) :=
          mul_le_mul_of_nonneg_left (le_max_right 0 _) hc.le
        linarith
      calc c * L2 * Real.log c = L2 * (c * Real.log c) := by ring
        _ ≤ L2 * (ε * L3) := mul_le_mul_of_nonneg_left hcle hL2pos.le
        _ = ε * L2 * L3 := by ring
    · have h3 : c * L2 * Real.log c ≤ 0 := by
        calc c * L2 * Real.log c = Real.log c * (c * L2) := by ring
          _ ≤ (0:ℝ) * (c * L2) :=
            mul_le_mul_of_nonneg_right hlogc (mul_nonneg hc.le hL2pos.le)
          _ = 0 := by ring
      have hεL2 : 0 ≤ ε * L2 := mul_nonneg hε.le hL2pos.le
      rw [div_le_iff₀ hL3pos]
      have h1 : c * L2 * Real.log c ≤ 0 * L3 := by rw [zero_mul]; exact h3
      have h2 : 0 * L3 ≤ ε * L2 * L3 := by
        rw [zero_mul]
        exact mul_nonneg hεL2 hL3pos.le
      linarith [h1, h2]
  have hstep : ((m : ℕ) : ℝ) * Real.log ((m:ℕ):ℝ) ≤ (c + ε) * L2 := by
    have hlogx : Real.log ((m:ℕ):ℝ) ≤ Real.log (c * L2 / L3) :=
      Real.log_le_log hmpos hmle
    have hlogxpos : 0 < Real.log (c * L2 / L3) := lt_of_lt_of_le hlogm hlogx
    have h1 : ((m : ℕ) : ℝ) * Real.log ((m:ℕ):ℝ)
        ≤ ((m : ℕ) : ℝ) * Real.log (c * L2 / L3) :=
      mul_le_mul_of_nonneg_left hlogx hmpos.le
    have h2 : ((m : ℕ) : ℝ) * Real.log (c * L2 / L3)
        ≤ (c * L2 / L3) * Real.log (c * L2 / L3) :=
      mul_le_mul_of_nonneg_right hmle (le_of_lt hlogxpos)
    have hlogxexp : Real.log (c * L2 / L3) ≤ Real.log c + L3 := by
      have hdec : Real.log (c * L2 / L3) = Real.log c + Real.log L2 - Real.log L3 := by
        rw [Real.log_div (mul_pos hc hL2pos).ne' hL3pos.ne',
            Real.log_mul hc.ne' hL2pos.ne']
      rw [hdec]
      have hlogL3nonneg : 0 ≤ Real.log L3 := Real.log_nonneg hL3ge1
      linarith
    calc ((m : ℕ) : ℝ) * Real.log ((m:ℕ):ℝ)
        ≤ (c * L2 / L3) * Real.log (c * L2 / L3) := le_trans h1 h2
      _ ≤ (c * L2 / L3) * (Real.log c + L3) := mul_le_mul_of_nonneg_left hlogxexp hxx.le
      _ = c * L2 + c * L2 * Real.log c / L3 := by field_simp; ring
      _ ≤ c * L2 + ε * L2 := by linarith
      _ = (c + ε) * L2 := by ring
  exact hstep

/-! ### Finite-form composition of `thm:main`'s coverage step -/

/-- **Finite-form `thm:main` coverage composition on a density-one set of
primes.** For fixed `c, ε > 0` and fixed model data `X, η, κ, C₀, b` (the size
mesh bound, the size slack, the `X^m ≥ p(1-κ)` slack, the energy constant and
the energy exponent), there is `N` such that every prime `p > 2` beyond `N`
satisfying the per-prime inputs — the size estimate
`|F_{p,u}(X_p)| ≥ X(1-η)`, the second-moment energy estimate
`E_m(F) ≤ C₀·16^m·(log p)^b` (from the dyadic-energy block
`theorem_1_7_dyadic_energy`), `X^m ≥ p(1-κ)`, and the Hasse upper bound
`Gcard ≤ 2p` — obeys, simultaneously for all
`2 ≤ m ≤ ⌊c·loglog p/logloglog p⌋`,
`|mF|/|E(F_p)| ≥ p·(1-κ)^2·(1-η)^(2m) / (2·C₀·(log p)^(b + max 1 c + ε))`,
i.e. `≫ (log p)^{-b}` with `b = b + max(1,c) + ε` as in the paper. -/
theorem coverage_lower_main_finite (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε)
    {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (X η κ C₀ b : ℝ) (hX : 0 < X) (hη : η ≤ 1) (hκ : κ ≤ 1) (hC₀ : 0 < C₀) (hb : 0 ≤ b) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → 2 < p → ∀ (F : Finset G) (m : ℕ) (Gcard : ℝ),
      0 < F.card → 1 ≤ Real.log (p:ℝ) →
      X * (1 - η) ≤ (F.card : ℝ) →
      (∑ y ∈ mF F m, ((fiberCard F m y : ℝ) ^ 2))
        ≤ C₀ * (16:ℝ) ^ m * (Real.log (p:ℝ)) ^ b →
      (p:ℝ) * (1 - κ) ≤ X ^ m →
      Gcard ≤ 2 * (p:ℝ) → 0 < Gcard →
      (m:ℕ) ≤ ⌊c * Real.log (Real.log (p:ℝ)) /
        Real.log (Real.log (Real.log (p:ℝ)))⌋ →
      ((mF F m).card : ℝ) / Gcard ≥
        (p:ℝ) * (1 - κ) ^ 2 * (1 - η) ^ (2 * m) /
          (2 * C₀ * (Real.log (p:ℝ)) ^ (b + max 1 c + ε)) := by
  obtain ⟨N, hN⟩ := sixteen_pow_le_log_pow c ε hc hε
  refine ⟨N, ?_⟩
  intro p hp hp2 F m Gcard hF hlogp hsize henergy hpow hG hGpos hfloor
  have hres := coverage_lower_bound_finite F m X η κ C₀ p b (max 1 c + ε) Gcard hX hη hκ hC₀ hb
    (add_nonneg (by linarith [le_max_left 1 c]) hε.le) hF hlogp hsize henergy hpow hG hGpos
    (hN p hp hp2 m hfloor)
  rwa [← add_assoc] at hres

/-- **Sharp obstruction upper bound** (finite form of `prop:obstruction` +
`cor:upper`): for `1 ≤ m ≤ X_p`, `F.card ≤ 2X_p`, `X_p^m ≤ p` and a good class
of cardinality `Gcard ≥ p/2`,
`|mF|/Gcard ≤ 2·(3e/m)^m`. Composes the stars-and-bars multiset bound
`card_mF_le_choose` with the capstone's `obstruction_multiset_bound`
(`theorem_1_3_obstruction_threshold`). -/
theorem coverage_upper_obstruction {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (F : Finset G) (m Xp p : ℕ) (Gcard : ℝ)
    (hm1 : 1 ≤ m) (hmX : m ≤ Xp) (hf : F.card ≤ 2 * Xp) (hpX : Xp ^ m ≤ p)
    (hG : (p:ℝ) / 2 ≤ Gcard) :
    ((mF F m).card : ℝ) / Gcard ≤ 2 * ((3 * Real.exp 1 / (m:ℝ)) ^ m) := by
  calc ((mF F m).card : ℝ) / Gcard
      ≤ ((Nat.choose (F.card + m - 1) m : ℝ)) / Gcard :=
        div_le_div_of_nonneg_right (by exact_mod_cast card_mF_le_choose F m)
          (le_trans (by positivity : (0:ℝ) ≤ (p:ℝ) / 2) hG)
    _ ≤ 2 * ((3 * Real.exp 1 / (m:ℝ)) ^ m) :=
        EllipticCoverage.M3Final.obstruction_multiset_bound m Xp F.card p Gcard hm1 hmX hf
          hpX hG

/-! ### Finite-form factorial statement (`t:factorial`) -/

/-- **Finite-form `t:factorial` (uniqueness half).** If a proportion `1 - δ` of
the size-`m` multisets from `F` are unique (i.e. the number of ordered pairs of
distinct multisets with equal multiset sum is at most `δ·choose(|F|+m-1, m)`),
then `|mF| ≥ (1-δ)·choose(|F|+m-1, m)`. Together with
`coverage_upper_obstruction` this is the finite-form skeleton of the
`|mF| = (1+o(1)) p/m!` statement of Theorem 1.2: discharging the collision
hypothesis from the non-paired-collision block (`theorem_1_8_nonpaired_collisions`)
and the Stirling/Lambert-W threshold (`theorem_1_2_factorial_diameter`,
`theorem_1_4_lambert_w_threshold`) remains as documented composition work. -/
theorem factorial_two_sided_finite {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (F : Finset G) (m : ℕ) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hcoll : ((collisionPairs F m).card : ℝ)
      ≤ δ * (Nat.choose (F.card + m - 1) m : ℝ)) :
    (1 - δ) * (Nat.choose (F.card + m - 1) m : ℝ) ≤ ((mF F m).card : ℝ) := by
  have hpairle : (collisionPairs F m).card ≤ Nat.choose (F.card + m - 1) m := by
    have h1 : ((collisionPairs F m).card : ℝ)
        ≤ ((Nat.choose (F.card + m - 1) m : ℝ)) := by
      calc ((collisionPairs F m).card : ℝ)
          ≤ δ * ((Nat.choose (F.card + m - 1) m : ℝ)) := hcoll
        _ ≤ ((Nat.choose (F.card + m - 1) m : ℝ)) :=
            le_trans (mul_le_mul_of_nonneg_right hδ1
              (Nat.cast_nonneg (Nat.choose (F.card + m - 1) m))) (by rw [one_mul])
    exact_mod_cast h1
  have h1 := card_mF_ge_choose_sub_collisions F m
  have h1' : ((Nat.choose (F.card + m - 1) m : ℝ) - ((collisionPairs F m).card : ℝ))
      ≤ ((mF F m).card : ℝ) := by
    rw [← Nat.cast_sub hpairle]
    exact_mod_cast h1
  have h3 : (1 - δ) * ((Nat.choose (F.card + m - 1) m : ℝ))
      ≤ ((Nat.choose (F.card + m - 1) m : ℝ)) - ((collisionPairs F m).card : ℝ) := by
    have heq : (1 - δ) * ((Nat.choose (F.card + m - 1) m : ℝ))
        = ((Nat.choose (F.card + m - 1) m : ℝ))
          - δ * ((Nat.choose (F.card + m - 1) m : ℝ)) := by ring
    rw [heq]
    exact sub_le_sub_left hcoll _
  linarith

/-! ### Density layer -/

/-- **Union bound over the parameter family within a block.** If finitely many
exceptional events `Ev i` (indexed by the parameter family `I`, e.g. the pairs
`(m, u)` of the paper) have total cardinality at most `ε·|P|` inside the prime
block `P`, then a proportion `1 - ε` of `P` avoids all of them. This is the
`o(1)`-exception union bound over the `O_c((log P)^L loglog P)` pairs `(m,u)`
in the proof of `thm:main`. -/
theorem union_bad_fraction_le {P : Finset ℕ} {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (Ev : ι → Finset ℕ) (hPpos : 0 < P.card) :
    (((P.filter fun p => ∃ i ∈ I, p ∈ Ev i)).card : ℝ) / (P.card : ℝ)
      ≤ ∑ i ∈ I, ((Ev i).card : ℝ) / (P.card : ℝ) := by
  classical
  have hle : ((P.filter fun p => ∃ i ∈ I, p ∈ Ev i)).card ≤ ∑ i ∈ I, (Ev i).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨-, i, hi, hpi⟩ := hp
    exact Finset.mem_biUnion.2 ⟨i, hi, hpi⟩
  have hcard : (0:ℝ) < P.card := by exact_mod_cast hPpos
  calc (((P.filter fun p => ∃ i ∈ I, p ∈ Ev i)).card : ℝ) / (P.card : ℝ)
      ≤ (∑ i ∈ I, ((Ev i).card : ℝ)) / (P.card : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hle) hcard.le
    _ = ∑ i ∈ I, ((Ev i).card : ℝ) / (P.card : ℝ) := by
        rw [Finset.sum_div]

/-- **Good fraction from the union bound.** If the total exceptional fraction
over the parameter family `I` is at most `ε`, then a proportion `1 - ε` of the
prime block `P` is good for *every* parameter in `I`. -/
theorem good_fraction_of_union {P : Finset ℕ} {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (Ev : ι → Finset ℕ) (hPpos : 0 < P.card) (ε : ℝ)
    (hsum : ∑ i ∈ I, ((Ev i).card : ℝ) ≤ ε * (P.card : ℝ)) :
    1 - ε ≤ (((P.filter fun p => ∀ i ∈ I, p ∉ Ev i)).card : ℝ) / (P.card : ℝ) := by
  classical
  set badf : Finset ℕ := P.filter (fun p => ∃ i ∈ I, p ∈ Ev i) with hbadf
  set goodf : Finset ℕ := P.filter (fun p => ∀ i ∈ I, p ∉ Ev i) with hgoodf
  have hdisj : Disjoint badf goodf := by
    rw [Finset.disjoint_iff_ne]
    rintro a ha b hb hab
    subst hab
    obtain ⟨i, hi, hbi⟩ := (Finset.mem_filter.1 ha).2
    exact absurd hbi ((Finset.mem_filter.1 hb).2 i hi)
  have hunion : badf ∪ goodf = P := by
    ext p
    constructor
    · intro hcase
      rw [Finset.mem_union] at hcase
      rcases hcase with h1 | h2
      · exact (Finset.mem_filter.1 h1).1
      · exact (Finset.mem_filter.1 h2).1
    · intro hpP
      by_cases h : ∃ i ∈ I, p ∈ Ev i
      · exact Finset.mem_union.2 (Or.inl (Finset.mem_filter.2 ⟨hpP, h⟩))
      · push Not at h
        exact Finset.mem_union.2 (Or.inr (Finset.mem_filter.2 ⟨hpP, h⟩))
  have hcardN : P.card = badf.card + goodf.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hcard : (P.card : ℝ) = (badf.card : ℝ) + (goodf.card : ℝ) := by
    rw [hcardN, Nat.cast_add]
  have hsum1 : badf.card ≤ ∑ i ∈ I, (Ev i).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    simp only [hbadf, Finset.mem_filter] at hp
    obtain ⟨-, i, hi, hpi⟩ := hp
    exact Finset.mem_biUnion.2 ⟨i, hi, hpi⟩
  have hPpos' : (0:ℝ) < P.card := by exact_mod_cast hPpos
  have hbadle : ((badf).card : ℝ) / (P.card : ℝ) ≤ ε := by
    calc ((badf).card : ℝ) / (P.card : ℝ)
        ≤ (∑ i ∈ I, ((Ev i).card : ℝ)) / (P.card : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hsum1) hPpos'.le
      _ ≤ ε * (P.card : ℝ) / (P.card : ℝ) :=
          div_le_div_of_nonneg_right hsum hPpos'.le
      _ = ε := by field_simp
  have hgood : ((goodf).card : ℝ) / (P.card : ℝ) = 1 - ((badf).card : ℝ) / (P.card : ℝ) := by
    have hne : ((badf.card : ℝ) + (goodf.card : ℝ)) ≠ 0 := by
      rw [← hcard]
      exact_mod_cast hPpos.ne'
    rw [hcard]
    field_simp
    ring
  rw [hgood]
  linarith

/-- **Per-block exceptional fractions transfer to prime density one** (wired to
the capstone's `theorem_1_9_prime_density_one` /
`density_one_from_dyadic_energy_unconditional`): if the exceptional fraction in
each dyadic block `(2^k, 2^(k+1)]` is bounded by `ε k` with `ε k → 0`, then the
good set has natural prime density one. -/
theorem block_fractions_to_density_one (E : Set ℕ) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (nhds 0))
    (hbound : ∀ k : ℕ, (EllipticCoverage.M3DensityAssembly.blockBadCount E k : ℝ) /
      (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ) ≤ ε k) :
    EllipticCoverage.M3DensityAssembly.HasPrimeDensityOne Eᶜ := by
  have hfreq : Tendsto (fun k : ℕ =>
      (EllipticCoverage.M3DensityAssembly.blockBadCount E k : ℝ) /
      (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
      (fun k => div_nonneg (by positivity) (by positivity)) hbound
  exact EllipticCoverage.M3Final.density_one_from_dyadic_energy_unconditional E hfreq

/-- Membership in the finset-indexed intersection of sets. -/
theorem mem_biInter_finset {ι : Type*} {α : Type*} (s : Finset ι) (G : ι → Set α) (p : α) :
    p ∈ (⋂ i ∈ s, G i) ↔ ∀ i ∈ s, p ∈ G i := by
  simp [Set.mem_iInter]

/-- **Diagonalized simultaneous good set.** Given a growing sequence of finite
parameter sets `I n` (e.g. the dyadic-block truncations of the family of pairs
`(m, u)` of `thm:main`) and, for each parameter `i`, a good set `G i` of prime
density one, there is a *single* set `S_diag` of prime density one which is
eventually contained in every finite intersection `⋂ i ∈ I n, G i`, i.e. on
which all the parameter-wise estimates hold simultaneously. This is the
diagonalization step of the paper's "simultaneously for all `2 ≤ m ≤ …`"
assembly, wired to the capstone's `density_one_finset_inter` and
`density_one_diagonalize`. -/
theorem diagonalized_finite_intersections {ι : Type*} (I : ℕ → Finset ι)
    (hI : ∀ n, I n ⊆ I (n + 1)) (G : ι → Set ℕ)
    (hG : ∀ i, EllipticCoverage.M3DensityAssembly.HasPrimeDensityOne (G i)) :
    ∃ S_diag : Set ℕ, EllipticCoverage.M3DensityAssembly.HasPrimeDensityOne S_diag ∧
      ∀ n, ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p ∈ S_diag → ∀ i ∈ I n, p ∈ G i := by
  classical
  have hdens : ∀ n, EllipticCoverage.M3DensityAssembly.HasPrimeDensityOne
      (⋂ i ∈ I n, G i) := fun n =>
    EllipticCoverage.M3Final.density_one_finset_inter (I n) G (fun i _ => hG i)
  have hmono : ∀ n, (⋂ i ∈ I (n + 1), G i) ⊆ (⋂ i ∈ I n, G i) := by
    intro n p hp
    refine (mem_biInter_finset (I n) G p).2 (fun i hi => ?_)
    exact (mem_biInter_finset (I (n + 1)) G p).1 hp i (hI n hi)
  obtain ⟨S_diag, hd, hev⟩ := EllipticCoverage.M3Final.density_one_diagonalize
    (fun n => ⋂ i ∈ I n, G i) hmono hdens
  refine ⟨S_diag, hd, fun n => ?_⟩
  obtain ⟨N, hN⟩ := hev n
  refine ⟨N, fun p hpN hpS => ?_⟩
  have h2 := (mem_biInter_finset (I n) G p).1 (hN p hpN hpS)
  exact fun i hi => h2 i hi

end EllipticCoverage.Composition
