-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib
public import EllipticCoverage.M4Size.DyadicSizeMesh
public import EllipticCoverage.M4Energy.ConcreteDyadicEnergy
public import EllipticCoverage.M4Core.CurveModel
public import EllipticCoverage.M4Core.Asymptotics
public import EllipticCoverage.Composition.Coverage
public import EllipticCoverage.M3Final.DensityAndFactorialClose
public import EllipticCoverage.M3DensityAssembly.NaturalPrimeDensity
public import EllipticCoverage.M3DensityAssembly.DyadicBlockSum
public import EllipticCoverage.M3Final.SizeChebyshevClose

@[expose] public section

namespace EllipticCoverage.M4Capstone

open scoped BigOperators
open Filter
open Classical
open Asymptotics
open EllipticCoverage.M4Core
open EllipticCoverage.Composition

set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

/-! ## Monotonicity of additive energy -/

/-- Additive energy is monotone in the underlying finite set. -/
lemma additiveEnergy_mono {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {F G' : Finset G} (hFG : F ⊆ G') (m : ℕ) :
    additiveEnergy F m ≤ additiveEnergy G' m := by
  classical
  have hwords : words F m ⊆ words G' m := by
    intro t ht
    rw [words, Fintype.mem_piFinset] at ht ⊢
    intro i
    exact hFG (ht i)
  have hfiber : ∀ y : G, fiberCard F m y ≤ fiberCard G' m y := by
    intro y
    rw [fiberCard, fiberCard]
    apply Finset.card_le_card
    intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨hwords ht.1, ht.2⟩
  have hmF : mF F m ⊆ mF G' m := by
    intro y hy
    rw [mF, Finset.mem_image] at hy ⊢
    obtain ⟨t, ht, rfl⟩ := hy
    exact ⟨t, hwords ht, rfl⟩
  calc additiveEnergy F m
      = ∑ y ∈ mF F m, (fiberCard F m y) ^ 2 := rfl
    _ ≤ ∑ y ∈ mF F m, (fiberCard G' m y) ^ 2 := by
        apply Finset.sum_le_sum
        intro y _
        exact pow_le_pow_left₀ (Nat.zero_le _) (hfiber y) 2
    _ ≤ ∑ y ∈ mF G' m, (fiberCard G' m y) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hmF
        intro y _ _
        positivity
    _ = additiveEnergy G' m := rfl

/-- Cast of the energy as a sum of squared fibre cardinalities. -/
lemma additiveEnergy_cast {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (F : Finset G) (m : ℕ) :
    (additiveEnergy F m : ℝ) =
      ∑ y ∈ mF F m, ((fiberCard F m y : ℝ) ^ 2) := by
  rw [additiveEnergy, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro y _
  push_cast
  rfl

/-! ## The energy-bad set -/

/-- The set of primes (`p` large) for which the additive energy of a dilated
interval attains a value above the paper's threshold for some admissible `m,u`. -/
noncomputable def energyBadSet (A B : ℤ) (K L C_en b : ℝ) : Set ℕ :=
  {p | ∃ (_hp : Fact p.Prime) (m u : ℕ),
      2 ≤ m ∧
      (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) /
        Real.log (Real.log (Real.log (p : ℝ))) ∧
      1 ≤ u ∧ (u : ℝ) ≤ (Real.log (p : ℝ)) ^ L ∧
      C_en * (p : ℝ) * (Real.log (p : ℝ)) ^ b <
        ((additiveEnergy (dilatedIntervalPoints A B p u
          (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))) m : ℝ))}

lemma mem_energyBadSet {A B : ℤ} {K L C_en b : ℝ} {p : ℕ} :
    p ∈ energyBadSet A B K L C_en b ↔
      ∃ (_hp : Fact p.Prime) (m u : ℕ),
        2 ≤ m ∧
        (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) /
          Real.log (Real.log (Real.log (p : ℝ))) ∧
        1 ≤ u ∧ (u : ℝ) ≤ (Real.log (p : ℝ)) ^ L ∧
        C_en * (p : ℝ) * (Real.log (p : ℝ)) ^ b <
          ((additiveEnergy (dilatedIntervalPoints A B p u
            (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))) m : ℝ)) :=
  Iff.rfl

/-- The extra-range energy-bad set: primes for which the additive energy of the
unit dilation exceeds the paper's sharp threshold for some `2 ≤ m ≤ K loglog p`. -/
noncomputable def extraEnergyBadSet (A B : ℤ) (K C_bad ε : ℝ) : Set ℕ :=
  {p | ∃ (_hp : Fact p.Prime) (m : ℕ),
      2 ≤ m ∧
      (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) ∧
      C_bad * (16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε) *
          (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) ^ (2 * (m + 1)) / (p : ℝ) <
        ((additiveEnergy (dilatedIntervalPoints A B p 1
          (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))) (m + 1) : ℝ))}

lemma mem_extraEnergyBadSet {A B : ℤ} {K C_bad ε : ℝ} {p : ℕ} :
    p ∈ extraEnergyBadSet A B K C_bad ε ↔
      ∃ (_hp : Fact p.Prime) (m : ℕ),
        2 ≤ m ∧
        (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) ∧
        C_bad * (16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε) *
            (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) ^ (2 * (m + 1)) / (p : ℝ) <
          ((additiveEnergy (dilatedIntervalPoints A B p 1
            (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))) (m + 1) : ℝ)) :=
  Iff.rfl

lemma energyBadSet_antitone {A B : ℤ} {K L b : ℝ} :
    Antitone (fun C : ℝ => energyBadSet A B K L C b) := by
  intro C₁ C₂ hC p hp
  rw [mem_energyBadSet] at hp ⊢
  obtain ⟨hp', m, u, hm, hrange, hu, huL, henergy⟩ := hp
  refine ⟨hp', m, u, hm, hrange, hu, huL, ?_⟩
  have hle : C₁ * (p : ℝ) * (Real.log (p : ℝ)) ^ b ≤
      C₂ * (p : ℝ) * (Real.log (p : ℝ)) ^ b := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hC (by positivity)
  exact lt_of_le_of_lt hle henergy

/-! ## Double factorial bound -/

lemma doubleFactorial_odd_le_aux (k : ℕ) :
    (Nat.doubleFactorial (2 * k + 1) : ℝ) ≤ ((2 * (k : ℝ) + 2) ^ (k + 1)) := by
  induction k with
  | zero => norm_num
  | succ n ih =>
      have hstep : (Nat.doubleFactorial (2 * (n + 1) + 1) : ℝ) =
          (2 * (n : ℝ) + 3) * (Nat.doubleFactorial (2 * n + 1) : ℝ) := by
        have e : 2 * (n + 1) + 1 = 2 * n + 1 + 2 := by omega
        rw [e, Nat.doubleFactorial_add_two]
        push_cast
        ring
      have hcastR : (2 * ((n + 1 : ℕ) : ℝ) + 2) = (2 * (n : ℝ) + 4) := by
        push_cast; ring
      rw [hcastR]
      have h3 : ((2 * (n : ℝ) + 2) ^ (n + 1)) ≤ ((2 * (n : ℝ) + 4) ^ (n + 1)) := by
        apply pow_le_pow_left₀ (by positivity) (by linarith)
      calc (Nat.doubleFactorial (2 * (n + 1) + 1) : ℝ)
          = (2 * (n : ℝ) + 3) * (Nat.doubleFactorial (2 * n + 1) : ℝ) := hstep
        _ ≤ (2 * (n : ℝ) + 3) * ((2 * (n : ℝ) + 2) ^ (n + 1)) := by
            gcongr
        _ ≤ (2 * (n : ℝ) + 4) * ((2 * (n : ℝ) + 4) ^ (n + 1)) := by
            apply mul_le_mul (by linarith) h3 (by positivity) (by positivity)
        _ = ((2 * (n : ℝ) + 4) ^ (n + 1 + 1)) := by
            rw [pow_succ]; ring

/-- `(2m-1)‼ ≤ (2m)^m` for every `m`. -/
lemma doubleFactorial_odd_le (m : ℕ) :
    (Nat.doubleFactorial (2 * m - 1) : ℝ) ≤ ((2 * (m : ℝ)) ^ m) := by
  rcases m with _ | k
  · norm_num
  · have h := doubleFactorial_odd_le_aux k
    have e : (2 * (k + 1) - 1) = 2 * k + 1 := by omega
    rw [e]
    have hcast : (2 * ((k + 1 : ℕ) : ℝ)) = 2 * (k : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    exact h

/-! ## Elementary asymptotic bounds for the energy threshold -/

noncomputable def lT (P : ℕ) : ℝ := Real.log (2 * (P : ℝ))
noncomputable def lL (P : ℕ) : ℝ := Real.log (lT P)
private noncomputable def lL3 (P : ℕ) : ℝ := Real.log (lL P)

private lemma tendsto_lT : Filter.Tendsto lT Filter.atTop Filter.atTop := by
  have h : Filter.Tendsto (fun P : ℕ => 2 * (P : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
  exact Real.tendsto_log_atTop.comp h

private lemma tendsto_lL : Filter.Tendsto lL Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_lT

private lemma tendsto_lL3 : Filter.Tendsto lL3 Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_lL

lemma lT_pos : ∀ᶠ P : ℕ in Filter.atTop, 0 < lT P :=
  tendsto_lT.eventually (Filter.eventually_gt_atTop 0)

lemma lT_ge_one : ∀ᶠ P : ℕ in Filter.atTop, 1 ≤ lT P :=
  tendsto_lT.eventually (Filter.eventually_ge_atTop 1)

lemma lL_pos : ∀ᶠ P : ℕ in Filter.atTop, 0 < lL P :=
  tendsto_lL.eventually (Filter.eventually_gt_atTop 0)

private lemma lL3_pos : ∀ᶠ P : ℕ in Filter.atTop, 0 < lL3 P :=
  tendsto_lL3.eventually (Filter.eventually_gt_atTop 0)

private lemma lL_ge_one : ∀ᶠ P : ℕ in Filter.atTop, 1 ≤ lL P :=
  tendsto_lL.eventually (Filter.eventually_ge_atTop 1)

private lemma lL3_ge_one : ∀ᶠ P : ℕ in Filter.atTop, 1 ≤ lL3 P :=
  tendsto_lL3.eventually (Filter.eventually_ge_atTop 1)

/-- A first-order bound: for `m ≤ K·loglog(2P)/logloglog(2P)`,
`m·(log(2m)+C) ≤ (K+ε)·loglog(2P)` eventually. -/
private lemma eventually_mul_log_bound (K C ε : ℝ) (hK : 0 < K) (hC : 0 ≤ C)
    (hε : 0 < ε) :
    ∀ᶠ P : ℕ in Filter.atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * lL P / lL3 P →
        (m : ℝ) * (Real.log (2 * (m : ℝ)) + C) ≤ (K + ε) * lL P := by
  have hbig1 : ∀ᶠ P : ℕ in Filter.atTop, (1 : ℝ) ≤ lL3 P :=
    tendsto_lL3.eventually (Filter.eventually_ge_atTop 1)
  have hbig2 : ∀ᶠ P : ℕ in Filter.atTop, 2 * K ≤ lL3 P :=
    tendsto_lL3.eventually (Filter.eventually_ge_atTop (2 * K))
  have hbig3 : ∀ᶠ P : ℕ in Filter.atTop, K * C / ε + 1 ≤ lL3 P :=
    tendsto_lL3.eventually (Filter.eventually_ge_atTop (K * C / ε + 1))
  filter_upwards [hbig1, hbig2, hbig3, lT_ge_one, lL_pos, lL3_pos] with P hL3one hL3ge2K hL3geKC L1 hLpos hL3pos
  intro m hm hmK
  set L := lL P
  set L3 := lL3 P
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hLnonneg : 0 ≤ L := hLpos.le
  have hmK' : (m : ℝ) ≤ K * L / L3 := hmK
  have hmKL : (m : ℝ) ≤ K * L := by
    have hKLnonneg : 0 ≤ K * L := (mul_pos hK hLpos).le
    have hle : K * L / L3 ≤ K * L := by
      rw [div_le_iff₀ hL3pos]
      simpa using mul_le_mul_of_nonneg_left hL3one hKLnonneg
    exact hmK'.trans hle
  have hlogm : Real.log (m : ℝ) ≤ Real.log (K * L / L3) :=
    Real.log_le_log hmpos hmK'
  have hlogdiv : Real.log (K * L / L3) = Real.log K + Real.log L - Real.log L3 := by
    rw [Real.log_div (mul_ne_zero hK.ne' hLpos.ne') hL3pos.ne',
      Real.log_mul hK.ne' hLpos.ne']
  have h2Kpos : 0 < 2 * K := by positivity
  have hlogL3ge : Real.log (2 * K) ≤ Real.log L3 :=
    Real.log_le_log h2Kpos hL3ge2K
  have hlog2K : Real.log (2 * K) = Real.log 2 + Real.log K :=
    Real.log_mul (by norm_num) hK.ne'
  have hlog2m : Real.log (2 * (m : ℝ)) = Real.log 2 + Real.log (m : ℝ) :=
    Real.log_mul (by norm_num) hmpos.ne'
  have hlogL : Real.log L = L3 := by
    simp [L, L3, lL, lL3]
  have hlog2mle : Real.log (2 * (m : ℝ)) ≤ L3 := by
    rw [hlog2m]
    rw [hlogdiv] at hlogm
    rw [hlogL] at hlogm
    nlinarith [hlogm, hlogL3ge, hlog2K]
  have hsecond : Real.log (2 * (m : ℝ)) + C ≤ L3 + C := by linarith
  have hsecond_nonneg : 0 ≤ Real.log (2 * (m : ℝ)) + C := by
    have hle1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg hle1
    linarith
  have hmul : (m : ℝ) * (Real.log (2 * (m : ℝ)) + C) ≤ (K * L / L3) * (L3 + C) := by
    apply mul_le_mul hmK' hsecond hsecond_nonneg (by positivity)
  have hRHS : (K * L / L3) * (L3 + C) = K * L + K * C * L / L3 := by
    field_simp [ne_of_gt hL3pos]
  have hsmall : K * C * L / L3 ≤ ε * L := by
    rw [div_le_iff₀ hL3pos]
    have hL3m : K * C / ε ≤ L3 - 1 := by linarith
    have h1 : K * C ≤ ε * (L3 - 1) := by
      rw [div_le_iff₀ hε] at hL3m
      linarith
    have h2 : ε * (L3 - 1) ≤ ε * L3 := by
      have : L3 - 1 ≤ L3 := by linarith
      exact mul_le_mul_of_nonneg_left this hε.le
    have h3 : ε * L3 * L ≤ ε * L3 * L := le_rfl
    nlinarith [h1, h2, hLnonneg, hε]
  nlinarith [hmul, hRHS, hsmall]

/-- For `m` in the same range, any fixed exponential factor `exp(C·m)` is
eventually polynomially small in `log(2P)`. -/
private lemma eventually_exp_const_mul_m_le (K C ε : ℝ) (_hK : 0 < K) (hC : 0 ≤ C)
    (hε : 0 < ε) :
    ∀ᶠ P : ℕ in Filter.atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * lL P / lL3 P →
        Real.exp (C * (m : ℝ)) ≤ (lT P) ^ ε := by
  have hbig1 : ∀ᶠ P : ℕ in Filter.atTop, (1 : ℝ) ≤ lL3 P :=
    tendsto_lL3.eventually (Filter.eventually_ge_atTop 1)
  have hbig2 : ∀ᶠ P : ℕ in Filter.atTop, C * K / ε + 1 ≤ lL3 P :=
    tendsto_lL3.eventually (Filter.eventually_ge_atTop (C * K / ε + 1))
  filter_upwards [hbig1, hbig2, lT_pos, lL_pos, lL3_pos] with P hL3one hL3geCK hTpos hLpos hL3pos
  intro m hm hmK
  set L := lL P
  set L3 := lL3 P
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmK' : (m : ℝ) ≤ K * L / L3 := hmK
  have hbound : C * (m : ℝ) ≤ ε * L := by
    have hmul : C * (m : ℝ) ≤ C * (K * L / L3) :=
      mul_le_mul_of_nonneg_left hmK' hC
    have hCK : C * (K * L / L3) = C * K * L / L3 := by ring
    have hdiv : C * K * L / L3 ≤ ε * L := by
      rw [div_le_iff₀ hL3pos]
      have hL3m : C * K / ε ≤ L3 - 1 := by linarith
      have h1 : C * K ≤ ε * (L3 - 1) := by
        rw [div_le_iff₀ hε] at hL3m
        linarith
      have h2 : ε * (L3 - 1) ≤ ε * L3 := by
        have : L3 - 1 ≤ L3 := by linarith
        exact mul_le_mul_of_nonneg_left this hε.le
      nlinarith [h1, h2, hLpos, hε]
    calc C * (m : ℝ) ≤ C * (K * L / L3) := hmul
      _ = C * K * L / L3 := hCK
      _ ≤ ε * L := hdiv
  have hexp : Real.exp (C * (m : ℝ)) ≤ Real.exp (ε * L) := Real.exp_le_exp.mpr hbound
  have hrpow : (lT P) ^ ε = Real.exp (ε * L) := by
    rw [Real.rpow_def_of_pos hTpos]
    congr 1
    change Real.log (lT P) * ε = ε * lL P
    rw [show lL P = Real.log (lT P) from rfl]
    ring
  rwa [hrpow]

/-- The grid size `M·U` is eventually at most `(log(2P))^(L + ε/4)`. -/
private lemma eventually_grid_size_le (K L ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ P : ℕ in Filter.atTop,
      ∀ M U : ℕ,
        (M : ℝ) ≤ (K + ε / 4) * lL P / lL3 P + 1 →
        (U : ℝ) ≤ (lT P) ^ L →
          (M : ℝ) * (U : ℝ) ≤ (lT P) ^ (L + ε / 4) := by
  have hlin : ∀ᶠ P : ℕ in Filter.atTop, 2 * (K + ε / 4) * lL P + 1 ≤ (lT P) ^ (ε / 4) := by
    have hlittle : (fun P : ℕ => Real.log (lT P)) =o[Filter.atTop]
        (fun P : ℕ => (lT P) ^ (ε / 4)) :=
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < ε / 4 by positivity)).comp_tendsto tendsto_lT
    have h := hlittle.def (show (0 : ℝ) < 1 / (2 * (K + ε / 4) + 1) by positivity)
    filter_upwards [h, lT_pos, lT_ge_one, lL_ge_one] with P hP hTpos hT1 hL1
    have hnorm : |lL P| ≤ (1 / (2 * (K + ε / 4) + 1)) * |(lT P) ^ (ε / 4)| := by
      simpa [lL, Real.norm_eq_abs] using hP
    have hLnonneg : 0 ≤ lL P := Real.log_nonneg hT1
    have hrpow_nonneg : 0 ≤ (lT P) ^ (ε / 4) := Real.rpow_nonneg hTpos.le _
    rw [abs_of_nonneg hLnonneg, abs_of_nonneg hrpow_nonneg] at hnorm
    have hden : 0 < 2 * (K + ε / 4) + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 2 * (K + ε / 4) + 1)
    have hright : (2 * (K + ε / 4) + 1) *
        ((1 / (2 * (K + ε / 4) + 1)) * (lT P) ^ (ε / 4)) = (lT P) ^ (ε / 4) := by
      field_simp [ne_of_gt hden]
    rw [hright] at hmul
    nlinarith [hmul, hL1]
  have hAL : ∀ᶠ P : ℕ in Filter.atTop, 1 ≤ (K + ε / 4) * lL P := by
    have hA : 0 < K + ε / 4 := by positivity
    have hLbig : ∀ᶠ P : ℕ in Filter.atTop, 1 / (K + ε / 4) ≤ lL P :=
      tendsto_lL.eventually (Filter.eventually_ge_atTop (1 / (K + ε / 4)))
    filter_upwards [hLbig] with P hP
    rw [div_le_iff₀ hA] at hP
    linarith
  filter_upwards [hlin, hAL, lT_pos, lT_ge_one, lL_pos, lL3_pos, lL3_ge_one] with P hlin hAL hTpos hT1 hLpos hL3pos hL3one
  intro M U hM hU
  have hdiv : (K + ε / 4) * lL P / lL3 P ≤ (K + ε / 4) * lL P := by
    rw [div_le_iff₀ hL3pos]
    have hA : 0 ≤ K + ε / 4 := by positivity
    have hALnonneg : 0 ≤ (K + ε / 4) * lL P := mul_nonneg hA hLpos.le
    simpa using mul_le_mul_of_nonneg_left hL3one hALnonneg
  have hMpos : (M : ℝ) ≤ 2 * (K + ε / 4) * lL P := by
    have : (K + ε / 4) * lL P / lL3 P + 1 ≤ 2 * ((K + ε / 4) * lL P) := by linarith
    linarith
  have hMnonneg : 0 ≤ (M : ℝ) := by positivity
  have hUnonneg : 0 ≤ (U : ℝ) := by positivity
  have hTnonneg : 0 ≤ lT P := hTpos.le
  have hstep : (M : ℝ) * (U : ℝ) ≤
      (2 * (K + ε / 4) * lL P) * (lT P) ^ L := by
    apply mul_le_mul hMpos hU hUnonneg (by positivity)
  have hfac : 2 * (K + ε / 4) * lL P ≤ (lT P) ^ (ε / 4) := by linarith
  have hfinal : (2 * (K + ε / 4) * lL P) * (lT P) ^ L ≤
      (lT P) ^ (ε / 4) * (lT P) ^ L := by
    apply mul_le_mul_of_nonneg_right hfac
    exact Real.rpow_nonneg hTnonneg _
  have hcomb : (lT P) ^ (ε / 4) * (lT P) ^ L = (lT P) ^ (L + ε / 4) := by
    rw [← Real.rpow_add hTpos]
    congr 1
    ring
  linarith [hstep, hfinal, hcomb.le, hcomb.ge]

/-- Markov's inequality for a finite sum of nonnegative reals. -/
private lemma markov_card_filter_mul_le_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) (t : ℝ) :
    ((s.filter (fun a => t ≤ f a)).card : ℝ) * t ≤ ∑ a ∈ s, f a := by
  classical
  calc ((s.filter (fun a => t ≤ f a)).card : ℝ) * t
      = ∑ a ∈ s.filter (fun a => t ≤ f a), t := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ s.filter (fun a => t ≤ f a), f a := by
        apply Finset.sum_le_sum
        intro a ha
        exact (Finset.mem_filter.mp ha).2
    _ ≤ ∑ a ∈ s, f a := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro a ha _
        exact hf a ha

/-- The per-fibre energy estimate: the contribution of one `(m,u)` fibre of a
bad dyadic block is at most `12·P·T^(K+ε/2)`. -/
private lemma energy_term_le (P m X : ℕ) (K ε D : ℝ)
    (_hK : 1 ≤ K) (hε : 0 < ε) (hD : 1 ≤ D) (hm2 : 2 ≤ m)
    (hXpos : 1 ≤ X) (hXP : X < P)
    (hT1 : 1 ≤ lT P)
    (hXm : (X : ℝ) ^ m ≤ 2 * (P : ℝ))
    (hmb : (m : ℝ) * (Real.log (2 * (m : ℝ)) + 2 * Real.log D) ≤
      (K + ε / 2) * lL P)
    (hsmall : ((2 * (m : ℝ)) ^ (2 * m)) * (X : ℝ) ^ (-(1 / 48 : ℝ)) ≤ 1)
    (h16 : (m : ℝ) * (16 : ℝ) ^ m ≤ (lT P) ^ (ε / 4))
    (hdf : (Nat.doubleFactorial (2 * m - 1) : ℝ) ≤ ((2 * (m : ℝ)) ^ m)) :
    (X : ℝ) ^ m * D ^ (2 * m) *
        ((Nat.doubleFactorial (2 * m - 1) : ℝ) +
          (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ)))
      + (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
          Real.log (2 * (X : ℝ)) / (P : ℝ)
      ≤ 12 * (P : ℝ) * (lT P) ^ (K + ε / 2) := by
  have hPpos : (0 : ℝ) < P := by
    have : 0 < X := by omega
    exact_mod_cast (by omega : 0 < P)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hbase_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hTpos : 0 < lT P := lt_of_lt_of_le zero_lt_one hT1
  have hpowm_ge_one : (1 : ℝ) ≤ (2 * (m : ℝ)) ^ m := by
    calc (1 : ℝ) = 1 ^ m := (one_pow m).symm
      _ ≤ (2 * (m : ℝ)) ^ m := by
          apply pow_le_pow_left₀ (by norm_num)
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
          linarith
  have hbracket : (Nat.doubleFactorial (2 * m - 1) : ℝ) +
      (2 * (m : ℝ)) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ)) ≤
      2 * (2 * (m : ℝ)) ^ m := by linarith
  have hterm1 : (X : ℝ) ^ m * D ^ (2 * m) *
      ((Nat.doubleFactorial (2 * m - 1) : ℝ) +
        (2 * (m : ℝ)) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ)))
      ≤ 4 * (P : ℝ) * (((2 * (m : ℝ)) ^ m) * D ^ (2 * m)) := by
    set base : ℝ := ((2 * (m : ℝ)) ^ m) * D ^ (2 * m) with hbase
    have hbase_nonneg : 0 ≤ base := by rw [hbase]; positivity
    calc (X : ℝ) ^ m * D ^ (2 * m) *
          ((Nat.doubleFactorial (2 * m - 1) : ℝ) +
            (2 * (m : ℝ)) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ)))
        ≤ (X : ℝ) ^ m * D ^ (2 * m) * (2 * (2 * (m : ℝ)) ^ m) := by
            apply mul_le_mul_of_nonneg_left hbracket
            positivity
      _ = 2 * ((X : ℝ) ^ m * base) := by rw [hbase]; ring
      _ ≤ 2 * ((2 * (P : ℝ)) * base) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_right hXm hbase_nonneg
      _ = 4 * (P : ℝ) * base := by ring
  have hlogbase : Real.log (((2 * (m : ℝ)) ^ m) * D ^ (2 * m)) =
      (m : ℝ) * (Real.log (2 * (m : ℝ)) + 2 * Real.log D) := by
    rw [Real.log_mul (pow_ne_zero _ hbase_pos.ne') (pow_ne_zero _ hDpos.ne'),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hbase_le : ((2 * (m : ℝ)) ^ m) * D ^ (2 * m) ≤ (lT P) ^ (K + ε / 2) := by
    have hpos : 0 < ((2 * (m : ℝ)) ^ m) * D ^ (2 * m) := by positivity
    rw [← Real.exp_log hpos]
    rw [hlogbase]
    calc Real.exp ((m : ℝ) * (Real.log (2 * (m : ℝ)) + 2 * Real.log D))
        ≤ Real.exp ((K + ε / 2) * lL P) := Real.exp_le_exp.mpr hmb
      _ = (lT P) ^ (K + ε / 2) := by
          rw [Real.rpow_def_of_pos hTpos]
          congr 1
          rw [show lL P = Real.log (lT P) from rfl]
          ring
  have hterm1' : (X : ℝ) ^ m * D ^ (2 * m) *
      ((Nat.doubleFactorial (2 * m - 1) : ℝ) +
        (2 * (m : ℝ)) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ)))
      ≤ 4 * (P : ℝ) * (lT P) ^ (K + ε / 2) := by
    calc _ ≤ 4 * (P : ℝ) * (((2 * (m : ℝ)) ^ m) * D ^ (2 * m)) := hterm1
      _ ≤ 4 * (P : ℝ) * (lT P) ^ (K + ε / 2) := by
          apply mul_le_mul_of_nonneg_left hbase_le
          positivity
  have hX2m : (X : ℝ) ^ (2 * m) ≤ (2 * (P : ℝ)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (X : ℝ) ^ m) hXm 2
    rw [← pow_mul] at hsq
    convert hsq using 2
    omega
  have hlog2X : Real.log (2 * (X : ℝ)) ≤ lT P := by
    rw [lT]
    apply Real.log_le_log (by positivity)
    have hXltP : (X : ℝ) < (P : ℝ) := by exact_mod_cast hXP
    linarith
  have hlog2X_nonneg : 0 ≤ Real.log (2 * (X : ℝ)) := by
    apply Real.log_nonneg
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXpos
    linarith
  have hterm2 : (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
      Real.log (2 * (X : ℝ)) / (P : ℝ) ≤
      4 * (P : ℝ) * (lT P) ^ (K + ε / 2) := by
    have hstep : (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
        Real.log (2 * (X : ℝ)) / (P : ℝ) ≤
        (m : ℝ) * (16 : ℝ) ^ m * (2 * (P : ℝ)) ^ 2 * (lT P) / (P : ℝ) := by
      have hnum : (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
          Real.log (2 * (X : ℝ)) ≤
          (m : ℝ) * (16 : ℝ) ^ m * (2 * (P : ℝ)) ^ 2 * (lT P) := by
        have hm16 : 0 ≤ (m : ℝ) * (16 : ℝ) ^ m := by positivity
        calc (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
              Real.log (2 * (X : ℝ))
            ≤ (m : ℝ) * (16 : ℝ) ^ m * (2 * (P : ℝ)) ^ 2 *
              Real.log (2 * (X : ℝ)) := by
                apply mul_le_mul_of_nonneg_right _ hlog2X_nonneg
                exact mul_le_mul_of_nonneg_left hX2m hm16
          _ ≤ (m : ℝ) * (16 : ℝ) ^ m * (2 * (P : ℝ)) ^ 2 * (lT P) := by
                apply mul_le_mul_of_nonneg_left hlog2X (by positivity)
      exact div_le_div_of_nonneg_right hnum hPpos.le
    have hsimp : (m : ℝ) * (16 : ℝ) ^ m * (2 * (P : ℝ)) ^ 2 * (lT P) / (P : ℝ) =
        4 * (m : ℝ) * (16 : ℝ) ^ m * (lT P) * (P : ℝ) := by
      field_simp [hPpos.ne']
      ring
    have hexp : (lT P) ^ (1 + ε / 4) ≤ (lT P) ^ (K + ε / 2) := by
      apply Real.rpow_le_rpow_of_exponent_le hT1
      linarith
    have hcomb : (lT P) ^ (ε / 4) * lT P = (lT P) ^ (1 + ε / 4) := by
      calc (lT P) ^ (ε / 4) * lT P
          = (lT P) ^ (ε / 4) * (lT P) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (lT P) ^ (ε / 4 + 1) := by rw [Real.rpow_add hTpos]
        _ = (lT P) ^ (1 + ε / 4) := by congr 1; ring
    have hA : 4 * (m : ℝ) * (16 : ℝ) ^ m * (lT P) ≤
        4 * (lT P) ^ (ε / 4) * (lT P) := by
      have hc : 0 ≤ 4 * (lT P) := by positivity
      have h := mul_le_mul_of_nonneg_left h16 hc
      nlinarith
    have hB : 4 * (m : ℝ) * (16 : ℝ) ^ m * (lT P) * (P : ℝ) ≤
        4 * (lT P) ^ (ε / 4) * (lT P) * (P : ℝ) :=
      mul_le_mul_of_nonneg_right hA hPpos.le
    calc (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
          Real.log (2 * (X : ℝ)) / (P : ℝ)
        ≤ (m : ℝ) * (16 : ℝ) ^ m * (2 * (P : ℝ)) ^ 2 * (lT P) / (P : ℝ) := hstep
      _ = 4 * (m : ℝ) * (16 : ℝ) ^ m * (lT P) * (P : ℝ) := hsimp
      _ ≤ 4 * (lT P) ^ (ε / 4) * (lT P) * (P : ℝ) := hB
      _ = 4 * (P : ℝ) * ((lT P) ^ (ε / 4) * lT P) := by ring
      _ = 4 * (P : ℝ) * (lT P) ^ (1 + ε / 4) := by rw [hcomb]
      _ ≤ 4 * (P : ℝ) * (lT P) ^ (K + ε / 2) := by
            apply mul_le_mul_of_nonneg_left hexp
            positivity
  have hsum : (X : ℝ) ^ m * D ^ (2 * m) *
        ((Nat.doubleFactorial (2 * m - 1) : ℝ) +
          (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ)))
      + (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
          Real.log (2 * (X : ℝ)) / (P : ℝ)
      ≤ 4 * (P : ℝ) * (lT P) ^ (K + ε / 2) +
        4 * (P : ℝ) * (lT P) ^ (K + ε / 2) := add_le_add hterm1' hterm2
  have hPT : 0 ≤ (P : ℝ) * (lT P) ^ (K + ε / 2) := by positivity
  nlinarith [hsum, hPT]

/-- The exponential factor `m·16^m` is eventually below `T^(ε/4)` on the
admissible range for `m`. -/
private lemma eventually_m_pow_le (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ P : ℕ in Filter.atTop, ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ≤ K * lL P / lL3 P →
        (m : ℝ) * (16 : ℝ) ^ m ≤ (lT P) ^ (ε / 4) := by
  have hlog32 : 0 ≤ Real.log 32 := by
    apply Real.log_nonneg
    norm_num
  have hexp := eventually_exp_const_mul_m_le K (Real.log 32) (ε / 4) hK hlog32
    (by positivity : (0 : ℝ) < ε / 4)
  filter_upwards [hexp] with P hP
  intro m hm2 hmK
  have hm32 : (m : ℝ) * (16 : ℝ) ^ m ≤ (32 : ℝ) ^ m := by
    have hmle : (m : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := m))
    have h16nonneg : 0 ≤ (16 : ℝ) ^ m := by positivity
    calc (m : ℝ) * (16 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (16 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hmle h16nonneg
      _ = (32 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  have h32 : (32 : ℝ) ^ m = Real.exp (Real.log 32 * (m : ℝ)) := by
    rw [← Real.rpow_natCast (32 : ℝ) m, Real.rpow_def_of_pos (by norm_num)]
  rw [h32] at hm32
  exact hm32.trans (hP m hm2 hmK)

/-- The actual log-power threshold is eventually at least the auxiliary
`T^(b-ε/8)` threshold. -/
private lemma eventually_log_rpow_lower (K L ε : ℝ)
    (hK : 0 < K) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∀ᶠ P : ℕ in Filter.atTop,
      (lT P) ^ (L + K + ε - ε / 8) ≤
        (Real.log (P : ℝ)) ^ (L + K + ε) := by
  have hTtwo : ∀ᶠ P : ℕ in Filter.atTop, 2 * Real.log 2 ≤ lT P :=
    tendsto_lT.eventually (Filter.eventually_ge_atTop (2 * Real.log 2))
  have hLvlarge : ∀ᶠ P : ℕ in Filter.atTop,
      16 * (L + K + ε) * Real.log 2 / ε ≤ lL P :=
    tendsto_lL.eventually
      (Filter.eventually_ge_atTop (16 * (L + K + ε) * Real.log 2 / ε))
  have hP2 : ∀ᶠ P : ℕ in Filter.atTop, 2 ≤ P := Filter.eventually_ge_atTop 2
  filter_upwards [lT_pos, hTtwo, lT_ge_one, hLvlarge, lL_pos, hP2]
    with P hTpos hTtwo hTone hLvlarge hLvpos hP2
  set b : ℝ := L + K + ε with hb
  have hbpos' : 0 < b := by rw [hb]; positivity
  set T : ℝ := lT P with hT
  set Lv : ℝ := lL P with hLv
  set R : ℝ := Real.log 2 / T with hR
  have hTne : T ≠ 0 := hTpos.ne'
  have hRnonneg : 0 ≤ R := by rw [hR]; positivity
  have hRle : R ≤ 1 / 2 := by
    rw [hR]
    rw [div_le_iff₀ hTpos]
    linarith
  have honeR : 0 < 1 - R := by linarith
  have hlog1R : Real.log (1 - R) = - Real.log (1 / (1 - R)) := by
    rw [one_div, Real.log_inv]
    ring
  have hx1 : (1 : ℝ) ≤ 1 / (1 - R) := by
    rw [one_div]
    rw [one_le_inv₀ honeR]
    linarith
  have hxpos : 0 < 1 / (1 - R) := by positivity
  have hlogx_le : Real.log (1 / (1 - R)) ≤ 1 / (1 - R) - 1 :=
    Real.log_le_sub_one_of_pos hxpos
  have hratio : 1 / (1 - R) - 1 ≤ 2 * R := by
    have hEq : 1 / (1 - R) - 1 = R / (1 - R) := by
      field_simp [honeR.ne']
      ring
    rw [hEq]
    rw [div_le_iff₀ honeR]
    nlinarith [hRnonneg, hRle]
  have hlogbound : -2 * R ≤ Real.log (1 - R) := by linarith
  have hlogP_eq0 : Real.log (P : ℝ) = T - Real.log 2 := by
    rw [hT]
    have hPne : (P : ℝ) ≠ 0 := by positivity
    rw [show lT P = Real.log (2 * (P : ℝ)) from rfl,
      Real.log_mul (by norm_num) hPne]
    ring
  have hlogP_pos : 0 < Real.log (P : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hlogP_eq : Real.log (P : ℝ) = T * (1 - R) := by
    rw [hlogP_eq0, hR]
    field_simp [hTne]
  have hloglogP : Real.log (Real.log (P : ℝ)) = Lv + Real.log (1 - R) := by
    rw [hlogP_eq, Real.log_mul (ne_of_gt hTpos) (ne_of_gt honeR)]
    rw [hLv]
    rfl
  have hloglogP_ge : Lv - 2 * R ≤ Real.log (Real.log (P : ℝ)) := by
    rw [hloglogP]
    linarith
  have hprod : 16 * b * Real.log 2 / ε ≤ T * Lv := by
    have h1 : 16 * b * Real.log 2 / ε ≤ Lv := by simpa using hLvlarge
    have h2 : Lv ≤ T * Lv := by
      simpa using mul_le_mul_of_nonneg_right hTone (le_of_lt hLvpos)
    linarith
  have h1 : 16 * b * Real.log 2 ≤ ε * (T * Lv) := by
    rw [div_le_iff₀ hε] at hprod
    simpa [mul_comm, mul_left_comm, mul_assoc] using hprod
  have h2 : 2 * b * Real.log 2 ≤ (ε / 8) * (T * Lv) := by nlinarith [h1]
  have hRval : 2 * b * R = 2 * b * Real.log 2 / T := by
    rw [hR]
    ring
  have h3 : 2 * b * R ≤ (ε / 8) * Lv := by
    rw [hRval, div_le_iff₀ hTpos]
    nlinarith [h2]
  have hcoef : (b - ε / 8) * Lv ≤ b * (Lv - 2 * R) := by nlinarith [h3]
  have hmain : (b - ε / 8) * Lv ≤ b * Real.log (Real.log (P : ℝ)) := by
    have h1 : b * (Lv - 2 * R) ≤ b * Real.log (Real.log (P : ℝ)) :=
      mul_le_mul_of_nonneg_left hloglogP_ge hbpos'.le
    linarith
  rw [Real.rpow_def_of_pos hTpos, Real.rpow_def_of_pos hlogP_pos]
  apply Real.exp_le_exp.mpr
  simpa [hT, hLv, lL, mul_comm, mul_left_comm, mul_assoc] using hmain


/-- If `exp 1 ≤ A ≤ B`, then `A / log A ≤ B / log B`. -/
private lemma log_div_self_le_of_le {A B : ℝ}
    (hA1 : 1 < A) (hB1 : 1 < B)
    (hAexp : Real.exp 1 ≤ A) (hBexp : Real.exp 1 ≤ B) (hAB : A ≤ B) :
    A / Real.log A ≤ B / Real.log B := by
  have hlogApos : 0 < Real.log A := Real.log_pos hA1
  have hlogBpos : 0 < Real.log B := Real.log_pos hB1
  have hanti := Real.log_div_self_antitoneOn hAexp hBexp hAB
  have ha : 0 < Real.log A / A := div_pos hlogApos (lt_trans zero_lt_one hA1)
  have hb : 0 < Real.log B / B := div_pos hlogBpos (lt_trans zero_lt_one hB1)
  have := (inv_le_inv₀ ha hb).mpr hanti
  simpa [inv_div] using this

/-- Eventually `log log P` exceeds `exp 1`. -/
private lemma eventually_log_log_ge_exp_one :
    ∀ᶠ P : ℕ in Filter.atTop, Real.exp 1 ≤ Real.log (Real.log (P : ℝ)) := by
  have hlogP : Filter.Tendsto (fun P : ℕ => Real.log (P : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Filter.Tendsto (fun P : ℕ => Real.log (Real.log (P : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlogP
  exact hloglog.eventually (Filter.eventually_ge_atTop (Real.exp 1))

/-- Eventually `log log (2P)` exceeds `exp 1`. -/
private lemma eventually_lL_ge_exp_one :
    ∀ᶠ P : ℕ in Filter.atTop, Real.exp 1 ≤ lL P :=
  tendsto_lL.eventually (Filter.eventually_ge_atTop (Real.exp 1))

/-- The good primes in a dyadic block that survive the `u`-dilation. -/
noncomputable def goodPrimes (A B : ℤ) (P u : ℕ) : Finset ℕ :=
  (M3Final.dyadicBlock P).filter
    (fun p => M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (u : ℤ))

/-- Membership in `goodPrimes`. -/
lemma mem_goodPrimes {A B : ℤ} {P u p : ℕ} :
    p ∈ goodPrimes A B P u ↔
      p ∈ M3Final.dyadicBlock P ∧ M4Core.IsGoodPrime A B p ∧ ¬ (p : ℤ) ∣ (u : ℤ) := by
  simp [goodPrimes]

/-- Per-block energy-bad cardinality estimate. -/
private lemma energy_bad_card_le
    {A B : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {K L ε Kc C₀ D : ℝ} {P₀ : ℕ}
    (hK : 0 < K) (hK1 : 1 ≤ K) (hKKc : K ≤ Kc) (hL : 0 ≤ L) (hε : 0 < ε)
    (hKc : 0 < Kc) (hC₀ : 0 < C₀) (hD : 1 ≤ D)
    (hprop : ∀ (P m u X : ℕ), P₀ ≤ P → 2 ≤ m → 1 ≤ u → 1 ≤ X → X < P → u ^ 2 ≤ X →
      0 < (goodPrimes A B P u).card ∧
      (1 / ((goodPrimes A B P u).card : ℝ)) *
        ∑ p ∈ (goodPrimes A B P u).attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (mem_goodPrimes.mp p.2).1).2.2.1⟩
           (M4Core.additiveEnergy (M4Core.dilatedIntervalPoints A B p.1 u X) m : ℝ)) ≤
        C₀ * ((X : ℝ) ^ m * D ^ (2 * m) *
          (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
            (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))) +
          (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
            Real.log (2 * (X : ℝ)) / (P : ℝ)))
    {P k : ℕ} (hkP : P = 2 ^ k) (hP : 400000 ≤ P)
    (hdisc : (4 * A ^ 3 + 27 * B ^ 2).natAbs < P)
    (hPP₀ : P₀ ≤ P)
    (hT1 : 1 ≤ lT P) (hLpos : 0 < lL P) (hL3pos : 0 < lL3 P) (hL3ge1 : 1 ≤ lL3 P)
    (hPexp : Real.exp 1 ≤ Real.log (Real.log (P : ℝ)))
    (hLexp : Real.exp 1 ≤ lL P)
    (hcore : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ Kc * lL P →
        ∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ (lT P) ^ L →
          8 * (lT P) ^ 2 ≤ (X_minus P m : ℝ) ∧
          (lT P) ^ (2 * L) ≤ (X_minus P m : ℝ) ∧
          (u : ℝ) ^ 2 ≤ (X_minus P m : ℝ) ∧
          X_plus P m < P ∧
          2 ≤ lT P ∧
          1 ≤ X_minus P m)
    (hsmall : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ Kc * lL P →
        ((2 * (m : ℝ)) ^ (2 * m)) * (X_minus P m : ℝ) ^ (-(1 / 48 : ℝ)) ≤ 1)
    (hmpow : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ Kc * lL P / lL3 P →
        (m : ℝ) * (16 : ℝ) ^ m ≤ (lT P) ^ (ε / 4))
    (hmlog : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ Kc * lL P / lL3 P →
        (m : ℝ) * (Real.log (2 * (m : ℝ)) + 2 * Real.log D) ≤
          (K + ε / 2) * lL P)
    (hlower : (lT P) ^ (L + K + ε - ε / 8) ≤
        (Real.log (P : ℝ)) ^ (L + K + ε)) :
    ((M4Size.dyadicBadFinset (energyBadSet A B K L 1 (L + K + ε)) k).card : ℝ) ≤
      (Nat.floor (Kc * lL P / lL3 P) : ℝ) * (Nat.floor ((lT P) ^ L) : ℝ) *
        ((M3Final.dyadicBlock P).card : ℝ) *
        (12 * C₀ * (lT P) ^ (-(L + 3 * ε / 8))) := by
  classical
  set T : ℝ := lT P with hT
  set blk : Finset ℕ := M3Final.dyadicBlock P with hblk
  set Bk : ℕ := blk.card with hBk
  set M : ℕ := Nat.floor (Kc * lL P / lL3 P) with hM
  set U : ℕ := Nat.floor (T ^ L) with hU
  set b : ℝ := L + K + ε with hb
  set t : ℝ := (P : ℝ) * T ^ (b - ε / 8) with ht
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hTne : T ≠ 0 := hTpos.ne'
  have hPpos : (0 : ℝ) < (P : ℝ) := by positivity
  have htpos : 0 < t := by
    rw [ht]
    exact mul_pos hPpos (Real.rpow_pos_of_pos hTpos _)
  let Good : ℕ → Finset ℕ := fun u => goodPrimes A B P u
  have good_subset : ∀ u : ℕ, Good u ⊆ blk := by
    intro u p hp
    have hp' : p ∈ goodPrimes A B P u := by simpa [Good] using hp
    exact by simpa [goodPrimes, blk, hblk] using (Finset.filter_subset _ _ hp')
  let e : (m : ℕ) → (u : ℕ) → ↥(Good u) → ℝ := fun m u q =>
    letI : Fact q.1.Prime :=
      ⟨(M3Final.mem_dyadicBlock.mp (mem_goodPrimes.mp (show q.1 ∈ goodPrimes A B P u from q.2)).1).2.2.1⟩
    (additiveEnergy (dilatedIntervalPoints A B q.1 u (X_plus P m)) m : ℝ)
  let Fib : ℕ → ℕ → Finset ℕ := fun m u =>
    ((Good u).attach.filter (fun q => t ≤ e m u q)).image Subtype.val
  let Uall : Finset ℕ :=
    (Finset.Icc 2 M).biUnion (fun m =>
      (Finset.Icc 1 U).biUnion (fun u => Fib m u))
  have hfib : ∀ m ∈ Finset.Icc 2 M, ∀ u ∈ Finset.Icc 1 U,
      ((Fib m u).card : ℝ) ≤
        ((Good u).card : ℝ) * (12 * C₀ * T ^ (-(L + 3 * ε / 8))) := by
    intro m hm u hu
    rw [Finset.mem_Icc] at hm hu
    obtain ⟨hm2, hmM⟩ := hm
    obtain ⟨hu1, huU⟩ := hu
    have hmKg : (m : ℝ) ≤ Kc * lL P / lL3 P := by
      have h1 : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
      have h2 : (M : ℝ) ≤ Kc * lL P / lL3 P := by
        rw [hM]
        exact Nat.floor_le (by positivity)
      exact h1.trans h2
    have hmKgL : (m : ℝ) ≤ Kc * lL P := by
      have hKLnonneg : 0 ≤ Kc * lL P := by positivity
      have hle : Kc * lL P / lL3 P ≤ Kc * lL P := by
        rw [div_le_iff₀ hL3pos]
        simpa using mul_le_mul_of_nonneg_left hL3ge1 hKLnonneg
      exact hmKg.trans hle
    have huUle : (u : ℝ) ≤ T ^ L := by
      have h1 : (u : ℝ) ≤ (U : ℝ) := by exact_mod_cast huU
      have h2 : (U : ℝ) ≤ T ^ L := by
        rw [hU]
        exact Nat.floor_le (by positivity)
      exact h1.trans h2
    obtain ⟨_hX8, _hX2L, hu2Xm, hXpP, _hT2, hXm1⟩ :=
      hcore m hm2 hmKgL u hu1 huUle
    have hXmposR : (0 : ℝ) < (X_minus P m : ℝ) := by
      exact_mod_cast (by omega : 0 < X_minus P m)
    have hXmXp : X_minus P m ≤ X_plus P m := by
      unfold X_minus X_plus
      apply Nat.floor_mono
      apply Real.rpow_le_rpow (by positivity)
      · exact_mod_cast (by omega : P ≤ 2 * P)
      · positivity
    have hXp1 : 1 ≤ X_plus P m := le_trans hXm1 hXmXp
    have hXmXpR : (X_minus P m : ℝ) ≤ (X_plus P m : ℝ) := by exact_mod_cast hXmXp
    have hu2Xp : u ^ 2 ≤ X_plus P m := by
      exact_mod_cast (le_trans hu2Xm hXmXpR)
    have hsmallXp : ((2 * (m : ℝ)) ^ (2 * m)) *
        (X_plus P m : ℝ) ^ (-(1 / 48 : ℝ)) ≤ 1 := by
      have hle := hsmall m hm2 hmKgL
      have hrpow := Real.rpow_le_rpow_of_nonpos hXmposR
        hXmXpR (by norm_num : (-(1 / 48) : ℝ) ≤ 0)
      have hm2m_nonneg : 0 ≤ ((2 * (m : ℝ)) ^ (2 * m)) := by positivity
      exact (mul_le_mul_of_nonneg_left hrpow hm2m_nonneg).trans hle
    have hXm : (X_plus P m : ℝ) ^ m ≤ 2 * (P : ℝ) := by
      have hXle : (X_plus P m : ℝ) ≤ (((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ))) :=
        Nat.floor_le (by positivity)
      have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (X_plus P m : ℝ)) hXle m
      have hpow_eq : ((((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ))) ^ m) =
          ((2 * P : ℕ) : ℝ) := by
        rw [one_div]
        exact Real.rpow_inv_natCast_pow (by positivity) (by omega : m ≠ 0)
      calc (X_plus P m : ℝ) ^ m
          ≤ ((((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ))) ^ m) := hpow
        _ = ((2 * P : ℕ) : ℝ) := hpow_eq
        _ = 2 * (P : ℝ) := by push_cast; ring
    have h16 := hmpow m hm2 hmKg
    have hmb := hmlog m hm2 hmKg
    have hdf := doubleFactorial_odd_le m
    have hterm := energy_term_le P m (X_plus P m) K ε D hK1 hε hD hm2
      hXp1 hXpP hT1 hXm hmb hsmallXp h16 hdf
    have hprop' := hprop P m u (X_plus P m) hPP₀ hm2 hu1 hXp1 hXpP hu2Xp
    obtain ⟨hgoodpos, hnorm⟩ := hprop'
    have hnorm' : (1 / ((Good u).card : ℝ)) *
        ∑ q ∈ (Good u).attach, e m u q ≤
        C₀ * ((X_plus P m : ℝ) ^ m * D ^ (2 * m) *
          (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
            (2 * m : ℝ) ^ (2 * m) * (X_plus P m : ℝ) ^ (-(1 / 48 : ℝ))) +
          (m : ℝ) * (16 : ℝ) ^ m * (X_plus P m : ℝ) ^ (2 * m) *
            Real.log (2 * (X_plus P m : ℝ)) / (P : ℝ)) := by
      simpa [Good, e, goodPrimes] using hnorm
    have hterm' : (X_plus P m : ℝ) ^ m * D ^ (2 * m) *
          (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
            (2 * m : ℝ) ^ (2 * m) * (X_plus P m : ℝ) ^ (-(1 / 48 : ℝ))) +
          (m : ℝ) * (16 : ℝ) ^ m * (X_plus P m : ℝ) ^ (2 * m) *
            Real.log (2 * (X_plus P m : ℝ)) / (P : ℝ) ≤
        12 * (P : ℝ) * T ^ (K + ε / 2) := by
      simpa [T] using hterm
    have hnorm'' : (1 / ((Good u).card : ℝ)) *
        ∑ q ∈ (Good u).attach, e m u q ≤
        C₀ * (12 * (P : ℝ) * T ^ (K + ε / 2)) := by
      exact hnorm'.trans (mul_le_mul_of_nonneg_left hterm' hC₀.le)
    have hgoodposR : 0 < ((Good u).card : ℝ) := by
      change 0 < ((goodPrimes A B P u).card : ℝ)
      exact_mod_cast hgoodpos
    have hsum_le : (∑ q ∈ (Good u).attach, e m u q) ≤
        ((Good u).card : ℝ) * (C₀ * (12 * (P : ℝ) * T ^ (K + ε / 2))) := by
      have hsum_div : (∑ q ∈ (Good u).attach, e m u q) / ((Good u).card : ℝ) ≤
          C₀ * (12 * (P : ℝ) * T ^ (K + ε / 2)) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hnorm''
      calc (∑ q ∈ (Good u).attach, e m u q)
          ≤ (C₀ * (12 * (P : ℝ) * T ^ (K + ε / 2))) * ((Good u).card : ℝ) :=
            (div_le_iff₀ hgoodposR).mp hsum_div
        _ = ((Good u).card : ℝ) *
            (C₀ * (12 * (P : ℝ) * T ^ (K + ε / 2))) := by ring
    have hnonneg : ∀ q ∈ (Good u).attach, 0 ≤ e m u q := by
      intro q _
      simp only [e]
      positivity
    have hmarkov := markov_card_filter_mul_le_sum ((Good u).attach) (fun q => e m u q)
      hnonneg t
    have hfilter : (((Good u).attach.filter (fun q => t ≤ e m u q)).card : ℝ) * t ≤
        ((Good u).card : ℝ) * (C₀ * (12 * (P : ℝ) * T ^ (K + ε / 2))) :=
      hmarkov.trans hsum_le
    have hTadd : T ^ (-(L + 3 * ε / 8)) * T ^ (b - ε / 8) = T ^ (K + ε / 2) := by
      rw [← Real.rpow_add hTpos]
      congr 1
      rw [hb]
      ring
    have hratio : 12 * (P : ℝ) * T ^ (K + ε / 2) =
        (12 * C₀ * T ^ (-(L + 3 * ε / 8))) * t * C₀⁻¹ := by
      rw [ht]
      calc 12 * (P : ℝ) * T ^ (K + ε / 2)
          = 12 * (P : ℝ) * (T ^ (-(L + 3 * ε / 8)) * T ^ (b - ε / 8)) := by
              rw [hTadd]
        _ = (12 * C₀ * T ^ (-(L + 3 * ε / 8))) *
              ((P : ℝ) * T ^ (b - ε / 8)) * C₀⁻¹ := by
              field_simp [hC₀.ne']
    have hfilter' : (((Good u).attach.filter (fun q => t ≤ e m u q)).card : ℝ) * t ≤
        ((Good u).card : ℝ) *
          ((12 * C₀ * T ^ (-(L + 3 * ε / 8))) * t) := by
      calc _ ≤ ((Good u).card : ℝ) * (C₀ * (12 * (P : ℝ) * T ^ (K + ε / 2))) := hfilter
        _ = ((Good u).card : ℝ) *
            ((12 * C₀ * T ^ (-(L + 3 * ε / 8))) * t) := by
              rw [hratio]
              field_simp [hC₀.ne']
    have hfilter_bound : (((Good u).attach.filter (fun q => t ≤ e m u q)).card : ℝ) ≤
        ((Good u).card : ℝ) * (12 * C₀ * T ^ (-(L + 3 * ε / 8))) := by
      exact le_of_mul_le_mul_right (by simpa [mul_assoc] using hfilter') htpos
    have hFib : ((Fib m u).card : ℝ) ≤
        (((Good u).attach.filter (fun q => t ≤ e m u q)).card : ℝ) := by
      dsimp [Fib]
      exact_mod_cast Finset.card_image_le
    exact hFib.trans hfilter_bound
  have hinner : ∀ m ∈ Finset.Icc 2 M,
      (((Finset.Icc 1 U).biUnion (fun u => Fib m u)).card : ℝ) ≤
        (U : ℝ) * (((M3Final.dyadicBlock P).card : ℝ) *
          (12 * C₀ * T ^ (-(L + 3 * ε / 8)))) := by
    intro m hm
    have hstep : (((Finset.Icc 1 U).biUnion (fun u => Fib m u)).card : ℝ) ≤
        ((Finset.Icc 1 U).card : ℝ) *
          (((M3Final.dyadicBlock P).card : ℝ) *
            (12 * C₀ * T ^ (-(L + 3 * ε / 8)))) := by
      apply M4Size.card_biUnion_le_mul (Finset.Icc 1 U) (fun u => Fib m u)
      · positivity
      intro u hu
      have h1 := hfib m hm u hu
      have hgoodle : ((Good u).card : ℝ) ≤ ((M3Final.dyadicBlock P).card : ℝ) := by
        have hsub : Good u ⊆ M3Final.dyadicBlock P := by
          intro p hp
          have hp' : p ∈ goodPrimes A B P u := by simpa [Good] using hp
          simpa [goodPrimes] using (Finset.filter_subset _ _ hp')
        exact_mod_cast Finset.card_le_card hsub
      exact h1.trans (mul_le_mul_of_nonneg_right hgoodle (by positivity))
    have hcardU : ((Finset.Icc 1 U).card : ℝ) ≤ (U : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : U + 1 - 1 ≤ U)
    exact hstep.trans (mul_le_mul_of_nonneg_right hcardU (by positivity))
  have hUallcard : (Uall.card : ℝ) ≤
      (M : ℝ) * (U : ℝ) * ((M3Final.dyadicBlock P).card : ℝ) *
        (12 * C₀ * T ^ (-(L + 3 * ε / 8))) := by
    have h := M4Size.card_biUnion_le_mul (Finset.Icc 2 M)
      (fun m => (Finset.Icc 1 U).biUnion (fun u => Fib m u)) (by positivity) hinner
    have hcardM : ((Finset.Icc 2 M).card : ℝ) ≤ (M : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : M + 1 - 2 ≤ M)
    calc (Uall.card : ℝ)
        ≤ ((Finset.Icc 2 M).card : ℝ) *
            ((U : ℝ) * (((M3Final.dyadicBlock P).card : ℝ) *
              (12 * C₀ * T ^ (-(L + 3 * ε / 8))))) := h
      _ ≤ (M : ℝ) *
            ((U : ℝ) * (((M3Final.dyadicBlock P).card : ℝ) *
              (12 * C₀ * T ^ (-(L + 3 * ε / 8))))) := by
          apply mul_le_mul_of_nonneg_right hcardM
          positivity
      _ = (M : ℝ) * (U : ℝ) * ((M3Final.dyadicBlock P).card : ℝ) *
            (12 * C₀ * T ^ (-(L + 3 * ε / 8))) := by ring
  have hsub : M4Size.dyadicBadFinset (energyBadSet A B K L 1 (L + K + ε)) k ⊆ Uall := by
    intro p hp
    rw [M4Size.dyadicBadFinset, Finset.mem_filter] at hp
    obtain ⟨hpblk, hpBad⟩ := hp
    have hpblk' : p ∈ blk := by
      rw [hblk, hkP]
      exact hpblk
    rw [mem_energyBadSet] at hpBad
    obtain ⟨hpFact, m, u, hm2, hmKbad, hu1, huLbad, henergy⟩ := hpBad
    obtain ⟨hPp, hp2P, _hpprime, _hpne2⟩ := M3Final.mem_dyadicBlock.mp hpblk'
    have hgood : M4Core.IsGoodPrime A B p :=
      M4Size.isGoodPrime_of_mem_dyadicBlock_of_large hΔ hdisc (by omega : 3 < P) hpblk'
    have hlogp_le : Real.log (p : ℝ) ≤ T := by
      rw [hT, lT]
      apply Real.log_le_log (by exact_mod_cast (by omega : 0 < p))
      exact_mod_cast (le_of_lt hp2P)
    have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have huL : (u : ℝ) ≤ T ^ L :=
      huLbad.trans (Real.rpow_le_rpow hlogp_nonneg hlogp_le hL)
    set A0 : ℝ := Real.log (Real.log (p : ℝ)) with hA0
    have hAexp : Real.exp 1 ≤ A0 := by
      have hlogPle : Real.log (P : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log hPpos (by exact_mod_cast hPp)
      have hlogPpos : 0 < Real.log (P : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < P))
      have hloglogPle : Real.log (Real.log (P : ℝ)) ≤ Real.log (Real.log (p : ℝ)) :=
        Real.log_le_log hlogPpos hlogPle
      exact hPexp.trans hloglogPle
    have hA1 : 1 < A0 := by
      have hexp1 : (1 : ℝ) < Real.exp 1 := by
        nlinarith [Real.add_one_le_exp (1 : ℝ)]
      exact lt_of_lt_of_le hexp1 hAexp
    have hAleL : A0 ≤ lL P := by
      have hlogp_pos : 0 < Real.log (p : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < p))
      have h := Real.log_le_log hlogp_pos hlogp_le
      simpa [A0, lL, T, hT] using h
    have hL1 : 1 < lL P := by
      have hexp1 : (1 : ℝ) < Real.exp 1 := by
        nlinarith [Real.add_one_le_exp (1 : ℝ)]
      exact lt_of_lt_of_le hexp1 hLexp
    have hrec : A0 / Real.log A0 ≤ lL P / lL3 P := by
      have h := log_div_self_le_of_le hA1 hL1 hAexp hLexp hAleL
      simpa [lL3] using h
    have hmKg : (m : ℝ) ≤ Kc * lL P / lL3 P := by
      have h1 : (m : ℝ) ≤ K * (A0 / Real.log A0) := by
        calc (m : ℝ) ≤ K * A0 / Real.log A0 := hmKbad
          _ = K * (A0 / Real.log A0) := by ring
      have h2 : K * (A0 / Real.log A0) ≤ K * (lL P / lL3 P) :=
        mul_le_mul_of_nonneg_left hrec hK.le
      have h3 : K * (lL P / lL3 P) ≤ Kc * lL P / lL3 P := by
        have hmul := mul_le_mul_of_nonneg_right hKKc (by positivity : 0 ≤ lL P / lL3 P)
        calc K * (lL P / lL3 P) ≤ Kc * (lL P / lL3 P) := hmul
          _ = Kc * lL P / lL3 P := by ring
      exact h1.trans (h2.trans h3)
    have hmKgL : (m : ℝ) ≤ Kc * lL P := by
      have hKLnonneg : 0 ≤ Kc * lL P := by positivity
      have hle : Kc * lL P / lL3 P ≤ Kc * lL P := by
        rw [div_le_iff₀ hL3pos]
        simpa using mul_le_mul_of_nonneg_left hL3ge1 hKLnonneg
      exact hmKg.trans hle
    obtain ⟨_hX8, _hX2L, hu2Xm, hXpP, _hT2, hXm1⟩ :=
      hcore m hm2 hmKgL u hu1 huL
    have hXmposR : (0 : ℝ) < (X_minus P m : ℝ) := by
      exact_mod_cast (by omega : 0 < X_minus P m)
    have hXmXp : X_minus P m ≤ X_plus P m := by
      unfold X_minus X_plus
      apply Nat.floor_mono
      apply Real.rpow_le_rpow (by positivity)
      · exact_mod_cast (by omega : P ≤ 2 * P)
      · positivity
    have hu_lt_p : u < p := by
      have hXm_lt_p : X_minus P m < p :=
        lt_of_le_of_lt hXmXp (lt_of_lt_of_le hXpP hPp)
      have hu2lt : (u : ℝ) ^ 2 < (p : ℝ) :=
        lt_of_le_of_lt hu2Xm (by exact_mod_cast hXm_lt_p)
      have hu1R : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
      have hule : (u : ℝ) ≤ (u : ℝ) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hu1R (by positivity : (0 : ℝ) ≤ (u : ℝ))
        simpa [pow_two, mul_comm] using hmul
      have hu_lt_pR : (u : ℝ) < (p : ℝ) := lt_of_le_of_lt hule hu2lt
      exact_mod_cast hu_lt_pR
    have hnotdvd : ¬ (p : ℤ) ∣ (u : ℤ) := by
      have hnat : ¬ p ∣ u := M4Size.nat_not_dvd_of_lt (by omega : 0 < u) hu_lt_p
      intro hd
      exact hnat (Int.ofNat_dvd.mp hd)
    have hpGood : p ∈ Good u := by
      change p ∈ goodPrimes A B P u
      exact mem_goodPrimes.mpr ⟨hpblk', hgood, hnotdvd⟩
    have hmM : m ≤ M := by
      rw [hM]
      exact Nat.le_floor hmKg
    have huU : u ≤ U := by
      rw [hU]
      exact Nat.le_floor huL
    have ht_le : t ≤ 1 * (p : ℝ) * (Real.log (p : ℝ)) ^ (L + K + ε) := by
      have hbase : 0 ≤ Real.log (P : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P))
      have h1 : T ^ (L + K + ε - ε / 8) ≤
          (Real.log (P : ℝ)) ^ (L + K + ε) := by
        simpa [T] using hlower
      have hlogPle : Real.log (P : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log hPpos (by exact_mod_cast hPp)
      have hbnonneg : 0 ≤ (L + K + ε) := by positivity
      have h2 : (Real.log (P : ℝ)) ^ (L + K + ε) ≤
          (Real.log (p : ℝ)) ^ (L + K + ε) :=
        Real.rpow_le_rpow hbase hlogPle hbnonneg
      have hPpR : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast hPp
      calc t = (P : ℝ) * T ^ (b - ε / 8) := by rw [ht, hb]
        _ ≤ (P : ℝ) * (Real.log (P : ℝ)) ^ (L + K + ε) :=
            mul_le_mul_of_nonneg_left h1 hPpos.le
        _ ≤ (P : ℝ) * (Real.log (p : ℝ)) ^ (L + K + ε) :=
            mul_le_mul_of_nonneg_left h2 hPpos.le
        _ ≤ (p : ℝ) * (Real.log (p : ℝ)) ^ (L + K + ε) :=
            mul_le_mul_of_nonneg_right hPpR
              (Real.rpow_nonneg hlogp_nonneg _)
        _ = 1 * (p : ℝ) * (Real.log (p : ℝ)) ^ (L + K + ε) := by ring
    have henergy_mono :
        (additiveEnergy (dilatedIntervalPoints A B p u
          (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))) m : ℝ) ≤ e m u ⟨p, hpGood⟩ := by
      have hsubset : dilatedIntervalPoints A B p u
          (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))) ⊆
          dilatedIntervalPoints A B p u (X_plus P m) := by
        simpa [dilatedIntervalPoints] using
          M4Core.intervalPoints_mono p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)
            (M4Size.Xp_le_X_plus (le_of_lt hp2P))
      have h := additiveEnergy_mono hsubset m
      simpa [e] using (show
        (additiveEnergy (dilatedIntervalPoints A B p u
          (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))) m : ℝ) ≤
        (additiveEnergy (dilatedIntervalPoints A B p u (X_plus P m)) m : ℝ) by
          exact_mod_cast h)
    have hcond : t ≤ e m u ⟨p, hpGood⟩ := by
      have h1 : t < (additiveEnergy (dilatedIntervalPoints A B p u
          (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))) m : ℝ) := by
        exact lt_of_le_of_lt ht_le henergy
      exact h1.le.trans henergy_mono
    have hpFib : p ∈ Fib m u := by
      dsimp [Fib]
      rw [Finset.mem_image]
      refine ⟨⟨p, hpGood⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_attach _ _, hcond⟩
    dsimp [Uall]
    exact Finset.mem_biUnion.mpr
      ⟨m, Finset.mem_Icc.mpr ⟨hm2, hmM⟩,
        Finset.mem_biUnion.mpr
          ⟨u, Finset.mem_Icc.mpr ⟨hu1, huU⟩, hpFib⟩⟩
  have hcardbad : ((M4Size.dyadicBadFinset
      (energyBadSet A B K L 1 (L + K + ε)) k).card : ℝ) ≤ (Uall.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcardbad.trans hUallcard

/-- A floor of a sufficiently large `m`-th root still has a large `m`-th power. -/
private lemma floor_rpow_pow_ge_half {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 2 ≤ m)
    (hx : 2 * (m : ℝ) ≤ a ^ (1 / (m : ℝ))) :
    (1 / 2) * a ≤ (Nat.floor (a ^ (1 / (m : ℝ))) : ℝ) ^ m := by
  set x : ℝ := a ^ (1 / (m : ℝ)) with hxdef
  have hmpos : (0 : ℝ) < m := by positivity
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hx2m : 2 * (m : ℝ) ≤ x := hx
  have hfloor : x - 1 ≤ (Nat.floor x : ℝ) := (Nat.sub_one_lt_floor x).le
  have hcoef : (1 : ℝ) - 1 / (2 * (m : ℝ)) ≤ 1 - 1 / x := by
    have hrec : 1 / x ≤ 1 / (2 * (m : ℝ)) := by
      exact one_div_le_one_div_of_le (by positivity) hx2m
    linarith
  have hstep : x * (1 - 1 / (2 * (m : ℝ))) ≤ x - 1 := by
    have hxover : 1 ≤ x * (1 / (2 * (m : ℝ))) := by
      rw [← div_eq_mul_one_div]
      exact (one_le_div (by positivity)).mpr hx2m
    nlinarith
  have hcoefnonneg : (0 : ℝ) ≤ 1 - 1 / (2 * (m : ℝ)) := by
    have : 1 / (2 * (m : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    linarith
  have hleftnonneg : (0 : ℝ) ≤ x * (1 - 1 / (2 * (m : ℝ))) :=
    mul_nonneg hxpos.le hcoefnonneg
  have hpowmono : (x * (1 - 1 / (2 * (m : ℝ)))) ^ m ≤ (Nat.floor x : ℝ) ^ m :=
    pow_le_pow_left₀ hleftnonneg (hstep.trans hfloor) m
  have hxpow : x ^ m = a := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul ha]
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    field_simp
    exact Real.rpow_one a
  have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (m : ℝ))) ^ m := by
    have hge : (-1 : ℝ) ≤ 1 - 1 / (2 * (m : ℝ)) := by
      have : 1 / (2 * (m : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hm2R : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      linarith
    have hb := one_add_mul_sub_le_pow hge m
    have hsimpl : 1 + (m : ℝ) * ((1 - 1 / (2 * (m : ℝ))) - 1) = 1 / 2 := by
      field_simp
      ring
    rw [hsimpl] at hb
    exact hb
  calc (1 / 2) * a = (1 / 2) * (x ^ m) := by rw [hxpow]
    _ = x ^ m * (1 / 2) := by ring
    _ ≤ x ^ m * (1 - 1 / (2 * (m : ℝ))) ^ m :=
        mul_le_mul_of_nonneg_left hbern (pow_nonneg hxpos.le m)
    _ = (x * (1 - 1 / (2 * (m : ℝ)))) ^ m := by rw [mul_pow]
    _ ≤ (Nat.floor x : ℝ) ^ m := hpowmono

/-- If `m δ ≤ 1/4`, then `(1 - δ)^m ≥ 3/4`. -/
private lemma pow_one_sub_ge_three_quarters {δ : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hδ : (m : ℝ) * δ ≤ 1 / 4) :
    (3 / 4 : ℝ) ≤ (1 - δ) ^ m := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hδle : δ ≤ 1 / 4 := by
    have hpos : (0 : ℝ) < (m : ℝ) := by positivity
    nlinarith [hδ, hmR]
  have hge : (-1 : ℝ) ≤ 1 - δ := by linarith
  have hb := one_add_mul_sub_le_pow hge m
  have hsimpl : 1 + (m : ℝ) * ((1 - δ) - 1) = 1 - (m : ℝ) * δ := by ring
  rw [hsimpl] at hb
  linarith

/-- Eventually `(log p)^2` dominates a constant times `log log p`. -/
private lemma eventually_log_sq_ge_const_mul_log_log (C : ℝ) (hC : 0 < C) :
    ∀ᶠ p : ℕ in Filter.atTop,
      4 * C * Real.log (Real.log (p : ℝ)) ≤ (Real.log (p : ℝ)) ^ 2 := by
  have hlittle := (isLittleO_log_rpow_atTop (r := 2) (by norm_num)).bound
    (show (0 : ℝ) < 1 / (4 * C) by positivity)
  have hbound : ∀ᶠ y : ℝ in Filter.atTop,
      Real.log y ≤ (1 / (4 * C)) * y ^ 2 := by
    filter_upwards [hlittle, Filter.eventually_ge_atTop (1 : ℝ)] with y hy hy1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hy1)] at hy
    have habs : |y ^ (2 : ℝ)| = y ^ (2 : ℝ) := by
      apply abs_of_nonneg
      exact Real.rpow_nonneg (by positivity) _
    calc Real.log y ≤ (1 / (4 * C)) * |y ^ (2 : ℝ)| := hy
      _ = (1 / (4 * C)) * y ^ (2 : ℝ) := by rw [habs]
      _ = (1 / (4 * C)) * y ^ 2 := by rw [Real.rpow_two]
  have hcomp := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually hbound
  filter_upwards [hcomp] with p hp
  have hp' : Real.log (Real.log (p : ℝ)) ≤ (1 / (4 * C)) * (Real.log (p : ℝ)) ^ 2 := by
    simpa [Function.comp] using hp
  have hC4 : 0 < 4 * C := by positivity
  have hp'' : (4 * C) * Real.log (Real.log (p : ℝ)) ≤
      (4 * C) * ((1 / (4 * C)) * (Real.log (p : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left hp' hC4.le
  have hcancel : (4 * C) * ((1 / (4 * C)) * (Real.log (p : ℝ)) ^ 2) =
      (Real.log (p : ℝ)) ^ 2 := by
    field_simp
  nlinarith

set_option maxHeartbeats 3000000 in

/-- Per-block cardinality estimate for the extra-range energy-bad set. -/
lemma extra_energy_bad_card_le
    {A B : ℤ} {K Kc ε C_size C₀ : ℝ}
    (hKc : 0 < Kc) (hKcK : K + 1 ≤ Kc) (hKpos : 0 < K) (hε : 0 < ε) (hC₀ : 0 < C₀)
    {P : ℕ} (hP : 400000 ≤ P) (hT1 : 1 ≤ lT P) (hLK : K ≤ Real.log (Real.log (P : ℝ)))
    (hcoreX : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ Kc * lL P →
        X_plus P m < P ∧ 1 ≤ X_minus P m)
    (hgoodpos : 0 < ((goodPrimes A B P 1).card : ℝ))
    (hraw : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ Kc * lL P →
        (1 / ((goodPrimes A B P 1).card : ℝ)) *
          ∑ q ∈ (goodPrimes A B P 1).attach,
            (letI : Fact q.1.Prime :=
               ⟨(M3Final.mem_dyadicBlock.mp (mem_goodPrimes.mp q.2).1).2.2.1⟩
             (additiveEnergy (dilatedIntervalPoints A B q.1 1 (X_plus P m)) (m + 1) : ℝ) /
              (X_minus P m : ℝ) ^ (2 * (m + 1))) ≤
          ((1 / 2) ^ (2 + ε) * (16 : ℝ) ^ (m + 1) * (lT P) ^ (1 + ε) / (P : ℝ)) *
            (C₀ * (4097 * ((m : ℝ) + 1) * (lT P) ^ (-(ε / 2)))))
    (hloglog : ∀ p ∈ M3Final.dyadicBlock P, Real.log (Real.log (p : ℝ)) ≤ Real.log (Real.log (P : ℝ)) + 1) :
    (((M3Final.dyadicBlock P).filter
        (fun p => p ∈ extraEnergyBadSet A B K 1 ε)).card : ℝ) ≤
      (((M3Final.dyadicBlock P).filter
        (fun p => p ∈ M4Size.sizeBadSet A B K 0 C_size)).card : ℝ) +
      ((M3Final.dyadicBlock P).card : ℝ) *
        (32768 * C₀ * (((Nat.floor (Kc * lL P) : ℝ) + 1) ^ 2)) *
          (lT P) ^ (-(ε / 2)) := by
  classical
  set T : ℝ := lT P with hT
  set blk : Finset ℕ := M3Final.dyadicBlock P with hblk
  set M : ℕ := Nat.floor (Kc * lL P) with hM
  set t : ℕ → ℝ := fun m => (1 / 2) ^ (2 + ε) * (16 : ℝ) ^ (m + 1) * T ^ (1 + ε) / (P : ℝ) with ht
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hLpos : 0 < Real.log (Real.log (P : ℝ)) := lt_of_lt_of_le hKpos hLK
  have hPpos : (0 : ℝ) < (P : ℝ) := by positivity
  have htpos : ∀ m : ℕ, 0 < t m := by
    intro m
    rw [ht]
    exact div_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hTpos _)) hPpos
  let Good : Finset ℕ := goodPrimes A B P 1
  have hGoodcard : (Good.card : ℝ) = ((goodPrimes A B P 1).card : ℝ) := by rfl
  have hGoodpos : (0 : ℝ) < (Good.card : ℝ) := by simpa [hGoodcard] using hgoodpos
  have good_subset : Good ⊆ blk := by
    intro p hp
    exact by simpa [Good, goodPrimes, blk, hblk] using (Finset.filter_subset _ _ hp)
  let e : ℕ → ↥Good → ℝ := fun m q =>
    letI : Fact q.1.Prime :=
      ⟨(M3Final.mem_dyadicBlock.mp (mem_goodPrimes.mp (show q.1 ∈ goodPrimes A B P 1 from q.2)).1).2.2.1⟩
    (additiveEnergy (dilatedIntervalPoints A B q.1 1 (X_plus P m)) (m + 1) : ℝ)
  let f : ℕ → ↥Good → ℝ := fun m q =>
    e m q / (X_minus P m : ℝ) ^ (2 * (m + 1))
  let Fib : ℕ → Finset ℕ := fun m =>
    (Good.attach.filter (fun q => t m ≤ f m q)).image Subtype.val
  let Uall : Finset ℕ := (Finset.Icc 2 M).biUnion Fib
  have hfib : ∀ m ∈ Finset.Icc 2 M,
      ((Fib m).card : ℝ) ≤
        ((Good.card : ℝ) * (8192 * C₀ * ((m : ℝ) + 1)) * T ^ (-(ε / 2))) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨hm2, hmM⟩ := hm
    have hmKc : (m : ℝ) ≤ Kc * lL P := by
      have h1 : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
      have h2 : (M : ℝ) ≤ Kc * lL P := by
        rw [hM]
        exact Nat.floor_le (mul_nonneg hKc.le (Real.log_nonneg hT1))
      exact h1.trans h2
    have hmX : 1 ≤ X_minus P m := (hcoreX m hm2 hmKc).2
    have hXmpos : (0 : ℝ) < (X_minus P m : ℝ) := by exact_mod_cast (by omega : 0 < X_minus P m)
    have hrawm := hraw m hm2 hmKc
    have hrawm' : (1 / (Good.card : ℝ)) * ∑ q ∈ Good.attach, f m q ≤
        t m * (C₀ * (4097 * ((m : ℝ) + 1) * T ^ (-(ε / 2)))) := by
      simpa [Good, e, f, t, ht] using hrawm
    have hsum_div : (∑ q ∈ Good.attach, f m q) / (Good.card : ℝ) ≤
        t m * (C₀ * (4097 * ((m : ℝ) + 1) * T ^ (-(ε / 2)))) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hrawm'
    have hsum_le : (∑ q ∈ Good.attach, f m q) ≤
        (t m * (C₀ * (4097 * ((m : ℝ) + 1) * T ^ (-(ε / 2))))) * (Good.card : ℝ) :=
      (div_le_iff₀ hGoodpos).mp hsum_div
    have hnonneg : ∀ q ∈ Good.attach, 0 ≤ f m q := by
      intro q _
      dsimp [f]
      exact div_nonneg (by dsimp [e]; positivity) (pow_pos hXmpos _).le
    have hmarkov := markov_card_filter_mul_le_sum Good.attach (fun q => f m q) hnonneg (t m)
    have hfilter : (((Good.attach.filter (fun q => t m ≤ f m q)).card : ℝ) * t m) ≤
        (t m * (C₀ * (4097 * ((m : ℝ) + 1) * T ^ (-(ε / 2))))) * (Good.card : ℝ) :=
      hmarkov.trans hsum_le
    have hfilter' : (((Good.attach.filter (fun q => t m ≤ f m q)).card : ℝ)) ≤
        (C₀ * (4097 * ((m : ℝ) + 1) * T ^ (-(ε / 2)))) * (Good.card : ℝ) := by
      exact le_of_mul_le_mul_right (by simpa [mul_assoc, mul_comm, mul_left_comm] using hfilter)
        (htpos m)
    have hFib : ((Fib m).card : ℝ) ≤
        (((Good.attach.filter (fun q => t m ≤ f m q)).card : ℝ)) := by
      dsimp [Fib]
      exact_mod_cast Finset.card_image_le
    have hdecay_nonneg : 0 ≤ T ^ (-(ε / 2)) := Real.rpow_nonneg hTpos.le _
    have hm1 : 0 ≤ (m : ℝ) + 1 := by positivity
    have hgoodnonneg : 0 ≤ (Good.card : ℝ) := hGoodpos.le
    calc ((Fib m).card : ℝ)
        ≤ (C₀ * (4097 * ((m : ℝ) + 1) * T ^ (-(ε / 2)))) * (Good.card : ℝ) :=
          hFib.trans hfilter'
      _ ≤ ((Good.card : ℝ) * (8192 * C₀ * ((m : ℝ) + 1)) * T ^ (-(ε / 2))) := by
          have hbridge : C₀ * (4097 * ((m : ℝ) + 1) * T ^ (-(ε / 2))) ≤
              8192 * C₀ * ((m : ℝ) + 1) * T ^ (-(ε / 2)) := by
            have hC : 0 ≤ C₀ * ((m : ℝ) + 1) * T ^ (-(ε / 2)) := by positivity
            nlinarith
          nlinarith [hbridge, hgoodnonneg]
  have hUallcard : (Uall.card : ℝ) ≤
      (M : ℝ) * ((Good.card : ℝ) * (8192 * C₀ * ((M : ℝ) + 1)) * T ^ (-(ε / 2))) := by
    dsimp [Uall]
    have hstep : (((Finset.Icc 2 M).biUnion Fib).card : ℝ) ≤
        ∑ m ∈ Finset.Icc 2 M, ((Fib m).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum : (∑ m ∈ Finset.Icc 2 M, (Fib m).card : ℝ) ≤
        ∑ _m ∈ Finset.Icc 2 M,
          ((Good.card : ℝ) * (8192 * C₀ * ((M : ℝ) + 1)) * T ^ (-(ε / 2))) := by
      apply Finset.sum_le_sum
      intro m hm
      have h1 := hfib m hm
      have hmM : (m : ℝ) ≤ (M : ℝ) := by
        rw [Finset.mem_Icc] at hm
        exact_mod_cast hm.2
      exact h1.trans (by gcongr)
    have hcard : ((Finset.Icc 2 M).card : ℝ) ≤ (M : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : M + 1 - 2 ≤ M)
    calc (((Finset.Icc 2 M).biUnion Fib).card : ℝ)
        ≤ ∑ m ∈ Finset.Icc 2 M, ((Fib m).card : ℝ) := hstep
      _ ≤ ∑ _m ∈ Finset.Icc 2 M,
            ((Good.card : ℝ) * (8192 * C₀ * ((M : ℝ) + 1)) * T ^ (-(ε / 2))) := hsum
      _ = ((Finset.Icc 2 M).card : ℝ) *
            ((Good.card : ℝ) * (8192 * C₀ * ((M : ℝ) + 1)) * T ^ (-(ε / 2))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * ((Good.card : ℝ) * (8192 * C₀ * ((M : ℝ) + 1)) * T ^ (-(ε / 2))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  have hbad_sub : ((M3Final.dyadicBlock P).filter
        (fun p => p ∈ extraEnergyBadSet A B K 1 ε)) ⊆
      ((M3Final.dyadicBlock P).filter
        (fun p => p ∈ M4Size.sizeBadSet A B K 0 C_size)) ∪ Uall := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpblk, hpbad⟩ := hp
    by_cases hsize : p ∈ M4Size.sizeBadSet A B K 0 C_size
    · exact Finset.mem_union.mpr (Or.inl (by simp [hpblk, hsize]))
    · rw [Finset.mem_union]
      right
      rw [mem_extraEnergyBadSet] at hpbad
      obtain ⟨_hpFact, m, hm2, hmrange, henergy⟩ := hpbad
      have hpGood : IsGoodPrime A B p := by
        by_contra hng
        exact hsize ((M4Size.mem_sizeBadSet).mpr (Or.inl hng))
      have hpp : P ≤ p := (M3Final.mem_dyadicBlock.mp hpblk).1
      have hp2P : p < 2 * P := (M3Final.mem_dyadicBlock.mp hpblk).2.1
      have hp1 : 1 < p := by omega
      have hpGood1 : p ∈ goodPrimes A B P 1 := by
        rw [mem_goodPrimes]
        refine ⟨hpblk, hpGood, ?_⟩
        rw [Int.natCast_dvd_natCast]
        exact Nat.not_dvd_of_pos_of_lt (by norm_num) hp1
      have hPpR : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp
      have hpRpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hlogPp : Real.log (P : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log hPpos hPpR
      have hTlogP : (1 / 2) * T ≤ Real.log (p : ℝ) := by
        have hlogP : (1 / 2) * T ≤ Real.log (P : ℝ) := by
          have hPR : (400000 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
          have hlog : Real.log 2 ≤ Real.log (P : ℝ) :=
            Real.log_le_log (by norm_num) (by linarith)
          rw [hT, lT, Real.log_mul (by norm_num) (by positivity)]
          nlinarith
        exact hlogP.trans hlogPp
      have hlogrpow : ((1 / 2) * T) ^ (1 + ε) ≤ (Real.log (p : ℝ)) ^ (1 + ε) :=
        Real.rpow_le_rpow (by positivity) hTlogP (by positivity)
      have hinv' : (1 : ℝ) / (2 * (P : ℝ)) ≤ 1 / (p : ℝ) := by
        rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2 * (P : ℝ)) hpRpos]
        have hp2PR : (p : ℝ) < 2 * (P : ℝ) := by exact_mod_cast hp2P
        nlinarith
      have hpow2 : (1 / 2 : ℝ) ^ (2 + ε) = (1 / 2) ^ (1 + ε) * (1 / 2) := by
        rw [show (2 : ℝ) + ε = (1 + ε) + 1 by ring]
        rw [Real.rpow_add (by norm_num : (0:ℝ) < 1 / 2)]
        ring
      have hhalf : (1 / 2) ^ (2 + ε) * T ^ (1 + ε) / (P : ℝ) =
          ((1 / 2) * T) ^ (1 + ε) * (1 / (2 * (P : ℝ))) := by
        rw [hpow2, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1 / 2) hTpos.le]
        field_simp
      have hfactor : (1 / 2) ^ (2 + ε) * (16 : ℝ) ^ (m + 1) * T ^ (1 + ε) / (P : ℝ) ≤
          (16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε) / (p : ℝ) := by
        calc (1 / 2) ^ (2 + ε) * (16 : ℝ) ^ (m + 1) * T ^ (1 + ε) / (P : ℝ)
            = (16 : ℝ) ^ (m + 1) *
                ((1 / 2) ^ (2 + ε) * T ^ (1 + ε) / (P : ℝ)) := by ring
          _ = (16 : ℝ) ^ (m + 1) *
                (((1 / 2) * T) ^ (1 + ε) * (1 / (2 * (P : ℝ)))) := by
              rw [hhalf]
          _ ≤ (16 : ℝ) ^ (m + 1) *
                ((Real.log (p : ℝ)) ^ (1 + ε) * (1 / (p : ℝ))) := by
              gcongr
          _ = (16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε) / (p : ℝ) := by ring
      have hXpXm : X_minus P m ≤ Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) := by
        unfold X_minus
        apply Nat.floor_mono
        apply Real.rpow_le_rpow (by positivity)
        · exact hPpR
        · positivity
      have hXpXmR : (X_minus P m : ℝ) ≤ (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) := by
        exact_mod_cast hXpXm
      have hpowX : (X_minus P m : ℝ) ^ (2 * (m + 1)) ≤
          (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) ^ (2 * (m + 1)) :=
        pow_le_pow_left₀ (by positivity) hXpXmR _
      have hgeT : t m * (X_minus P m : ℝ) ^ (2 * (m + 1)) ≤
          (additiveEnergy (dilatedIntervalPoints A B p 1
            (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))) (m + 1) : ℝ) := by
        rw [ht]
        have hmul := mul_le_mul hfactor hpowX (by positivity) (by positivity)
        have hthr : (1 / 2) ^ (2 + ε) * (16 : ℝ) ^ (m + 1) * T ^ (1 + ε) / (P : ℝ) *
            (X_minus P m : ℝ) ^ (2 * (m + 1)) ≤
            (16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε) *
              (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) ^ (2 * (m + 1)) / (p : ℝ) := by
          calc _ ≤ ((16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε) / (p : ℝ)) *
                (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) ^ (2 * (m + 1)) := hmul
            _ = _ := by ring
        exact hthr.trans (by simpa using henergy.le)
      have hE_mono : (additiveEnergy (dilatedIntervalPoints A B p 1
            (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))) (m + 1) : ℝ) ≤ e m ⟨p, hpGood1⟩ := by
        letI : Fact p.Prime :=
          ⟨(M3Final.mem_dyadicBlock.mp (mem_goodPrimes.mp hpGood1).1).2.2.1⟩
        change (additiveEnergy (dilatedIntervalPoints A B p 1
            (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))) (m + 1) : ℝ) ≤
          (additiveEnergy (dilatedIntervalPoints A B p 1 (X_plus P m)) (m + 1) : ℝ)
        have hsubset : dilatedIntervalPoints A B p 1
            (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))) ⊆
            dilatedIntervalPoints A B p 1 (X_plus P m) := by
          rw [dilatedIntervalPoints, dilatedIntervalPoints]
          exact M4Core.intervalPoints_mono p (A * (1 : ℤ) ^ 4) (B * (1 : ℤ) ^ 6)
            (M4Size.Xp_le_X_plus (le_of_lt hp2P))
        have h := additiveEnergy_mono hsubset (m + 1)
        exact_mod_cast h
      have hXmpos : (0 : ℝ) < (X_minus P m : ℝ) :=
        by exact_mod_cast (M4Size.X_minus_pos (by omega : 1 ≤ P) (by omega : 1 ≤ m))
      have hfge : t m ≤ f m ⟨p, hpGood1⟩ := by
        dsimp [f]
        rw [le_div_iff₀ (pow_pos hXmpos _)]
        exact hgeT.trans hE_mono
      have hmM : m ≤ M := by
        have hll := hloglog p hpblk
        have hmKg : (m : ℝ) ≤ Kc * lL P := by
          have hKl : K * Real.log (Real.log (p : ℝ)) ≤
              K * (Real.log (Real.log (P : ℝ)) + 1) :=
            mul_le_mul_of_nonneg_left hll (by positivity)
          have hKlLP : K * (Real.log (Real.log (P : ℝ)) + 1) ≤
              Kc * Real.log (Real.log (P : ℝ)) := by
            have hdiff : (1 : ℝ) ≤ Kc - K := by linarith
            have hprod : Real.log (Real.log (P : ℝ)) ≤
                (Kc - K) * Real.log (Real.log (P : ℝ)) := by
              nlinarith [mul_le_mul_of_nonneg_right hdiff hLpos.le]
            nlinarith
          have h1 : (m : ℝ) ≤ Kc * Real.log (Real.log (P : ℝ)) :=
            hmrange.trans (hKl.trans hKlLP)
          have hlogPpos : 0 < Real.log (P : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < P))
          have hLPmono : Real.log (Real.log (P : ℝ)) ≤
              Real.log (Real.log (2 * (P : ℝ))) :=
            Real.log_le_log hlogPpos
              (Real.log_le_log hPpos (by nlinarith [hP]))
          calc (m : ℝ) ≤ Kc * Real.log (Real.log (P : ℝ)) := h1
            _ ≤ Kc * Real.log (Real.log (2 * (P : ℝ))) :=
                mul_le_mul_of_nonneg_left hLPmono hKc.le
            _ = Kc * lL P := by rw [lL, lT]
        rw [hM]
        exact Nat.le_floor (by exact_mod_cast hmKg)
      dsimp [Uall]
      refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm2, hmM⟩, ?_⟩
      dsimp [Fib]
      rw [Finset.mem_image]
      refine ⟨⟨p, hpGood1⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_attach _ _, hfge⟩
  have hcard_le := Finset.card_le_card hbad_sub
  have hcard_union : ((((M3Final.dyadicBlock P).filter
        (fun p => p ∈ M4Size.sizeBadSet A B K 0 C_size)) ∪ Uall).card : ℝ) ≤
      (((M3Final.dyadicBlock P).filter
        (fun p => p ∈ M4Size.sizeBadSet A B K 0 C_size)).card : ℝ) + (Uall.card : ℝ) := by
    exact_mod_cast Finset.card_union_le _ _
  have hGood_le_blk : (Good.card : ℝ) ≤ (blk.card : ℝ) := by
    exact_mod_cast Finset.card_le_card good_subset
  have hUallcard' : (Uall.card : ℝ) ≤
      ((M : ℝ) * ((blk.card : ℝ) * (8192 * C₀ * ((M : ℝ) + 1)) * T ^ (-(ε / 2)))) := by
    exact hUallcard.trans (by
      have h : (Good.card : ℝ) ≤ (blk.card : ℝ) := hGood_le_blk
      gcongr)
  have hfinalM : (M : ℝ) * ((M : ℝ) + 1) ≤ 2 * (((M : ℝ) + 1) ^ 2) := by
    nlinarith [show (0:ℝ) ≤ (M:ℝ)+1 by positivity]
  calc (((M3Final.dyadicBlock P).filter
        (fun p => p ∈ extraEnergyBadSet A B K 1 ε)).card : ℝ)
      ≤ ((((M3Final.dyadicBlock P).filter
          (fun p => p ∈ M4Size.sizeBadSet A B K 0 C_size)) ∪ Uall).card : ℝ) := by
        exact_mod_cast hcard_le
    _ ≤ (((M3Final.dyadicBlock P).filter
          (fun p => p ∈ M4Size.sizeBadSet A B K 0 C_size)).card : ℝ) + (Uall.card : ℝ) := hcard_union
    _ ≤ (((M3Final.dyadicBlock P).filter
          (fun p => p ∈ M4Size.sizeBadSet A B K 0 C_size)).card : ℝ) +
        ((M : ℝ) * ((blk.card : ℝ) * (8192 * C₀ * ((M : ℝ) + 1)) * T ^ (-(ε / 2)))) := by
          gcongr
    _ ≤ (((M3Final.dyadicBlock P).filter
          (fun p => p ∈ M4Size.sizeBadSet A B K 0 C_size)).card : ℝ) +
        ((blk.card : ℝ) * (32768 * C₀) * (((M : ℝ) + 1) ^ 2) * T ^ (-(ε / 2))) := by
          have hterm : (M : ℝ) * ((blk.card : ℝ) * (8192 * C₀ * ((M : ℝ) + 1)) * T ^ (-(ε / 2))) ≤
              (blk.card : ℝ) * (32768 * C₀) * (((M : ℝ) + 1) ^ 2) * T ^ (-(ε / 2)) := by
            have hM1 : (0:ℝ) ≤ (M:ℝ)+1 := by positivity
            calc (M : ℝ) * ((blk.card : ℝ) * (8192 * C₀ * ((M : ℝ) + 1)) * T ^ (-(ε / 2)))
                = ((blk.card : ℝ) * (8192 * C₀) * T ^ (-(ε / 2))) *
                    ((M : ℝ) * ((M : ℝ) + 1)) := by ring
              _ ≤ ((blk.card : ℝ) * (8192 * C₀) * T ^ (-(ε / 2))) *
                    (2 * (((M : ℝ) + 1) ^ 2)) := by gcongr
              _ ≤ (blk.card : ℝ) * (32768 * C₀) * (((M : ℝ) + 1) ^ 2) * T ^ (-(ε / 2)) := by
                  have hnon : 0 ≤ (blk.card : ℝ) * (((M : ℝ) + 1) ^ 2) * T ^ (-(ε / 2)) := by positivity
                  nlinarith
          linarith
    _ = (((M3Final.dyadicBlock P).filter
          (fun p => p ∈ M4Size.sizeBadSet A B K 0 C_size)).card : ℝ) +
        ((M3Final.dyadicBlock P).card : ℝ) *
          (32768 * C₀ * (((Nat.floor (Kc * lL P) : ℝ) + 1) ^ 2)) *
            (lT P) ^ (-(ε / 2)) := by
          simp [blk, hM]
          ring

/-- The energy-bad primes have dyadic density zero. -/
private lemma energy_bad_fraction
    {A B : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {D_E : ℝ} (hD_E : 1 ≤ D_E)
    (hChar0 : ∀ (u m X : ℕ), 1 ≤ u → 2 ≤ m → 1 ≤ X → u ^ 2 ≤ X →
      ((EllipticCoverage.M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card : ℝ) ≤
        D_E ^ (2 * m) * (X : ℝ) ^ m *
          (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
            (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))))
    {K L ε : ℝ} (hK : 0 < K) (hK1 : 1 ≤ K) (hL : 0 ≤ L) (hε : 0 < ε) :
    Filter.Tendsto
      (fun k : ℕ =>
        (EllipticCoverage.M3DensityAssembly.blockBadCount
          (energyBadSet A B K L 1 (L + K + ε)) k : ℝ) /
        (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ))
      Filter.atTop (nhds 0) := by
  classical
  obtain ⟨C₀, D, hC₀, hD, P₀, hpropRaw⟩ :=
    EllipticCoverage.M4Energy.prop_dyadic_energy_of_charZero A B hΔ D_E hD_E hChar0
  have hprop : ∀ (P m u X : ℕ), P₀ ≤ P → 2 ≤ m → 1 ≤ u → 1 ≤ X → X < P → u ^ 2 ≤ X →
      0 < (goodPrimes A B P u).card ∧
      (1 / ((goodPrimes A B P u).card : ℝ)) *
        ∑ p ∈ (goodPrimes A B P u).attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (mem_goodPrimes.mp p.2).1).2.2.1⟩
           (M4Core.additiveEnergy (M4Core.dilatedIntervalPoints A B p.1 u X) m : ℝ)) ≤
        C₀ * ((X : ℝ) ^ m * D ^ (2 * m) *
          (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
            (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))) +
          (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
            Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
    intro P m u X hPP₀ hm hu hX hXP hu2X
    simpa [goodPrimes] using hpropRaw P m u X hPP₀ hm hu hX hXP hu2X
  have hpowTop : Filter.Tendsto (fun k : ℕ => 2 ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hk1Ev : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ k := Filter.eventually_ge_atTop 1
  have hPbigEv : ∀ᶠ k : ℕ in Filter.atTop, 400000 ≤ 2 ^ k :=
    hpowTop.eventually (Filter.eventually_ge_atTop 400000)
  have hcoreEv := hpowTop.eventually (M4Size.eventually_mesh_core K L hK hL)
  have hsmallEv := hpowTop.eventually
    (EllipticCoverage.M4Core.eventually_two_mul_pow_mul_X_minus_rpow_le_one K hK)
  have hmpowEv := hpowTop.eventually (eventually_m_pow_le K ε hK hε)
  have hmlogEv := hpowTop.eventually
    (eventually_mul_log_bound K (2 * Real.log D) (ε / 2) hK
      (mul_nonneg (by norm_num) (Real.log_nonneg hD)) (by positivity))
  have hlowerEv := hpowTop.eventually (eventually_log_rpow_lower K L ε hK hL hε)
  have hdiscEv : ∀ᶠ k : ℕ in Filter.atTop,
      (4 * A ^ 3 + 27 * B ^ 2).natAbs < 2 ^ k := by
    have h := hpowTop.eventually
      (Filter.eventually_ge_atTop ((4 * A ^ 3 + 27 * B ^ 2).natAbs + 1))
    filter_upwards [h] with k hk
    omega
  have hPP₀Ev : ∀ᶠ k : ℕ in Filter.atTop, P₀ ≤ 2 ^ k :=
    hpowTop.eventually (Filter.eventually_ge_atTop P₀)
  have hT1Ev : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ lT (2 ^ k) :=
    hpowTop.eventually lT_ge_one
  have hLposEv : ∀ᶠ k : ℕ in Filter.atTop, 0 < lL (2 ^ k) :=
    hpowTop.eventually lL_pos
  have hL3posEv : ∀ᶠ k : ℕ in Filter.atTop, 0 < lL3 (2 ^ k) :=
    hpowTop.eventually lL3_pos
  have hL3ge1Ev : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ lL3 (2 ^ k) :=
    hpowTop.eventually lL3_ge_one
  have hPexpEv : ∀ᶠ k : ℕ in Filter.atTop,
      Real.exp 1 ≤ Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) :=
    hpowTop.eventually eventually_log_log_ge_exp_one
  have hLexpEv : ∀ᶠ k : ℕ in Filter.atTop, Real.exp 1 ≤ lL (2 ^ k) :=
    hpowTop.eventually eventually_lL_ge_exp_one
  have hgridEv : ∀ᶠ k : ℕ in Filter.atTop,
      ∀ M U : ℕ,
        (M : ℝ) ≤ (K + ε / 4) * lL (2 ^ k) / lL3 (2 ^ k) + 1 →
        (U : ℝ) ≤ (lT (2 ^ k)) ^ L →
          (M : ℝ) * (U : ℝ) ≤ (lT (2 ^ k)) ^ (L + ε / 4) :=
    hpowTop.eventually (eventually_grid_size_le K L ε hK hε)
  have hle_ratio : ∀ᶠ k : ℕ in Filter.atTop,
      (EllipticCoverage.M3DensityAssembly.blockBadCount
          (energyBadSet A B K L 1 (L + K + ε)) k : ℝ) /
        (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ) ≤
        12 * C₀ * (lT (2 ^ k)) ^ (-(ε / 8)) := by
    filter_upwards [hk1Ev, hPbigEv, hcoreEv, hsmallEv, hmpowEv, hmlogEv,
      hlowerEv, hdiscEv, hPP₀Ev, hT1Ev, hLposEv, hL3posEv, hL3ge1Ev,
      hPexpEv, hLexpEv, hgridEv] with k hk1 hPbig hcore hsmall hmpow hmlog
        hlower hdisc hPP₀ hT1 hLpos hL3pos hL3ge1 hPexp hLexp hgrid
    let P : ℕ := 2 ^ k
    have hP : P = 2 ^ k := rfl
    have hbadle := energy_bad_card_le (A := A) (B := B) hΔ
      (K := K) (L := L) (ε := ε) (Kc := K) (C₀ := C₀) (D := D) (P₀ := P₀)
      hK hK1 le_rfl hL hε hK hC₀ hD hprop rfl hPbig hdisc hPP₀
      hT1 hLpos hL3pos hL3ge1 hPexp hLexp hcore.2 hsmall hmpow hmlog hlower
    have hblockpos : 0 < (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ) := by
      rw [M4Size.blockPrimeCount_eq_dyadicBlock_card k hk1]
      exact_mod_cast M3Final.dyadicBlock_card_pos (2 ^ k) hPbig
    have hcardle := M4Size.blockBadCount_le_dyadicBadFinset
      (energyBadSet A B K L 1 (L + K + ε)) k hk1
    have hstep1 :
        (EllipticCoverage.M3DensityAssembly.blockBadCount
            (energyBadSet A B K L 1 (L + K + ε)) k : ℝ) /
          (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ) ≤
          ((M4Size.dyadicBadFinset
            (energyBadSet A B K L 1 (L + K + ε)) k).card : ℝ) /
            (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcardle) hblockpos.le
    have hstep2 :
        ((M4Size.dyadicBadFinset
            (energyBadSet A B K L 1 (L + K + ε)) k).card : ℝ) /
          (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ) ≤
          (Nat.floor (K * lL P / lL3 P) : ℝ) *
            (Nat.floor ((lT P) ^ L) : ℝ) *
            (12 * C₀ * (lT P) ^ (-(L + 3 * ε / 8))) := by
      rw [M4Size.blockPrimeCount_eq_dyadicBlock_card k hk1,
        div_le_iff₀ (by
          exact_mod_cast M3Final.dyadicBlock_card_pos (2 ^ k) hPbig)]
      simpa [P, mul_assoc, mul_left_comm, mul_comm] using hbadle
    have hMfloor : (Nat.floor (K * lL P / lL3 P) : ℝ) ≤
        (K + ε / 4) * lL P / lL3 P + 1 := by
      have hle : (Nat.floor (K * lL P / lL3 P) : ℝ) ≤ K * lL P / lL3 P :=
        Nat.floor_le (by positivity)
      have hεnonneg : 0 ≤ ε / 4 := by positivity
      have hle2 : K * lL P / lL3 P ≤ (K + ε / 4) * lL P / lL3 P := by
        apply div_le_div_of_nonneg_right _ hL3pos.le
        nlinarith [hεnonneg, hLpos.le]
      linarith
    have hUfloor : (Nat.floor ((lT P) ^ L) : ℝ) ≤ (lT P) ^ L :=
      Nat.floor_le (by positivity)
    have hMU := hgrid (Nat.floor (K * lL P / lL3 P))
      (Nat.floor ((lT P) ^ L)) hMfloor hUfloor
    have hTpos : 0 < lT P := lt_of_lt_of_le zero_lt_one hT1
    have hcomb : (lT P) ^ (L + ε / 4) * (lT P) ^ (-(L + 3 * ε / 8)) =
        (lT P) ^ (-(ε / 8)) := by
      rw [← Real.rpow_add hTpos]
      congr 1
      ring
    have hconst : 0 ≤ 12 * C₀ := by positivity
    calc (EllipticCoverage.M3DensityAssembly.blockBadCount
          (energyBadSet A B K L 1 (L + K + ε)) k : ℝ) /
        (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ)
        ≤ ((M4Size.dyadicBadFinset
            (energyBadSet A B K L 1 (L + K + ε)) k).card : ℝ) /
            (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ) := hstep1
      _ ≤ (Nat.floor (K * lL P / lL3 P) : ℝ) *
            (Nat.floor ((lT P) ^ L) : ℝ) *
            (12 * C₀ * (lT P) ^ (-(L + 3 * ε / 8))) := hstep2
      _ = ((Nat.floor (K * lL P / lL3 P) : ℝ) *
            (Nat.floor ((lT P) ^ L) : ℝ)) *
            (12 * C₀ * (lT P) ^ (-(L + 3 * ε / 8))) := by ring
      _ ≤ ((lT P) ^ (L + ε / 4)) *
            (12 * C₀ * (lT P) ^ (-(L + 3 * ε / 8))) := by
          apply mul_le_mul_of_nonneg_right hMU
          positivity
      _ = 12 * C₀ * (lT P) ^ (-(ε / 8)) := by
          rw [show (lT P) ^ (L + ε / 4) * (12 * C₀ * (lT P) ^ (-(L + 3 * ε / 8))) =
            12 * C₀ * ((lT P) ^ (L + ε / 4) * (lT P) ^ (-(L + 3 * ε / 8))) by ring,
            hcomb]
  have hnonneg : ∀ᶠ k : ℕ in Filter.atTop,
      0 ≤ (EllipticCoverage.M3DensityAssembly.blockBadCount
          (energyBadSet A B K L 1 (L + K + ε)) k : ℝ) /
        (EllipticCoverage.M3DensityAssembly.blockPrimeCount k : ℝ) := by
    filter_upwards with k
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlim : Filter.Tendsto (fun k : ℕ => 12 * C₀ * (lT (2 ^ k)) ^ (-(ε / 8)))
      Filter.atTop (nhds 0) := by
    have hbase : Filter.Tendsto (fun k : ℕ => lT (2 ^ k)) Filter.atTop Filter.atTop :=
      tendsto_lT.comp hpowTop
    have hneg := (tendsto_rpow_neg_atTop (show (0 : ℝ) < ε / 8 by positivity)).comp hbase
    simpa using hneg.const_mul (12 * C₀)
  exact squeeze_zero' hnonneg hle_ratio hlim

/-- **Theorem 1 (Paper `thm:main`).** -/
theorem theorem_main_of_charZero (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (D_E : ℝ) (hD_E : 1 ≤ D_E)
    (hChar0 : ∀ (u m X : ℕ), 1 ≤ u → 2 ≤ m → 1 ≤ X → u ^ 2 ≤ X →
      ((EllipticCoverage.M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card : ℝ) ≤
        D_E ^ (2 * m) * (X : ℝ) ^ m *
          (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
            (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))))
    (c L ε : ℝ) (hc : 0 < c) (hL : 0 ≤ L) (hε : 0 < ε) :
    let b : ℝ := L + max 1 c + ε
    ∃ S : Set ℕ, M3DensityAssembly.HasPrimeDensityOne S ∧
      ∃ C_size C_en C_cov : ℝ, 0 < C_size ∧ 0 < C_en ∧ 0 < C_cov ∧
      ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_hp : Fact p.Prime),
        M4Core.IsGoodPrime A B p ∧
        ∀ m u : ℕ, 2 ≤ m →
          (m : ℝ) ≤ c * Real.log (Real.log (p : ℝ)) / Real.log (Real.log (Real.log (p : ℝ))) →
          1 ≤ u → (u : ℝ) ≤ (Real.log (p : ℝ)) ^ L →
          let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
          let F := M4Core.dilatedIntervalPoints A B p u Xp
          |((F.card : ℝ) - (Xp : ℝ))| ≤ C_size * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 ∧
          (M4Core.additiveEnergy F m : ℝ) ≤ C_en * (p : ℝ) * (Real.log (p : ℝ)) ^ b ∧
          C_cov * (Real.log (p : ℝ)) ^ (-b) ≤
            ((Composition.mF F m).card : ℝ) /
              (Fintype.card (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point : ℝ) := by
  classical
  set K : ℝ := max 1 c with hKdef
  set b : ℝ := L + max 1 c + ε with hbdef
  have hK1 : 1 ≤ K := by rw [hKdef]; exact le_max_left _ _
  have hKpos : 0 < K := lt_of_lt_of_le hc (by rw [hKdef]; exact le_max_right 1 c)
  have hcK : c ≤ K := by rw [hKdef]; exact le_max_right _ _
  obtain ⟨C_size, hC_size, hfreq_size⟩ :=
    M4Size.dyadic_size_mesh_bad_fraction A B hΔ K L hKpos hL
  have hSsize : M3DensityAssembly.HasPrimeDensityOne
      (M4Size.sizeBadSet A B K L C_size)ᶜ :=
    EllipticCoverage.M3Final.density_one_from_dyadic_energy_unconditional _ hfreq_size
  have hbK : b = L + K + ε := by rw [hbdef, hKdef]
  have hfreq_en : Filter.Tendsto
      (fun k : ℕ =>
        (M3DensityAssembly.blockBadCount (energyBadSet A B K L 1 b) k : ℝ) /
          (M3DensityAssembly.blockPrimeCount k : ℝ))
      Filter.atTop (nhds 0) := by
    simpa only [hbK] using energy_bad_fraction (A := A) (B := B) hΔ hD_E hChar0
      (K := K) (L := L) (ε := ε) hKpos hK1 hL hε
  have hSen : M3DensityAssembly.HasPrimeDensityOne
      (energyBadSet A B K L 1 b)ᶜ :=
    EllipticCoverage.M3Final.density_one_from_dyadic_energy_unconditional _ hfreq_en
  let S : Set ℕ := (M4Size.sizeBadSet A B K L C_size)ᶜ ∩
    (energyBadSet A B K L 1 b)ᶜ
  have hS : M3DensityAssembly.HasPrimeDensityOne S :=
    M3DensityAssembly.hasPrimeDensityOne_inter hSsize hSen
  have htriple : Filter.Tendsto
      (fun p : ℕ => Real.log (Real.log (Real.log (p : ℝ)))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hloglogT : Filter.Tendsto
      (fun p : ℕ => Real.log (Real.log (p : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hbody : ∀ᶠ p : ℕ in Filter.atTop,
      p ∈ S → ∀ (hp : Fact p.Prime),
        M4Core.IsGoodPrime A B p ∧
        ∀ m u : ℕ, 2 ≤ m →
          (m : ℝ) ≤ c * Real.log (Real.log (p : ℝ)) / Real.log (Real.log (Real.log (p : ℝ))) →
          1 ≤ u → (u : ℝ) ≤ (Real.log (p : ℝ)) ^ L →
          let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
          let F := M4Core.dilatedIntervalPoints A B p u Xp
          |((F.card : ℝ) - (Xp : ℝ))| ≤ C_size * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 ∧
          (M4Core.additiveEnergy F m : ℝ) ≤ 1 * (p : ℝ) * (Real.log (p : ℝ)) ^ b ∧
          (9 / 128) * (Real.log (p : ℝ)) ^ (-b) ≤
            ((Composition.mF F m).card : ℝ) /
              (Fintype.card (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point : ℝ) := by
    have hp6Ev : ∀ᶠ p : ℕ in Filter.atTop, 6 ≤ p := Filter.eventually_ge_atTop 6
    have hlog3Ev : ∀ᶠ p : ℕ in Filter.atTop,
        1 ≤ Real.log (Real.log (Real.log (p : ℝ))) :=
      htriple.eventually (Filter.eventually_ge_atTop 1)
    have hloglogPosEv : ∀ᶠ p : ℕ in Filter.atTop,
        0 < Real.log (Real.log (p : ℝ)) :=
      hloglogT.eventually (Filter.eventually_gt_atTop 0)
    have hLgeCKEv : ∀ᶠ p : ℕ in Filter.atTop, 4 * C_size * K ≤ lL p :=
      tendsto_lL.eventually (Filter.eventually_ge_atTop (4 * C_size * K))
    have hLge2Kev : ∀ᶠ p : ℕ in Filter.atTop, 2 ≤ K * lL p := by
      have h2 : ∀ᶠ p : ℕ in Filter.atTop, 2 / K ≤ lL p :=
        tendsto_lL.eventually (Filter.eventually_ge_atTop (2 / K))
      filter_upwards [h2] with p hp
      calc (2 : ℝ) = K * (2 / K) := by field_simp [hKpos.ne']
        _ ≤ K * lL p := mul_le_mul_of_nonneg_left hp hKpos.le
    have hcoreEv := M4Core.eventually_const_mul_log_rpow_le_X_minus K (2 * K) 1 hKpos
      (by positivity : (0 : ℝ) ≤ 2 * K)
    have hcoreLEv := M4Core.eventually_const_mul_log_rpow_le_X_minus K 1 (max L 0) hKpos
      (by positivity : (0 : ℝ) ≤ 1)
    filter_upwards [hp6Ev, hlog3Ev, hloglogPosEv, hLgeCKEv, hLge2Kev, hcoreEv, hcoreLEv]
      with p hp6 hlog3ge1 hloglogpos hLgeCK hLge2K hcorep hcoreLp
    intro hpS hp
    have hp6R : (6 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp6
    have hpNotSize : p ∉ M4Size.sizeBadSet A B K L C_size := by
      have h := hpS
      simp only [S, Set.mem_inter_iff, Set.mem_compl_iff] at h
      exact h.1
    have hpNotEn : p ∉ energyBadSet A B K L 1 b := by
      have h := hpS
      simp only [S, Set.mem_inter_iff, Set.mem_compl_iff] at h
      exact h.2
    rw [M4Size.mem_sizeBadSet] at hpNotSize
    have hgood : M4Core.IsGoodPrime A B p := by
      by_contra hg
      exact hpNotSize (Or.inl hg)
    have hlog3pos : 0 < Real.log (Real.log (Real.log (p : ℝ))) :=
      lt_of_lt_of_le zero_lt_one hlog3ge1
    have hratioNonneg : 0 ≤
        Real.log (Real.log (p : ℝ)) / Real.log (Real.log (Real.log (p : ℝ))) :=
      div_nonneg hloglogpos.le hlog3pos.le
    have hratio_le_loglog : Real.log (Real.log (p : ℝ)) /
        Real.log (Real.log (Real.log (p : ℝ))) ≤
        Real.log (Real.log (p : ℝ)) := by
      rw [div_le_iff₀ hlog3pos]
      nlinarith [hloglogpos, hlog3ge1]
    have hm_size : ∀ (m : ℕ), 2 ≤ m →
        (m : ℝ) ≤ c * Real.log (Real.log (p : ℝ)) / Real.log (Real.log (Real.log (p : ℝ))) →
        (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) := by
      intro m hm hrange
      rw [mul_div_assoc] at hrange
      calc (m : ℝ) ≤ c * (Real.log (Real.log (p : ℝ)) /
            Real.log (Real.log (Real.log (p : ℝ)))) := hrange
        _ ≤ K * (Real.log (Real.log (p : ℝ)) /
            Real.log (Real.log (Real.log (p : ℝ)))) :=
            mul_le_mul_of_nonneg_right hcK hratioNonneg
        _ ≤ K * Real.log (Real.log (p : ℝ)) := by
            apply mul_le_mul_of_nonneg_left hratio_le_loglog hKpos.le
    have hm_energy : ∀ (m : ℕ),
        (m : ℝ) ≤ c * Real.log (Real.log (p : ℝ)) / Real.log (Real.log (Real.log (p : ℝ))) →
        (m : ℝ) ≤ K * (Real.log (Real.log (p : ℝ)) /
          Real.log (Real.log (Real.log (p : ℝ)))) := by
      intro m hrange
      rw [mul_div_assoc] at hrange
      exact hrange.trans (mul_le_mul_of_nonneg_right hcK hratioNonneg)
    have hloglog_le_lL : Real.log (Real.log (p : ℝ)) ≤ lL p := by
      unfold lL lT
      apply Real.log_le_log
      · exact Real.log_pos (by exact_mod_cast (by omega : 1 < p))
      · apply Real.log_le_log (by positivity)
        nlinarith
    have hpRpos0 : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlTpos : 0 < lT p := by
      unfold lT
      exact Real.log_pos (by nlinarith [hp6R])
    have hlLlT : lL p ≤ lT p := by
      unfold lL
      exact Real.log_le_self hlTpos.le
    have hlogp_ge_lL : lL p ≤ Real.log (p : ℝ) := by
      have hlog2p_le_p : lT p ≤ (p : ℝ) := by
        unfold lT
        have hsplit : Real.log (2 * (p : ℝ)) = Real.log 2 + Real.log (p : ℝ) := by
          rw [Real.log_mul (by norm_num) hpRpos0.ne']
        rw [hsplit]
        nlinarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos hpRpos0]
      unfold lL
      apply Real.log_le_log hlTpos
      exact hlog2p_le_p
    refine ⟨hgood, ?_⟩
    intro m u hm hrange hu huL
    have hmRpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_size' : (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) := hm_size m hm hrange
    have hm_energy' : (m : ℝ) ≤ K * (Real.log (Real.log (p : ℝ)) /
        Real.log (Real.log (Real.log (p : ℝ)))) := hm_energy m hrange
    have hmK : (m : ℝ) ≤ K * lL p := by
      calc (m : ℝ) ≤ K * (Real.log (Real.log (p : ℝ)) /
            Real.log (Real.log (Real.log (p : ℝ)))) := hm_energy'
        _ ≤ K * lL p := by
            apply mul_le_mul_of_nonneg_left ?_ hKpos.le
            exact hratio_le_loglog.trans hloglog_le_lL
    have hdev : |((M4Core.dilatedIntervalPoints A B p u
          (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))).card : ℝ) -
        (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ)| ≤
        C_size * (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) /
          (Real.log (p : ℝ)) ^ 2 := by
      by_contra hbad
      apply hpNotSize
      exact Or.inr ⟨hp, m, u, hm, hm_size', hu, huL, lt_of_not_ge hbad⟩
    rw [mem_energyBadSet] at hpNotEn
    have hm_energy'' : (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) /
        Real.log (Real.log (Real.log (p : ℝ))) := by
      rw [mul_div_assoc]
      exact hm_energy'
    have henergy : (M4Core.additiveEnergy (M4Core.dilatedIntervalPoints A B p u
          (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))) m : ℝ) ≤
        1 * (p : ℝ) * (Real.log (p : ℝ)) ^ b := by
      by_contra hbad
      apply hpNotEn
      exact ⟨hp, m, u, hm, hm_energy'', hu, huL, lt_of_not_ge hbad⟩
    set Xp : ℕ := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) with hXpdef
    set F : Finset (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point :=
      M4Core.dilatedIntervalPoints A B p u Xp with hFdef
    have hdev' : |((F.card : ℝ) - (Xp : ℝ))| ≤
        C_size * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
      simpa only [Xp, F] using hdev
    have henergy' : (M4Core.additiveEnergy F m : ℝ) ≤
        1 * (p : ℝ) * (Real.log (p : ℝ)) ^ b := by
      simpa only [Xp, F] using henergy
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Xp, F] using hdev
    · simpa only [Xp, F] using henergy
    · -- coverage
      have hpRpos : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
      have hBpos : 0 < (Real.log (p : ℝ)) ^ b := Real.rpow_pos_of_pos hlogp_pos b
      have hu_lt_p : u < p := by
        have huR : (u : ℝ) < (p : ℝ) := by
          have hlogp_le : Real.log (p : ℝ) ≤ Real.log (2 * (p : ℝ)) := by
            apply Real.log_le_log (by positivity)
            nlinarith
          have hlog2pos : 0 < Real.log (2 * (p : ℝ)) :=
            lt_of_lt_of_le hlogp_pos hlogp_le
          have hlogL_le : (Real.log (p : ℝ)) ^ L ≤
              (Real.log (2 * (p : ℝ))) ^ L :=
            Real.rpow_le_rpow hlogp_pos.le hlogp_le hL
          have hXle : (lT p) ^ L ≤ (X_minus p 2 : ℝ) := by
            simpa [lT, max_eq_left hL] using hcoreLp 2 le_rfl hLge2K
          have hX2le : (X_minus p 2 : ℝ) ≤ Real.sqrt (p : ℝ) := by
            unfold X_minus
            calc (Nat.floor ((p : ℝ) ^ (1 / (2 : ℝ))) : ℝ) ≤
                  (p : ℝ) ^ (1 / (2 : ℝ)) := Nat.floor_le (by positivity)
              _ = Real.sqrt (p : ℝ) := by
                  rw [Real.sqrt_eq_rpow]
          have hsqr_lt : Real.sqrt (p : ℝ) < (p : ℝ) := by
            rw [Real.sqrt_lt' hpRpos]
            nlinarith [hp6R]
          have hlt : (Real.log (p : ℝ)) ^ L < (p : ℝ) :=
            lt_of_le_of_lt (hlogL_le.trans (hXle.trans hX2le)) hsqr_lt
          exact lt_of_le_of_lt huL hlt
        exact_mod_cast huR
      have hup : ¬ (p : ℤ) ∣ (u : ℤ) := by
        rw [Int.natCast_dvd_natCast]
        exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < u) hu_lt_p
      have hscaled_good : M4Core.IsGoodPrime (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) p := by
        refine ⟨hgood.1, hgood.2.1, ?_⟩
        intro hdvd
        have hfac : 4 * (A * (u : ℤ) ^ 4) ^ 3 + 27 * (B * (u : ℤ) ^ 6) ^ 2 =
            (u : ℤ) ^ 12 * (4 * A ^ 3 + 27 * B ^ 2) := by ring
        rw [hfac] at hdvd
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hgood.1
        have hpu12 : ¬ (p : ℤ) ∣ (u : ℤ) ^ 12 := by
          intro h
          exact hup (hpZ.dvd_of_dvd_pow h)
        rcases hpZ.dvd_mul.mp hdvd with h1 | h2
        · exact hpu12 h1
        · exact hgood.2.2 h2
      have hEcUpper : (Fintype.card (M4Core.shortWeierstrassMod p
            (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point : ℝ) ≤ 2 * (p : ℝ) := by
        have hhasse := M4Core.hasse_card_point_bounds
          (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) p hscaled_good u hup
        have hsqrt_le : Real.sqrt (p : ℝ) ≤ ((p : ℝ) - 1) / 2 := by
          nlinarith [Real.sq_sqrt hpRpos.le, Real.sqrt_nonneg (p : ℝ),
            show (6 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp6]
        linarith [hhasse.2]
      have hEcpos : 0 < (Fintype.card (M4Core.shortWeierstrassMod p
            (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point : ℝ) := by
        have hhasse := M4Core.hasse_card_point_bounds
          (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) p hscaled_good u hup
        have hsqrt_le : Real.sqrt (p : ℝ) ≤ ((p : ℝ) - 1) / 2 := by
          nlinarith [Real.sq_sqrt hpRpos.le, Real.sqrt_nonneg (p : ℝ),
            show (6 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp6]
        linarith [hhasse.1]
      let δ : ℝ := C_size / (Real.log (p : ℝ)) ^ 2
      have hdevδ : |((F.card : ℝ) - (Xp : ℝ))| ≤ δ * (Xp : ℝ) := by
        have h := hdev'
        rw [show C_size * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 = δ * (Xp : ℝ) by
          simp only [δ]; ring] at h
        exact h
      have hXpNonneg : 0 ≤ (Xp : ℝ) := by positivity
      have hδnonneg : 0 ≤ δ := by positivity
      have hmδ : (m : ℝ) * δ ≤ 1 / 4 := by
        have hdenpos : 0 < (Real.log (p : ℝ)) ^ 2 := by positivity
        have hlLpos : 0 < lL p := by
          have h4 : 0 < 4 * C_size * K := by positivity
          exact h4.trans_le hLgeCK
        have hdenposL : 0 < (lL p) ^ 2 := pow_pos hlLpos 2
        have hnum : (m : ℝ) * C_size ≤ (K * lL p) * C_size :=
          mul_le_mul_of_nonneg_right hmK hC_size.le
        have hnumNonneg : 0 ≤ (K * lL p) * C_size := by positivity
        have hsq_le : (lL p) ^ 2 ≤ (Real.log (p : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlLpos.le hlogp_ge_lL 2
        have hdiv : ((m : ℝ) * C_size) / (Real.log (p : ℝ)) ^ 2 ≤
            ((K * lL p) * C_size) / (lL p) ^ 2 := by
          calc ((m : ℝ) * C_size) / (Real.log (p : ℝ)) ^ 2 ≤
                ((K * lL p) * C_size) / (Real.log (p : ℝ)) ^ 2 :=
              div_le_div_of_nonneg_right hnum hdenpos.le
            _ ≤ ((K * lL p) * C_size) / (lL p) ^ 2 :=
              div_le_div_of_nonneg_left hnumNonneg hdenposL hsq_le
        have hright : ((K * lL p) * C_size) / (lL p) ^ 2 ≤ 1 / 4 := by
          rw [div_le_iff₀ hdenposL]
          nlinarith [hLgeCK, hC_size, hKpos, hdenposL]
        have heq : (m : ℝ) * δ = ((m : ℝ) * C_size) / (Real.log (p : ℝ)) ^ 2 := by
          simp only [δ]; ring
        rw [heq]
        exact hdiv.trans hright
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hδle : δ ≤ 1 / 4 := by
        have hle : δ ≤ (m : ℝ) * δ := by
          simpa using mul_le_mul_of_nonneg_right hm1 hδnonneg
        exact hle.trans hmδ
      have hcoefNonneg : 0 ≤ 1 - δ := by linarith
      have hFge : (Xp : ℝ) * (1 - δ) ≤ (F.card : ℝ) := by
        have hlow := (abs_le.mp hdevδ).1
        nlinarith
      have hXp_pow : (1 / 2) * (p : ℝ) ≤ (Xp : ℝ) ^ m := by
        have h2m : 2 * (m : ℝ) ≤ (p : ℝ) ^ (1 / (m : ℝ)) := by
          have h2mle : 2 * (m : ℝ) ≤ (2 * K) * lT p := by
            have hmul : K * lL p ≤ K * lT p :=
              mul_le_mul_of_nonneg_left hlLlT hKpos.le
            nlinarith [hmK, hmul]
          have hcore' : (2 * K) * lT p ≤ (X_minus p m : ℝ) := by
            simpa [lT] using hcorep m hm hmK
          have hXle : (X_minus p m : ℝ) ≤ (p : ℝ) ^ (1 / (m : ℝ)) := by
            unfold X_minus
            exact Nat.floor_le (by positivity)
          exact h2mle.trans (hcore'.trans hXle)
        simpa only [Xp] using floor_rpow_pow_ge_half (a := (p : ℝ)) hpRpos.le hm h2m
      have hsize_pow : ((Xp : ℝ) * (1 - δ)) ^ m ≤ (F.card : ℝ) ^ m :=
        pow_le_pow_left₀ (mul_nonneg hXpNonneg hcoefNonneg) hFge m
      have hcoef_pow : (3 / 4 : ℝ) ≤ (1 - δ) ^ m :=
        pow_one_sub_ge_three_quarters (by omega : 1 ≤ m) hmδ
      have hFm : (3 / 8) * (p : ℝ) ≤ (F.card : ℝ) ^ m := by
        calc (3 / 8) * (p : ℝ) = ((1 / 2) * (p : ℝ)) * (3 / 4) := by ring
          _ ≤ (Xp : ℝ) ^ m * (1 - δ) ^ m :=
              mul_le_mul hXp_pow hcoef_pow (by norm_num)
                (pow_nonneg hXpNonneg m)
          _ = ((Xp : ℝ) * (1 - δ)) ^ m := by rw [mul_pow]
          _ ≤ (F.card : ℝ) ^ m := hsize_pow
      have hcs := Composition.cs_coverage F m
      have hcs' : (((F.card : ℝ) ^ m) ^ 2) ≤
          ((Composition.mF F m).card : ℝ) * (M4Core.additiveEnergy F m : ℝ) := by
        have h := hcs
        push_cast at h
        simpa only [M4Core.additiveEnergy, Nat.cast_sum, Nat.cast_pow] using h
      have hsq : ((3 / 8) * (p : ℝ)) ^ 2 ≤ (((F.card : ℝ) ^ m) ^ 2) :=
        pow_le_pow_left₀ (by positivity) hFm 2
      have hprod : ((3 / 8) * (p : ℝ)) ^ 2 ≤
          ((Composition.mF F m).card : ℝ) * ((p : ℝ) * (Real.log (p : ℝ)) ^ b) := by
        have henergy'' : (M4Core.additiveEnergy F m : ℝ) ≤
            (p : ℝ) * (Real.log (p : ℝ)) ^ b := by
          simpa only [one_mul] using henergy'
        have hmFnonneg : (0 : ℝ) ≤ ((Composition.mF F m).card : ℝ) := by positivity
        exact (hsq.trans hcs').trans (mul_le_mul_of_nonneg_left henergy'' hmFnonneg)
      have hdenpos : 0 < (p : ℝ) * (Real.log (p : ℝ)) ^ b := mul_pos hpRpos hBpos
      have hmFlow : ((3 / 8) * (p : ℝ)) ^ 2 /
          ((p : ℝ) * (Real.log (p : ℝ)) ^ b) ≤
          ((Composition.mF F m).card : ℝ) := by
        refine (div_le_iff₀ hdenpos).mpr ?_
        simpa only [mul_comm] using hprod
      have hdiv := div_le_div_of_nonneg_right hmFlow hEcpos.le
      have hcalc : (((3 / 8) * (p : ℝ)) ^ 2 /
            ((p : ℝ) * (Real.log (p : ℝ)) ^ b)) /
            (Fintype.card (M4Core.shortWeierstrassMod p
              (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point : ℝ) =
          (9 / 64) * ((p : ℝ) /
            (Fintype.card (M4Core.shortWeierstrassMod p
              (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point : ℝ)) *
            ((Real.log (p : ℝ)) ^ b)⁻¹ := by
        field_simp [hBpos.ne', hEcpos.ne', hpRpos.ne']
        ring
      have hcoef : (9 / 128 : ℝ) ≤ (9 / 64) * ((p : ℝ) /
          (Fintype.card (M4Core.shortWeierstrassMod p
            (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point : ℝ)) := by
        rw [← mul_div_assoc]
        rw [le_div_iff₀ hEcpos]
        nlinarith [hEcUpper]
      have hnegpow : (Real.log (p : ℝ)) ^ (-b) = ((Real.log (p : ℝ)) ^ b)⁻¹ :=
        Real.rpow_neg hlogp_pos.le b
      have hlow : (9 / 128) * (Real.log (p : ℝ)) ^ (-b) ≤
          (((3 / 8) * (p : ℝ)) ^ 2 /
            ((p : ℝ) * (Real.log (p : ℝ)) ^ b)) /
            (Fintype.card (M4Core.shortWeierstrassMod p
              (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point : ℝ) := by
        rw [hcalc, hnegpow]
        exact mul_le_mul_of_nonneg_right hcoef (inv_nonneg.mpr hBpos.le)
      exact hlow.trans hdiv
  refine ⟨S, hS, C_size, 1, 9 / 128, hC_size, by norm_num, by norm_num, ?_⟩
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.1 hbody
  refine ⟨P₀, ?_⟩
  intro p hpS hP₀le hp
  have hpFact : Fact p.Prime := hp
  exact hP₀ p hP₀le hpS hpFact

/-! ## Exact-log asymptotic helpers for the sharp corollary -/

private noncomputable def nlL (p : ℕ) : ℝ := Real.log (Real.log (p : ℝ))
private noncomputable def nlL3 (p : ℕ) : ℝ := Real.log (nlL p)

private lemma tendsto_nlL : Tendsto nlL atTop atTop := by
  exact Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_nlL3 : Tendsto nlL3 atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_nlL

private lemma tendsto_log_nlL_div_nlL :
    Tendsto (fun p : ℕ => Real.log (nlL p) / nlL p) atTop (nhds 0) := by
  simpa [Function.comp_def] using
    (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_nlL).tendsto_div_nhds_zero

private lemma tendsto_log_nlL3_div_nlL3 :
    Tendsto (fun p : ℕ => Real.log (nlL3 p) / nlL3 p) atTop (nhds 0) := by
  simpa [Function.comp_def] using
    (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_nlL3).tendsto_div_nhds_zero

private lemma tendsto_nlL_div_nlL3 : Tendsto (fun p : ℕ => nlL p / nlL3 p) atTop atTop := by
  have h0 := tendsto_log_nlL_div_nlL
  have hpos : ∀ᶠ p : ℕ in atTop, 0 < Real.log (nlL p) / nlL p := by
    filter_upwards [tendsto_nlL.eventually (eventually_gt_atTop (1 : ℝ))] with p hp
    exact div_pos (Real.log_pos hp) (by linarith)
  have hwithin : Tendsto (fun p : ℕ => Real.log (nlL p) / nlL p) atTop
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨h0, hpos⟩
  have hinv := hwithin.inv_tendsto_nhdsGT_zero
  have heq : (fun p : ℕ => (Real.log (nlL p) / nlL p)⁻¹) =ᶠ[atTop]
      (fun p : ℕ => nlL p / nlL3 p) := by
    filter_upwards [tendsto_nlL.eventually (eventually_gt_atTop (0 : ℝ))] with p hp
    have hlog : Real.log (nlL p) = nlL3 p := rfl
    field_simp [hp.ne']
    rw [hlog]
  exact hinv.congr' heq

private lemma tendsto_nlL3_div_nlL : Tendsto (fun p : ℕ => nlL3 p / nlL p) atTop (nhds 0) := by
  have hinv := tendsto_nlL_div_nlL3.inv_tendsto_atTop
  have heq : (fun p : ℕ => (nlL p / nlL3 p)⁻¹) =ᶠ[atTop]
      (fun p : ℕ => nlL3 p / nlL p) := by
    filter_upwards [tendsto_nlL.eventually (eventually_gt_atTop (0 : ℝ)),
      tendsto_nlL3.eventually (eventually_gt_atTop (0 : ℝ))] with p hL hM
    field_simp [hL.ne', hM.ne']
  exact hinv.congr' heq

private lemma tendsto_log_quot_div (c : ℝ) (hc : 0 < c) :
    Tendsto (fun p : ℕ => Real.log (c * nlL p / nlL3 p) / nlL3 p) atTop (nhds 1) := by
  have hconst : Tendsto (fun p : ℕ => Real.log c / nlL3 p) atTop (nhds 0) :=
    tendsto_nlL3.const_div_atTop (Real.log c)
  have hlogM := tendsto_log_nlL3_div_nlL3
  have hlim : Tendsto
      (fun p : ℕ => Real.log c / nlL3 p + 1 - Real.log (nlL3 p) / nlL3 p)
      atTop (nhds 1) := by
    simpa using (hconst.add_const 1).sub hlogM
  have heq : (fun p : ℕ => Real.log (c * nlL p / nlL3 p) / nlL3 p) =ᶠ[atTop]
      (fun p : ℕ => Real.log c / nlL3 p + 1 - Real.log (nlL3 p) / nlL3 p) := by
    filter_upwards [tendsto_nlL.eventually (eventually_gt_atTop (0 : ℝ)),
      tendsto_nlL3.eventually (eventually_gt_atTop (0 : ℝ))] with p hL hM
    have hLne : nlL p ≠ 0 := hL.ne'
    have hMne : nlL3 p ≠ 0 := hM.ne'
    rw [Real.log_div (mul_ne_zero hc.ne' hLne) hMne, Real.log_mul hc.ne' hLne]
    have hlogL : Real.log (nlL p) = nlL3 p := rfl
    rw [hlogL]
    field_simp [hMne]
  exact hlim.congr' heq.symm

private lemma tendsto_log_quot_sub_one_div (c : ℝ) (hc : 0 < c) :
    Tendsto (fun p : ℕ => Real.log (c * nlL p / nlL3 p - 1) / nlL3 p) atTop (nhds 1) := by
  have hML0 := tendsto_nlL3_div_nlL
  have hcsub : Tendsto (fun p : ℕ => c - nlL3 p / nlL p) atTop (nhds c) := by
    simpa using (tendsto_const_nhds.sub hML0)
  have hcsubpos : ∀ᶠ p : ℕ in atTop, 0 < c - nlL3 p / nlL p := by
    have hlt : ∀ᶠ p : ℕ in atTop, nlL3 p / nlL p < c / 2 :=
      hML0.eventually (Iio_mem_nhds (by positivity))
    filter_upwards [hlt] with p hp
    linarith
  have hlogcsub : Tendsto (fun p : ℕ => Real.log (c - nlL3 p / nlL p))
      atTop (nhds (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hcsub
  have hconst : Tendsto
      (fun p : ℕ => Real.log (c - nlL3 p / nlL p) / nlL3 p) atTop (nhds 0) :=
    hlogcsub.div_atTop tendsto_nlL3
  have hlogM := tendsto_log_nlL3_div_nlL3
  have hlim : Tendsto
      (fun p : ℕ => 1 + Real.log (c - nlL3 p / nlL p) / nlL3 p -
        Real.log (nlL3 p) / nlL3 p) atTop (nhds 1) := by
    simpa using (hconst.const_add 1).sub hlogM
  have heq : (fun p : ℕ => Real.log (c * nlL p / nlL3 p - 1) / nlL3 p) =ᶠ[atTop]
      (fun p : ℕ => 1 + Real.log (c - nlL3 p / nlL p) / nlL3 p -
          Real.log (nlL3 p) / nlL3 p) := by
    filter_upwards [tendsto_nlL.eventually (eventually_gt_atTop (0 : ℝ)),
      tendsto_nlL3.eventually (eventually_gt_atTop (0 : ℝ)), hcsubpos]
      with p hL hM hcpos
    have hLne : nlL p ≠ 0 := hL.ne'
    have hMne : nlL3 p ≠ 0 := hM.ne'
    have hcne : c - nlL3 p / nlL p ≠ 0 := hcpos.ne'
    have harg : c * nlL p / nlL3 p - 1 = nlL p * (c - nlL3 p / nlL p) / nlL3 p := by
      field_simp [hLne, hMne]
    rw [harg, Real.log_div (mul_ne_zero hLne hcne) hMne,
      Real.log_mul hLne hcne]
    have hlogL : Real.log (nlL p) = nlL3 p := rfl
    rw [hlogL]
    field_simp [hMne]
  exact hlim.congr' heq.symm

private lemma tendsto_quot_atTop (c : ℝ) (hc : 0 < c) :
    Tendsto (fun p : ℕ => c * nlL p / nlL3 p) atTop atTop := by
  simpa only [mul_div_assoc] using tendsto_nlL_div_nlL3.const_mul_atTop hc

private lemma tendsto_floor_quot_log_div (c : ℝ) (hc : 0 < c) :
    Tendsto (fun p : ℕ =>
      (Nat.floor (c * nlL p / nlL3 p) : ℝ) *
        Real.log (Nat.floor (c * nlL p / nlL3 p)) / nlL p)
      atTop (nhds c) := by
  set x : ℕ → ℝ := fun p => c * nlL p / nlL3 p with hx
  set m : ℕ → ℕ := fun p => Nat.floor (x p) with hm
  have hx_top : Tendsto x atTop atTop := tendsto_quot_atTop c hc
  have hbig : ∀ᶠ p : ℕ in atTop, (2 : ℝ) ≤ x p :=
    hx_top.eventually (eventually_ge_atTop 2)
  have hpos : ∀ᶠ p : ℕ in atTop, 0 < nlL p :=
    tendsto_nlL.eventually (eventually_gt_atTop 0)
  have hpos3 : ∀ᶠ p : ℕ in atTop, 0 < nlL3 p :=
    tendsto_nlL3.eventually (eventually_gt_atTop 0)
  have hxlog : Tendsto (fun p : ℕ => Real.log (x p) / nlL3 p) atTop (nhds 1) := by
    simpa [x, hx] using tendsto_log_quot_div c hc
  have hxsub_log : Tendsto (fun p : ℕ => Real.log (x p - 1) / nlL3 p)
      atTop (nhds 1) := by
    simpa [x, hx] using tendsto_log_quot_sub_one_div c hc
  have hML0 : Tendsto (fun p : ℕ => nlL3 p / nlL p) atTop (nhds 0) :=
    tendsto_nlL3_div_nlL
  have hxsub : Tendsto (fun p : ℕ => c - nlL3 p / nlL p) atTop (nhds c) := by
    simpa using (tendsto_const_nhds.sub hML0)
  have hupper : Tendsto (fun p : ℕ => x p * Real.log (x p) / nlL p)
      atTop (nhds c) := by
    have hthis : Tendsto (fun p : ℕ => c * (Real.log (x p) / nlL3 p))
        atTop (nhds c) := by
      simpa using hxlog.const_mul c
    have heq : (fun p : ℕ => x p * Real.log (x p) / nlL p) =ᶠ[atTop]
        (fun p : ℕ => c * (Real.log (x p) / nlL3 p)) := by
      filter_upwards [hpos, hpos3] with p hL hM
      rw [hx]
      field_simp [hL.ne', hM.ne']
    exact hthis.congr' heq.symm
  have hlower : Tendsto (fun p : ℕ => (x p - 1) * Real.log (x p - 1) / nlL p)
      atTop (nhds c) := by
    have hthis : Tendsto
        (fun p : ℕ => (c - nlL3 p / nlL p) * (Real.log (x p - 1) / nlL3 p))
        atTop (nhds c) := by
      simpa using hxsub.mul hxsub_log
    have heq : (fun p : ℕ => (x p - 1) * Real.log (x p - 1) / nlL p) =ᶠ[atTop]
        (fun p : ℕ => (c - nlL3 p / nlL p) * (Real.log (x p - 1) / nlL3 p)) := by
      filter_upwards [hpos, hpos3] with p hL hM
      rw [hx]
      field_simp [hL.ne', hM.ne']
    exact hthis.congr' heq.symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [hbig, hpos] with p hb hp
    have hxpos : 0 < x p := by linarith
    have hmle : (m p : ℝ) ≤ x p := by
      dsimp [m]
      exact Nat.floor_le hxpos.le
    have hm1 : (1 : ℝ) ≤ (m p : ℝ) := by
      dsimp [m]
      have h1 : (1 : ℝ) ≤ x p := by linarith
      have h1' : ((1 : ℕ) : ℝ) ≤ x p := by simpa using h1
      exact_mod_cast Nat.le_floor h1'
    have hlogm : Real.log (x p - 1) ≤ Real.log (m p) := by
      apply Real.log_le_log (by linarith)
      dsimp [m]
      have := Nat.lt_floor_add_one (x p)
      linarith
    have hlogxm1_nonneg : 0 ≤ Real.log (x p - 1) := Real.log_nonneg (by linarith)
    have hm_nonneg : (0 : ℝ) ≤ (m p : ℝ) := by positivity
    have hxm1le : x p - 1 ≤ (m p : ℝ) := by
      dsimp [m]
      have := Nat.lt_floor_add_one (x p)
      linarith
    have hmul := mul_le_mul hxm1le hlogm hlogxm1_nonneg hm_nonneg
    have hLinv : 0 ≤ (nlL p)⁻¹ := inv_nonneg.mpr hp.le
    have hmul' := mul_le_mul_of_nonneg_right hmul hLinv
    simpa [m, x, div_eq_mul_inv, mul_assoc] using hmul'
  · filter_upwards [hbig, hpos] with p hb hp
    have hxpos : 0 < x p := by linarith
    have hmle : (m p : ℝ) ≤ x p := by
      dsimp [m]
      exact Nat.floor_le hxpos.le
    have hm1 : (1 : ℝ) ≤ (m p : ℝ) := by
      dsimp [m]
      have h1 : (1 : ℝ) ≤ x p := by linarith
      have h1' : ((1 : ℕ) : ℝ) ≤ x p := by simpa using h1
      exact_mod_cast Nat.le_floor h1'
    have hlogm_nonneg : 0 ≤ Real.log (m p) := Real.log_nonneg hm1
    have hx1 : (1 : ℝ) ≤ x p := by linarith
    have hlogm : Real.log (m p) ≤ Real.log (x p) := by
      apply Real.log_le_log (by linarith)
      exact hmle
    have hx_nonneg : (0 : ℝ) ≤ x p := hxpos.le
    have hmul := mul_le_mul hmle hlogm hlogm_nonneg hx_nonneg
    have hLinv : 0 ≤ (nlL p)⁻¹ := inv_nonneg.mpr hp.le
    have hmul' := mul_le_mul_of_nonneg_right hmul hLinv
    simpa [m, x, div_eq_mul_inv, mul_assoc] using hmul'

private lemma eventually_nlL_ge_one : ∀ᶠ p : ℕ in atTop, (1 : ℝ) ≤ nlL p :=
  tendsto_nlL.eventually (eventually_ge_atTop 1)

private lemma eventually_lL_ge_nlL : ∀ᶠ p : ℕ in atTop, nlL p ≤ lL p := by
  have hp2 : ∀ᶠ p : ℕ in atTop, 2 ≤ p := eventually_ge_atTop 2
  filter_upwards [hp2] with p hp2
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogpos : 0 < Real.log (p : ℝ) := Real.log_pos hpR
  have hlogle : Real.log (p : ℝ) ≤ lT p := by
    unfold lT
    apply Real.log_le_log (by positivity)
    nlinarith
  unfold lL nlL
  exact Real.log_le_log hlogpos hlogle

private lemma eventually_lL_le_nlL_add_one : ∀ᶠ p : ℕ in atTop, lL p ≤ nlL p + 1 := by
  have hp2 : ∀ᶠ p : ℕ in atTop, 2 ≤ p := eventually_ge_atTop 2
  filter_upwards [hp2] with p hp2
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogpos : 0 < Real.log (p : ℝ) := Real.log_pos hpR
  have hlog2le : Real.log 2 ≤ Real.log (p : ℝ) := by
    apply Real.log_le_log (by norm_num) (by exact_mod_cast hp2)
  have hsum : Real.log (p : ℝ) + Real.log 2 ≤ 2 * Real.log (p : ℝ) := by linarith
  have hpossum : 0 < Real.log (p : ℝ) + Real.log 2 := by positivity
  have h2pos : 0 < 2 * Real.log (p : ℝ) := by positivity
  have hlogle : Real.log (Real.log (p : ℝ) + Real.log 2) ≤
      Real.log (2 * Real.log (p : ℝ)) := Real.log_le_log hpossum hsum
  have hsplit : Real.log (2 * Real.log (p : ℝ)) =
      Real.log 2 + nlL p := by
    unfold nlL
    rw [Real.log_mul (by norm_num) hlogpos.ne']
  have hlog2le1 : Real.log 2 ≤ 1 := by
    nlinarith [Real.log_two_lt_d9]
  unfold lL lT
  have h2p : Real.log (2 * (p : ℝ)) = Real.log 2 + Real.log (p : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity : (p : ℝ) ≠ 0)]
  rw [h2p]
  calc Real.log (Real.log 2 + Real.log (p : ℝ))
      = Real.log (Real.log (p : ℝ) + Real.log 2) := by ring_nf
    _ ≤ Real.log (2 * Real.log (p : ℝ)) := hlogle
    _ = Real.log 2 + nlL p := hsplit
    _ ≤ nlL p + 1 := by linarith

private lemma eventually_lL3_le_nlL3_add_one : ∀ᶠ p : ℕ in atTop, lL3 p ≤ nlL3 p + 1 := by
  filter_upwards [eventually_nlL_ge_one, eventually_lL_le_nlL_add_one,
    eventually_lL_ge_nlL] with p hL1 hlle hLge
  have hLpos : 0 < nlL p := lt_of_lt_of_le zero_lt_one hL1
  have hLle : lL p ≤ 2 * nlL p := by nlinarith
  have hlLpos : 0 < lL p := lt_of_lt_of_le hLpos hLge
  have hlogle : Real.log (lL p) ≤ Real.log (2 * nlL p) :=
    Real.log_le_log hlLpos hLle
  have hsplit : Real.log (2 * nlL p) = Real.log 2 + nlL3 p := by
    unfold nlL3
    rw [Real.log_mul (by norm_num) hLpos.ne']
  have hlog2le1 : Real.log 2 ≤ 1 := by nlinarith [Real.log_two_lt_d9]
  unfold lL3
  calc Real.log (lL p) ≤ Real.log (2 * nlL p) := hlogle
    _ = Real.log 2 + nlL3 p := hsplit
    _ ≤ nlL3 p + 1 := by linarith

private lemma eventually_floor_scaled_le_clow_ratio
    (c clow : ℝ) (hc : 0 < c) (hclow : c < clow) :
    ∀ᶠ p : ℕ in atTop,
      (Nat.floor (c * nlL p / nlL3 p) : ℝ) ≤ clow * lL p / lL3 p := by
  have hLpos : ∀ᶠ p : ℕ in atTop, 0 < nlL p :=
    tendsto_nlL.eventually (eventually_gt_atTop 0)
  have hMpos : ∀ᶠ p : ℕ in atTop, 0 < nlL3 p :=
    tendsto_nlL3.eventually (eventually_gt_atTop 0)
  have hMbig : ∀ᶠ p : ℕ in atTop, c / (clow - c) ≤ nlL3 p :=
    tendsto_nlL3.eventually (eventually_ge_atTop (c / (clow - c)))
  have hdenpos : 0 < clow - c := sub_pos.mpr hclow
  filter_upwards [hLpos, hMpos, hMbig, eventually_lL_ge_nlL,
    eventually_lL3_le_nlL3_add_one, lL3_ge_one] with p hL hM hMbig hLle hL3le hL3ge1
  have hmle : (Nat.floor (c * nlL p / nlL3 p) : ℝ) ≤ c * nlL p / nlL3 p :=
    Nat.floor_le (by positivity)
  have hstep1 : c * nlL p / nlL3 p ≤ clow * nlL p / (nlL3 p + 1) := by
    rw [div_le_div_iff₀ hM (by positivity)]
    have hMineq : c * (nlL3 p + 1) ≤ clow * nlL3 p := by
      have hbase : c ≤ (clow - c) * nlL3 p := by
        rw [div_le_iff₀ hdenpos] at hMbig
        linarith
      nlinarith
    nlinarith
  have hstep2 : clow * nlL p / (nlL3 p + 1) ≤ clow * lL p / lL3 p := by
    have hL3pos : 0 < lL3 p := lt_of_lt_of_le zero_lt_one hL3ge1
    rw [div_le_div_iff₀ (by positivity) hL3pos]
    have hclow_nonneg : 0 ≤ clow := (lt_of_lt_of_le hc (le_of_lt hclow)).le
    have hprod1 : clow * nlL p * lL3 p ≤ clow * lL p * lL3 p := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLle hclow_nonneg) hL3pos.le
    have hlLpos : 0 < lL p := lt_of_lt_of_le hL hLle
    have hprod2 : clow * lL p * lL3 p ≤ clow * lL p * (nlL3 p + 1) := by
      exact mul_le_mul_of_nonneg_left hL3le (mul_nonneg hclow_nonneg hlLpos.le)
    exact hprod1.trans hprod2
  exact hmle.trans (hstep1.trans hstep2)

private lemma tendsto_floor_div_nlL_zero (c : ℝ) (hc : 0 < c) :
    Tendsto (fun p : ℕ => (Nat.floor (c * nlL p / nlL3 p) : ℝ) / nlL p)
      atTop (nhds 0) := by
  set x : ℕ → ℝ := fun p => c * nlL p / nlL3 p with hx
  set m : ℕ → ℕ := fun p => Nat.floor (x p) with hm
  have hLpos : ∀ᶠ p : ℕ in atTop, 0 < nlL p :=
    tendsto_nlL.eventually (eventually_gt_atTop 0)
  have hMpos : ∀ᶠ p : ℕ in atTop, 0 < nlL3 p :=
    tendsto_nlL3.eventually (eventually_gt_atTop 0)
  have hnonneg : ∀ᶠ p : ℕ in atTop, 0 ≤ (m p : ℝ) / nlL p := by
    filter_upwards [hLpos] with p hL
    exact div_nonneg (Nat.cast_nonneg _) hL.le
  have hle : ∀ᶠ p : ℕ in atTop, (m p : ℝ) / nlL p ≤ c / nlL3 p := by
    filter_upwards [hLpos, hMpos] with p hL hM
    have hmle : (m p : ℝ) ≤ x p := by
      dsimp [m]
      exact Nat.floor_le (by positivity)
    calc (m p : ℝ) / nlL p ≤ x p / nlL p :=
          div_le_div_of_nonneg_right hmle hL.le
      _ = c / nlL3 p := by
          rw [hx]
          field_simp [hL.ne', hM.ne']
  have hlim : Tendsto (fun p : ℕ => c / nlL3 p) atTop (nhds 0) :=
    tendsto_nlL3.const_div_atTop c
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim hnonneg hle

private lemma tendsto_log_multiset_bound_div (c : ℝ) (hc : 0 < c) :
    Tendsto (fun p : ℕ =>
      Real.log (2 * ((3 * Real.exp 1 /
        (Nat.floor (c * nlL p / nlL3 p) : ℝ)) ^
          Nat.floor (c * nlL p / nlL3 p))) / nlL p)
      atTop (nhds (-c)) := by
  set m : ℕ → ℕ := fun p => Nat.floor (c * nlL p / nlL3 p) with hm
  have hLpos : ∀ᶠ p : ℕ in atTop, 0 < nlL p :=
    tendsto_nlL.eventually (eventually_gt_atTop 0)
  have hmpos : ∀ᶠ p : ℕ in atTop, 0 < (m p : ℝ) := by
    have hx2 : ∀ᶠ p : ℕ in atTop, (2 : ℝ) ≤ c * nlL p / nlL3 p :=
      (tendsto_quot_atTop c hc).eventually (eventually_ge_atTop 2)
    filter_upwards [hx2] with p hp
    have h2 : ((2 : ℕ) : ℝ) ≤ c * nlL p / nlL3 p := by simpa using hp
    have h2m : 2 ≤ m p := by
      dsimp [m]
      exact Nat.le_floor h2
    exact_mod_cast (by omega : 0 < m p)
  have hmlog : Tendsto (fun p : ℕ => (m p : ℝ) * Real.log (m p) / nlL p)
      atTop (nhds c) := by
    simpa [m, hm] using tendsto_floor_quot_log_div c hc
  have hmL0 : Tendsto (fun p : ℕ => (m p : ℝ) / nlL p) atTop (nhds 0) := by
    simpa [m, hm] using tendsto_floor_div_nlL_zero c hc
  have hconst0 : Tendsto (fun p : ℕ => Real.log 2 / nlL p) atTop (nhds 0) :=
    tendsto_nlL.const_div_atTop (Real.log 2)
  have hbase0 : Tendsto
      (fun p : ℕ => ((m p : ℝ) / nlL p) * Real.log (3 * Real.exp 1))
      atTop (nhds 0) := by
    simpa using hmL0.mul_const (Real.log (3 * Real.exp 1))
  have hlim : Tendsto
      (fun p : ℕ => Real.log 2 / nlL p +
        ((m p : ℝ) / nlL p) * Real.log (3 * Real.exp 1) -
          (m p : ℝ) * Real.log (m p) / nlL p) atTop (nhds (-c)) := by
    simpa using (hconst0.add hbase0).sub hmlog
  have heq : (fun p : ℕ =>
      Real.log (2 * ((3 * Real.exp 1 / (m p : ℝ)) ^ m p)) / nlL p) =ᶠ[atTop]
      (fun p : ℕ => Real.log 2 / nlL p +
        ((m p : ℝ) / nlL p) * Real.log (3 * Real.exp 1) -
          (m p : ℝ) * Real.log (m p) / nlL p) := by
    filter_upwards [hLpos, hmpos] with p hL hm
    have hbpos : 0 < 3 * Real.exp 1 := by positivity
    have hmpne : (m p : ℝ) ≠ 0 := hm.ne'
    have hpowpos : 0 < (3 * Real.exp 1 / (m p : ℝ)) ^ m p := by positivity
    rw [Real.log_mul (by norm_num) hpowpos.ne', Real.log_pow,
      Real.log_div hbpos.ne' hmpne]
    field_simp [hL.ne']
    ring
  exact hlim.congr' heq.symm

theorem corollary_sharp_critical_exponent_of_charZero (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (D_E : ℝ) (hD_E : 1 ≤ D_E)
    (hChar0 : ∀ (u m X : ℕ), 1 ≤ u → 2 ≤ m → 1 ≤ X → u ^ 2 ≤ X →
      ((EllipticCoverage.M4Char0.charZeroAbscissaTuples (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card : ℝ) ≤
        D_E ^ (2 * m) * (X : ℝ) ^ m *
          (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
            (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))))
    (c : ℝ) (hc : 1 ≤ c) :
    ∃ S : Set ℕ, M3DensityAssembly.HasPrimeDensityOne S ∧
      ∀ δ : ℝ, 0 < δ → ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_hp : Fact p.Prime),
        M4Core.IsGoodPrime A B p ∧
        let m := Nat.floor (c * Real.log (Real.log (p : ℝ)) / Real.log (Real.log (Real.log (p : ℝ))))
        let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
        let F := M4Core.dilatedIntervalPoints A B p 1 Xp
        |Real.log (((Composition.mF F m).card : ℝ) /
            (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ)) /
          Real.log (Real.log (p : ℝ)) - (-c)| ≤ δ := by
  classical
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let clow : ℕ → ℝ := fun n => c + eps n
  have hepspos : ∀ n : ℕ, 0 < eps n := by
    intro n
    dsimp [eps]
    positivity
  have hclowpos : ∀ n : ℕ, 0 < clow n := by
    intro n
    dsimp [clow]
    have := hepspos n
    linarith
  have hclowgt : ∀ n : ℕ, c < clow n := by
    intro n
    dsimp [clow]
    have := hepspos n
    linarith
  have hmainExists : ∀ n : ℕ,
      ∃ S : Set ℕ, M3DensityAssembly.HasPrimeDensityOne S ∧
        ∃ C_size C_en C_cov : ℝ, 0 < C_size ∧ 0 < C_en ∧ 0 < C_cov ∧
        ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_hp : Fact p.Prime),
          M4Core.IsGoodPrime A B p ∧
          ∀ m u : ℕ, 2 ≤ m →
            (m : ℝ) ≤ clow n * Real.log (Real.log (p : ℝ)) /
              Real.log (Real.log (Real.log (p : ℝ))) →
            1 ≤ u → (u : ℝ) ≤ (Real.log (p : ℝ)) ^ (0 : ℝ) →
            let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
            let F := M4Core.dilatedIntervalPoints A B p u Xp
            |((F.card : ℝ) - (Xp : ℝ))| ≤ C_size * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 ∧
            (M4Core.additiveEnergy F m : ℝ) ≤ C_en * (p : ℝ) * (Real.log (p : ℝ)) ^ (0 + max 1 (clow n) + eps n) ∧
            C_cov * (Real.log (p : ℝ)) ^ (-(0 + max 1 (clow n) + eps n)) ≤
              ((Composition.mF F m).card : ℝ) /
                (Fintype.card (M4Core.shortWeierstrassMod p (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6)).Point : ℝ) := by
    intro n
    simpa only [clow] using theorem_main_of_charZero A B hΔ D_E hD_E hChar0
      (clow n) 0 (eps n) (hclowpos n) (le_refl 0) (hepspos n)
  choose S hS C_size C_en C_cov hC_size hC_en hC_cov P₀ hprop using hmainExists
  let T : ℕ → Set ℕ := fun n => ⋂ j ∈ Finset.range (n + 1), S j
  have hTmono : ∀ n : ℕ, T (n + 1) ⊆ T n := by
    intro n p hp
    simp only [T, Set.mem_iInter, Finset.mem_range] at hp ⊢
    intro j hj
    exact hp j (by omega)
  have hTdens : ∀ n : ℕ, M3DensityAssembly.HasPrimeDensityOne (T n) := by
    intro n
    exact EllipticCoverage.M3Final.density_one_finset_inter (Finset.range (n + 1)) S
      (by intro j hj; exact hS j)
  obtain ⟨Sdiag, hSdiagDens, hSdiagSub⟩ :=
    EllipticCoverage.M3Final.density_one_diagonalize T hTmono hTdens
  refine ⟨Sdiag, hSdiagDens, ?_⟩
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / 4 by positivity)
  let ep : ℝ := eps n
  let cl : ℝ := clow n
  have hep_pos : 0 < ep := by
    dsimp [ep]
    exact hepspos n
  have hcl_gt : c < cl := by
    dsimp [cl]
    exact hclowgt n
  have hcl1 : 1 ≤ cl := le_trans hc (le_add_of_nonneg_right hep_pos.le)
  have hep_le : 2 * ep ≤ δ / 2 := by
    have h : ep < δ / 4 := by
      dsimp [ep, eps]
      exact hn
    linarith
  obtain ⟨Nn, hNn⟩ := hSdiagSub n
  let K0 : ℝ := max 1 cl
  have hK0pos : 0 < K0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcl_le_K0 : cl ≤ K0 := le_max_right _ _
  have hcoreEv : ∀ᶠ p : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K0 * lL p →
        K0 * lT p ≤ (M4Core.X_minus p m : ℝ) := by
    have hcoreAll := M4Core.eventually_const_mul_log_rpow_le_X_minus K0 K0 1 hK0pos
      (le_of_lt hK0pos)
    filter_upwards [hcoreAll] with p hp
    intro m hm hbound
    simpa [lL, lT, Real.rpow_one] using hp m hm (by simpa [lL, lT] using hbound)
  have hTsubSn : T n ⊆ S n := by
    intro q hq
    simp only [T, Set.mem_iInter, Finset.mem_range] at hq
    exact hq n (by omega)
  have hsubEv : ∀ᶠ p : ℕ in atTop, p ∈ Sdiag → p ∈ S n :=
    (Filter.eventually_ge_atTop Nn).mono fun p hp hpd => hTsubSn (hNn p hp hpd)
  have hp6Ev : ∀ᶠ p : ℕ in atTop, 16 ≤ p := Filter.eventually_ge_atTop 16
  have hp2Ev : ∀ᶠ p : ℕ in atTop, 2 ≤ p := Filter.eventually_ge_atTop 2
  have hLposEv : ∀ᶠ p : ℕ in atTop, 0 < nlL p :=
    tendsto_nlL.eventually (eventually_gt_atTop 0)
  have hLge1Ev : ∀ᶠ p : ℕ in atTop, 1 ≤ nlL p :=
    tendsto_nlL.eventually (eventually_ge_atTop 1)
  have hMge1Ev : ∀ᶠ p : ℕ in atTop, 1 ≤ nlL3 p :=
    tendsto_nlL3.eventually (eventually_ge_atTop 1)
  have hMposEv : ∀ᶠ p : ℕ in atTop, 0 < nlL3 p :=
    tendsto_nlL3.eventually (eventually_gt_atTop 0)
  have hlLgeNlLEv : ∀ᶠ p : ℕ in atTop, nlL p ≤ lL p := eventually_lL_ge_nlL
  have hlL3ge1Ev : ∀ᶠ p : ℕ in atTop, 1 ≤ lL3 p := lL3_ge_one
  have hlLlTEv : ∀ᶠ p : ℕ in atTop, lL p ≤ lT p := by
    filter_upwards [hp2Ev] with p hp2
    unfold lL lT
    apply Real.log_le_self
    have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have : 0 < Real.log (2 * (p : ℝ)) := by
      apply Real.log_pos
      nlinarith
    exact this.le
  have hPmainEv : ∀ᶠ p : ℕ in atTop, P₀ n ≤ p := Filter.eventually_ge_atTop (P₀ n)
  have hLeqEv : ∀ᶠ p : ℕ in atTop,
      (Nat.floor (c * nlL p / nlL3 p) : ℝ) ≤ cl * lL p / lL3 p :=
    eventually_floor_scaled_le_clow_ratio c cl hcpos hcl_gt
  have hx2Ev : ∀ᶠ p : ℕ in atTop, (2 : ℝ) ≤ c * nlL p / nlL3 p :=
    (tendsto_quot_atTop c hcpos).eventually (eventually_ge_atTop 2)
  have hlogCEv : ∀ᶠ p : ℕ in atTop, -δ / 2 ≤ Real.log (C_cov n) / nlL p := by
    have hlim : Tendsto (fun p : ℕ => Real.log (C_cov n) / nlL p) atTop (nhds 0) :=
      tendsto_nlL.const_div_atTop (Real.log (C_cov n))
    exact hlim.eventually (eventually_ge_nhds (show -δ / 2 < 0 by linarith))
  have hboundEv : ∀ᶠ p : ℕ in atTop,
      Real.log (2 * ((3 * Real.exp 1 /
        (Nat.floor (c * nlL p / nlL3 p) : ℝ)) ^
          Nat.floor (c * nlL p / nlL3 p))) / nlL p ≤ -c + δ := by
    have hlim := tendsto_log_multiset_bound_div c hcpos
    exact hlim.eventually (eventually_le_nhds (show -c < -c + δ by linarith))
  have hsizeDenEv : ∀ᶠ p : ℕ in atTop,
      C_size n ≤ (Real.log (p : ℝ)) ^ 2 := by
    have hlogTop : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hlogTop.eventually (eventually_ge_atTop (max 1 (C_size n)))] with p hp
    have h1 : (1 : ℝ) ≤ Real.log (p : ℝ) := le_trans (le_max_left _ _) hp
    have hCs : C_size n ≤ Real.log (p : ℝ) := le_trans (le_max_right _ _) hp
    nlinarith [sq_nonneg (Real.log (p : ℝ))]
  have hbody : ∀ᶠ p : ℕ in atTop,
      p ∈ Sdiag → ∀ (hpfact : Fact p.Prime),
        M4Core.IsGoodPrime A B p ∧
        let m := Nat.floor (c * Real.log (Real.log (p : ℝ)) / Real.log (Real.log (Real.log (p : ℝ))))
        let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
        let F := M4Core.dilatedIntervalPoints A B p 1 Xp
        |Real.log (((Composition.mF F m).card : ℝ) /
            (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ)) /
          Real.log (Real.log (p : ℝ)) - (-c)| ≤ δ := by
    filter_upwards [hsubEv, hp6Ev, hp2Ev, hLposEv, hLge1Ev, hMge1Ev, hMposEv,
      hlL3ge1Ev, hlLgeNlLEv, hlLlTEv, hPmainEv, hLeqEv, hx2Ev, hlogCEv, hboundEv,
      hsizeDenEv, hcoreEv]
      with p hsub hp6 hp2 hLpos hLge1 hMge1 hMpos hlL3ge1 hlLgeL hlLlT hPmain hLeq
        hx2 hlogC hbound hsizeDen hcorep
    intro hpdiag hpfact
    have hpS : p ∈ S n := hsub hpdiag
    obtain ⟨hgood, hmainAll⟩ := hprop n p hpS hPmain hpfact
    let mp : ℕ := Nat.floor (c * nlL p / nlL3 p)
    let Xp : ℕ := Nat.floor ((p : ℝ) ^ (1 / (mp : ℝ)))
    let F : Finset (M4Core.shortWeierstrassMod p (A * (1 : ℤ) ^ 4)
        (B * (1 : ℤ) ^ 6)).Point := M4Core.dilatedIntervalPoints A B p 1 Xp
    have hmp2 : 2 ≤ mp := by
      have h2 : ((2 : ℕ) : ℝ) ≤ c * nlL p / nlL3 p := by simpa using hx2
      dsimp [mp]
      exact Nat.le_floor h2
    have hmp1 : 1 ≤ mp := by omega
    have hLne : nlL p ≠ 0 := hLpos.ne'
    have hmpBound0 : (mp : ℝ) ≤ cl * lL p / lL3 p := by simpa [mp] using hLeq
    have hmpBoundK : (mp : ℝ) ≤ K0 * lL p := by
      have hlLpos : 0 < lL p := lt_of_lt_of_le hLpos hlLgeL
      have hL3inv : (lL p) / lL3 p ≤ lL p := by
        rw [div_le_iff₀ (zero_lt_one.trans_le hlL3ge1)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hlL3ge1) hlLpos.le]
      calc (mp : ℝ) ≤ cl * lL p / lL3 p := hmpBound0
        _ = cl * (lL p / lL3 p) := by ring
        _ ≤ cl * lL p := mul_le_mul_of_nonneg_left hL3inv (le_trans hcpos.le hcl_gt.le)
        _ ≤ K0 * lL p := mul_le_mul_of_nonneg_right hcl_le_K0 hlLpos.le
    have hcoreHere : K0 * lT p ≤ (M4Core.X_minus p mp : ℝ) := hcorep mp hmp2 hmpBoundK
    have hXpEq : Xp = M4Core.X_minus p mp := by
      dsimp [Xp, M4Core.X_minus]
    have hmXp : mp ≤ Xp := by
      rw [hXpEq]
      have hKl : K0 * lL p ≤ K0 * lT p := mul_le_mul_of_nonneg_left hlLlT hK0pos.le
      have : (mp : ℝ) ≤ (M4Core.X_minus p mp : ℝ) :=
        le_trans (le_trans hmpBoundK hKl) hcoreHere
      exact_mod_cast this
    have hXp_ge_mpR : (mp : ℝ) ≤ (Xp : ℝ) := by exact_mod_cast hmXp
    have hmainLeq : (mp : ℝ) ≤ cl * nlL p / nlL3 p := by
      have hmle : (mp : ℝ) ≤ c * nlL p / nlL3 p := by
        dsimp [mp]
        exact Nat.floor_le (by positivity)
      exact hmle.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcl_gt.le hLpos.le) hMpos.le)
    have hmainHere := hmainAll mp 1 hmp2
      (by simpa [mp, cl, nlL, nlL3] using hmainLeq) (le_refl 1) (by simp)
    obtain ⟨hsizeM, _henergyM, hcovM⟩ := hmainHere
    have hgoodScaled : M4Core.IsGoodPrime (A * (1 : ℤ) ^ 4) (B * (1 : ℤ) ^ 6) p := by
      simpa using hgood
    have hup1 : ¬ (p : ℤ) ∣ (1 : ℤ) := by
      intro h
      have hp1 : p ∣ 1 := by exact_mod_cast h
      have := Nat.dvd_one.mp hp1
      omega
    have hG : (p : ℝ) / 2 ≤
        (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ) := by
      have hhasse := M4Core.hasse_card_point_bounds A B p hgood 1 hup1
      have hpR : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp6
      have hpRpos : (0 : ℝ) ≤ (p : ℝ) := by positivity
      have hsqrt_le : Real.sqrt (p : ℝ) ≤ (p : ℝ) / 4 := by
        nlinarith [Real.sq_sqrt hpRpos, Real.sqrt_nonneg (p : ℝ), hpR]
      linarith [hhasse.1]
    have hGpos : 0 < (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ) := by
      have hpRpos : (0 : ℝ) < (p : ℝ) := by positivity
      linarith [hG, hpRpos]
    have hsort : Xp ^ mp ≤ p := by
      dsimp [Xp]
      have hmpR : 0 < (mp : ℝ) := by exact_mod_cast hmp1
      have hpR : 0 < (p : ℝ) := by positivity
      have hroot : ((p : ℝ) ^ (1 / (mp : ℝ))) ^ mp = (p : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpR.le]
        field_simp [hmpR.ne']
        simp
      have hfloor : ((Nat.floor ((p : ℝ) ^ (1 / (mp : ℝ))) : ℝ)) ^ mp ≤
          (((p : ℝ) ^ (1 / (mp : ℝ))) ^ mp) := by
        exact_mod_cast pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.floor_le (Real.rpow_nonneg hpR.le _)) mp
      rw [hroot] at hfloor
      exact_mod_cast hfloor
    have hf2 : F.card ≤ 2 * Xp := by
      have hdev : |((F.card : ℝ) - (Xp : ℝ))| ≤
          C_size n * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
        simpa [F, Xp] using hsizeM
      have hXpNonneg : (0 : ℝ) ≤ (Xp : ℝ) := by positivity
      have hdenpos : 0 < (Real.log (p : ℝ)) ^ 2 := by
        have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
        have : 0 < Real.log (p : ℝ) := Real.log_pos hpR
        positivity
      have hfrac : C_size n / (Real.log (p : ℝ)) ^ 2 ≤ 1 := by
        rw [div_le_iff₀ hdenpos]
        simpa using hsizeDen
      have hboundX : |((F.card : ℝ) - (Xp : ℝ))| ≤ (Xp : ℝ) := by
        calc |((F.card : ℝ) - (Xp : ℝ))|
            ≤ C_size n * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 := hdev
          _ = (C_size n / (Real.log (p : ℝ)) ^ 2) * (Xp : ℝ) := by ring
          _ ≤ 1 * (Xp : ℝ) := mul_le_mul_of_nonneg_right hfrac hXpNonneg
          _ = (Xp : ℝ) := by ring
      have hle : ((F.card : ℝ) - (Xp : ℝ)) ≤ (Xp : ℝ) := (abs_le.mp hboundX).2
      have : (F.card : ℝ) ≤ 2 * (Xp : ℝ) := by linarith
      exact_mod_cast this
    have hcard := Composition.card_mF_le_choose F mp
    have hobstr := EllipticCoverage.M3Final.obstruction_multiset_bound mp Xp F.card p
      (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ)
      hmp1 hmXp hf2 hsort hG
    have hcardR : ((Composition.mF F mp).card : ℝ) ≤
        (Nat.choose (F.card + mp - 1) mp : ℝ) := by exact_mod_cast hcard
    have hratio_le : ((Composition.mF F mp).card : ℝ) /
        (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ) ≤
        2 * ((3 * Real.exp 1 / (mp : ℝ)) ^ mp) := by
      have hden : 0 ≤ (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ) := by positivity
      have hstep : ((Composition.mF F mp).card : ℝ) /
          (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ) ≤
          (Nat.choose (F.card + mp - 1) mp : ℝ) /
            (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ) :=
        div_le_div_of_nonneg_right hcardR hden
      exact hstep.trans hobstr
    have hcovHere : C_cov n * (Real.log (p : ℝ)) ^ (-(cl + ep)) ≤
        ((Composition.mF F mp).card : ℝ) /
          (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ) := by
      have hcl1' : (1 : ℝ) ≤ clow n := by simpa [cl] using hcl1
      have hb : (0 : ℝ) + max 1 (clow n) + eps n = cl + ep := by
        dsimp [cl, ep]
        rw [zero_add, max_eq_right hcl1']
      simpa [F, Xp, mp, hb, cl, ep, max_eq_right hcl1'] using hcovM
    have hcovPos : 0 < C_cov n * (Real.log (p : ℝ)) ^ (-(cl + ep)) := by
      have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hpR
      exact mul_pos (hC_cov n) (Real.rpow_pos_of_pos hlogp _)
    have hratioPos : 0 < ((Composition.mF F mp).card : ℝ) /
        (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ) :=
      lt_of_lt_of_le hcovPos hcovHere
    have hlogCov : Real.log (C_cov n * (Real.log (p : ℝ)) ^ (-(cl + ep))) ≤
        Real.log (((Composition.mF F mp).card : ℝ) /
          (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ)) :=
      Real.log_le_log hcovPos hcovHere
    have hlogCovEq : Real.log (C_cov n * (Real.log (p : ℝ)) ^ (-(cl + ep))) =
        Real.log (C_cov n) - (cl + ep) * nlL p := by
      have hpR : (0 : ℝ) < (p : ℝ) := by positivity
      have hlogp : 0 < Real.log (p : ℝ) := by
        apply Real.log_pos
        exact_mod_cast (by omega : 1 < p)
      rw [Real.log_mul (hC_cov n).ne' (Real.rpow_pos_of_pos hlogp _).ne',
        Real.log_rpow hlogp]
      unfold nlL
      ring
    have hlowerLog : -c - δ ≤
        Real.log (((Composition.mF F mp).card : ℝ) /
          (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ)) / nlL p := by
      have hkey : -c - δ ≤ Real.log (C_cov n) / nlL p - (cl + ep) := by
        have hclEq : cl = c + ep := by dsimp [cl, ep, clow]
        nlinarith [hlogC, hep_le]
      calc -c - δ
          ≤ Real.log (C_cov n) / nlL p - (cl + ep) := hkey
        _ = Real.log (C_cov n * (Real.log (p : ℝ)) ^ (-(cl + ep))) / nlL p := by
          rw [hlogCovEq]
          field_simp [hLne]
        _ ≤ Real.log (((Composition.mF F mp).card : ℝ) /
            (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ)) / nlL p :=
          div_le_div_of_nonneg_right hlogCov hLpos.le
    have hlogRatioLe : Real.log (((Composition.mF F mp).card : ℝ) /
        (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ)) ≤
        Real.log (2 * ((3 * Real.exp 1 / (mp : ℝ)) ^ mp)) :=
      Real.log_le_log hratioPos hratio_le
    have hupperLog : Real.log (((Composition.mF F mp).card : ℝ) /
        (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ)) / nlL p ≤
        -c + δ :=
      (div_le_div_of_nonneg_right hlogRatioLe hLpos.le).trans hbound
    refine ⟨hgood, ?_⟩
    dsimp only
    have hlower' : -c - δ ≤
        Real.log (((Composition.mF
          (M4Core.dilatedIntervalPoints A B p 1
            (Nat.floor ((p : ℝ) ^ (1 / (Nat.floor (c * Real.log (Real.log (p : ℝ)) /
              Real.log (Real.log (Real.log (p : ℝ)))) : ℝ))))) 
          (Nat.floor (c * Real.log (Real.log (p : ℝ)) /
            Real.log (Real.log (Real.log (p : ℝ)))))).card : ℝ) /
          (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ)) /
          Real.log (Real.log (p : ℝ)) := by
      simpa [mp, Xp, F, nlL, nlL3] using hlowerLog
    have hupper' : Real.log (((Composition.mF
          (M4Core.dilatedIntervalPoints A B p 1
            (Nat.floor ((p : ℝ) ^ (1 / (Nat.floor (c * Real.log (Real.log (p : ℝ)) /
              Real.log (Real.log (Real.log (p : ℝ)))) : ℝ))))) 
          (Nat.floor (c * Real.log (Real.log (p : ℝ)) /
            Real.log (Real.log (Real.log (p : ℝ)))))).card : ℝ) /
          (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ)) /
          Real.log (Real.log (p : ℝ)) ≤ -c + δ := by
      simpa [mp, Xp, F, nlL, nlL3] using hupperLog
    rw [abs_le]
    constructor <;> linarith

  obtain ⟨Pfinal, hPfinal⟩ := Filter.eventually_atTop.1 hbody
  exact ⟨Pfinal, fun p hpS hpP hpfact => hPfinal p hpP hpS hpfact⟩
end EllipticCoverage.M4Capstone
