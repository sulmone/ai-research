-- SPDX-License-Identifier: Apache-2.0
module

public import EllipticCoverage.M4Capstone.MainAndExtraTheorems

@[expose] public section

namespace EllipticCoverage.M4Capstone

open scoped BigOperators
open Filter
open Classical
open EllipticCoverage.M4Core
open EllipticCoverage.Composition

set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

/-! ## Elementary auxiliary bounds -/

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

private lemma pow_one_sub_ge_of_mul_le {δ c : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hc2 : c ≤ 2) (hδ : (n : ℝ) * δ ≤ c) :
    1 - c ≤ (1 - δ) ^ n := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hδle : δ ≤ c := by
    have hpos : (0 : ℝ) < (n : ℝ) := by positivity
    nlinarith
  have hge : (-1 : ℝ) ≤ 1 - δ := by
    linarith
  have hb := one_add_mul_sub_le_pow hge n
  have hsimpl : 1 + (n : ℝ) * ((1 - δ) - 1) = 1 - (n : ℝ) * δ := by ring
  rw [hsimpl] at hb
  linarith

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

private lemma tendsto_lT_local : Tendsto lT atTop atTop :=
  Real.tendsto_log_atTop.comp
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)

private lemma tendsto_lL_local : Tendsto lL atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_lT_local

private lemma tendsto_loglog_local :
    Tendsto (fun P : ℕ => Real.log (Real.log (P : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma eventually_lT_rpow_ge (a c : ℝ) (ha : 0 < a) :
    ∀ᶠ P : ℕ in atTop, c ≤ (lT P) ^ a :=
  (tendsto_rpow_atTop ha).comp tendsto_lT_local |>.eventually_ge_atTop c

private lemma X_minus_le_X_plus_local (P m : ℕ) : X_minus P m ≤ X_plus P m := by
  unfold X_minus X_plus
  apply Nat.floor_mono
  have hcast : (P : ℝ) ≤ ((2 * P : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_mul_of_pos_left P (by norm_num))
  exact Real.rpow_le_rpow (by positivity) hcast (by positivity)

/-! ## A very weak polynomial-times-logarithm bound -/

private lemma D_term_le_exp {D : ℝ} (hD : 1 ≤ D) {m : ℕ} (hm : 2 ≤ m) :
    D ^ (2 * (m + 1)) * (2 * ((m : ℝ) + 1)) ^ (2 * (m + 1)) ≤
      Real.exp ((12 + 3 * Real.log D / Real.log 2) * (m : ℝ) * Real.log (m : ℝ)) := by
  set r : ℕ := m + 1 with hr
  have hbase : 2 * ((m : ℝ) + 1) = 2 * (r : ℝ) := by
    rw [hr]
    push_cast
    ring
  rw [hbase]
  have hr3 : (3 : ℝ) ≤ (r : ℝ) := by
    rw [hr]
    exact_mod_cast (by omega : 3 ≤ m + 1)
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hDpos : (0 : ℝ) < D := lt_of_lt_of_le zero_lt_one hD
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
  have hbasepos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  have hprodpos : (0 : ℝ) <
      D ^ (2 * r) * (2 * (r : ℝ)) ^ (2 * r) := by positivity
  refine (Real.log_le_iff_le_exp hprodpos).mp ?_
  have hlogmulD : Real.log (D ^ (2 * r)) = (2 * (r : ℝ)) * Real.log D := by
    rw [Real.log_pow]
    push_cast
    ring
  have hlogmulB : Real.log ((2 * (r : ℝ)) ^ (2 * r)) =
      (2 * (r : ℝ)) * Real.log (2 * (r : ℝ)) := by
    rw [Real.log_pow]
    push_cast
    ring
  rw [Real.log_mul (pow_ne_zero _ hDpos.ne') (pow_ne_zero _ hbasepos.ne'),
    hlogmulD, hlogmulB]
  have h2r_le_3m : 2 * (r : ℝ) ≤ 3 * (m : ℝ) := by
    rw [hr]
    push_cast
    nlinarith
  have h2r_le_m3 : 2 * (r : ℝ) ≤ (m : ℝ) ^ 3 := by
    have hm2sq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hm3 : (m : ℝ) ^ 3 = (m : ℝ) * (m : ℝ) ^ 2 := by ring
    rw [hm3]
    nlinarith [mul_le_mul_of_nonneg_left hm2sq hmpos.le]
  have hlog2r_le : Real.log (2 * (r : ℝ)) ≤ 3 * Real.log (m : ℝ) := by
    have hm3pos : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
    have hle := Real.log_le_log hbasepos h2r_le_m3
    have hlogm3 : Real.log ((m : ℝ) ^ 3) = 3 * Real.log (m : ℝ) := by
      rw [Real.log_pow]
      norm_num
    simpa [hlogm3] using hle
  have htermD : (2 * (r : ℝ)) * Real.log D ≤
      (3 * Real.log D / Real.log 2) * (m : ℝ) * Real.log (m : ℝ) := by
    have h1 : (2 * (r : ℝ)) * Real.log D ≤ (3 * (m : ℝ)) * Real.log D :=
      mul_le_mul_of_nonneg_right h2r_le_3m hlogD
    have h2 : (3 * (m : ℝ)) * Real.log D ≤
        (3 * Real.log D / Real.log 2) * (m : ℝ) * Real.log (m : ℝ) := by
      have hlogm_ge : Real.log 2 ≤ Real.log (m : ℝ) := by
        exact Real.log_le_log (by norm_num) hmR
      have hcoef : 0 ≤ 3 * (m : ℝ) * Real.log D / Real.log 2 := by positivity
      calc (3 * (m : ℝ)) * Real.log D =
          (3 * (m : ℝ) * Real.log D / Real.log 2) * Real.log 2 := by
            field_simp [hlog2pos.ne']
        _ ≤ (3 * (m : ℝ) * Real.log D / Real.log 2) * Real.log (m : ℝ) :=
            mul_le_mul_of_nonneg_left hlogm_ge hcoef
        _ = (3 * Real.log D / Real.log 2) * (m : ℝ) * Real.log (m : ℝ) := by ring
    exact h1.trans h2
  have htermB : (2 * (r : ℝ)) * Real.log (2 * (r : ℝ)) ≤ 9 * (m : ℝ) * Real.log (m : ℝ) := by
    have hlog2r_nonneg : 0 ≤ Real.log (2 * (r : ℝ)) :=
      Real.log_nonneg (by linarith)
    calc (2 * (r : ℝ)) * Real.log (2 * (r : ℝ))
        ≤ (3 * (m : ℝ)) * (3 * Real.log (m : ℝ)) :=
          mul_le_mul h2r_le_3m hlog2r_le hlog2r_nonneg (by positivity)
      _ = 9 * (m : ℝ) * Real.log (m : ℝ) := by ring
  nlinarith

private lemma eventually_product_le_X_minus (Kc : ℝ) (hKc : 0 < Kc)
    (D : ℝ) (hD : 1 ≤ D) :
    ∀ᶠ P : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ Kc * lL P →
        D ^ (2 * (m + 1)) * (2 * ((m : ℝ) + 1)) ^ (2 * (m + 1)) ≤
          (X_minus P m : ℝ) := by
  let C : ℝ := 12 + 3 * Real.log D / Real.log 2
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
    positivity
  have hexp := M4Core.eventually_exp_mul_log_div_X_minus_le_one Kc C hKc hCnonneg
  have hP1 : ∀ᶠ P : ℕ in atTop, 1 ≤ P := eventually_ge_atTop 1
  filter_upwards [hexp, hP1] with P hP hP1
  intro m hm hmK
  have hDterm := D_term_le_exp hD hm
  have hXmpos : (0 : ℝ) < (X_minus P m : ℝ) := by
    exact_mod_cast (M4Size.X_minus_pos hP1 (by omega : 1 ≤ m))
  have hratio := hP m hm hmK
  have hexp_le : Real.exp (C * (m : ℝ) * Real.log (m : ℝ)) ≤ (X_minus P m : ℝ) := by
    exact (div_le_one hXmpos).mp hratio
  exact hDterm.trans (by simpa [C] using hexp_le)

private lemma eventually_floor_condition (Kc : ℝ) (hKc : 0 < Kc) :
    ∀ᶠ P : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ Kc * lL P →
        2 * (m : ℝ) ≤ (P : ℝ) ^ (1 / (m : ℝ)) := by
  have hcore := M4Size.eventually_mesh_core Kc 0 hKc le_rfl
  have hTbig : ∀ᶠ P : ℕ in atTop, Kc / 4 ≤ lT P :=
    tendsto_lT_local.eventually (eventually_ge_atTop (Kc / 4))
  filter_upwards [hcore, hTbig] with P hcoreP hTbigP
  intro m hm hmK
  have hcorem := hcoreP.2 m hm hmK 1 le_rfl (by simp)
  obtain ⟨h8, _, _, _, hT2, _⟩ := hcorem
  have hT2' : (2 : ℝ) ≤ lT P := by simpa [lT] using hT2
  have hTpos : (0 : ℝ) < lT P := by linarith
  have hTge1 : (1 : ℝ) ≤ lT P := by linarith
  have hLlT : lL P ≤ lT P := by
    dsimp [lL]
    exact Real.log_le_self hTpos.le
  have hmK' : (m : ℝ) ≤ Kc * lT P := hmK.trans (mul_le_mul_of_nonneg_left hLlT hKc.le)
  have h2m : 2 * (m : ℝ) ≤ 8 * (lT P) ^ 2 := by
    have h2Kc : 2 * Kc ≤ 8 * lT P := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hmK' (by norm_num : (0 : ℝ) ≤ 2),
      mul_le_mul_of_nonneg_right h2Kc hTpos.le]
  have hXle : (X_minus P m : ℝ) ≤ (P : ℝ) ^ (1 / (m : ℝ)) := by
    dsimp [X_minus]
    exact Nat.floor_le (by positivity)
  exact h2m.trans (h8.trans hXle)

private lemma eventually_ratio_bound (Kc : ℝ) (hKc : 0 < Kc) :
    ∀ᶠ P : ℕ in atTop,
      ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ Kc * lL P →
        ((X_plus P m : ℝ) / (X_minus P m : ℝ)) ^ (2 * (m + 1)) ≤ 16 := by
  have hquarter := M4Core.eventually_two_mul_add_one_le_quarter_X_minus Kc hKc
  filter_upwards [hquarter] with P hquarterP
  intro m hm hmK
  exact M4Core.ratio_bound_of_large_X_minus P m hm (hquarterP m hm hmK)

/-! ## The extra-range energy-bad fraction -/

set_option maxHeartbeats 3000000 in
private lemma dyadicBadFinset_card_eq_blockBadCount (E : Set ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (M4Size.dyadicBadFinset E k).card = M3DensityAssembly.blockBadCount E k := by
  classical
  rw [M4Size.blockBadCount_eq_card_sdiff]
  congr 1
  ext p
  simp only [M4Size.dyadicBadFinset, Finset.mem_filter, M3Final.mem_dyadicBlock,
    Finset.mem_sdiff, M3DensityAssembly.mem_primesInUpTo, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hPle, hPlt, hpp, hpne2⟩, hpE⟩
    have hk2 : 2 ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
    have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
    have hPlt' : p < 2 ^ (k + 1) := by simpa [hpow] using hPlt
    refine ⟨⟨⟨?_, le_of_lt hPlt'⟩, hpp, hpE⟩, ?_⟩
    · omega
    · rintro ⟨⟨-, hpN⟩, -, -⟩
      have hpEq : p = 2 ^ k := by omega
      by_cases hk1 : k = 1
      · have hp2 : p = 2 := by simpa [hk1] using hpEq
        exact hpne2 hp2
      · have hk2' : 2 ≤ k := by omega
        rw [hpEq] at hpp
        exact (Nat.Prime.not_prime_pow hk2') hpp
  · rintro ⟨⟨⟨hp1, hpN⟩, hpp, hpE⟩, hpnot⟩
    have hk2 : 2 ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
    have hpow : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
    have hpN' : p ≤ 2 * 2 ^ k := by simpa [hpow] using hpN
    have hne : p ≠ 2 ^ (k + 1) := by
      intro h
      subst h
      exact (Nat.Prime.not_prime_pow (by omega : 2 ≤ k + 1)) hpp
    have hne' : p ≠ 2 * 2 ^ k := by simpa [hpow] using hne
    have hPlt : p < 2 * 2 ^ k := lt_of_le_of_ne hpN' hne'
    have hPgt : 2 ^ k < p := by
      by_contra hle
      push Not at hle
      exact hpnot ⟨⟨hp1, hle⟩, hpp, hpE⟩
    have hpne2 : p ≠ 2 := by omega
    exact ⟨⟨le_of_lt hPgt, hPlt, hpp, hpne2⟩, hpE⟩

private lemma eventually_sq_lL_le_lT_rpow (η : ℝ) (hη : 0 < η) :
    ∀ᶠ P : ℕ in atTop, (lL P) ^ 2 ≤ (lT P) ^ (η / 2) := by
  have hη4 : 0 < η / 4 := by positivity
  have hlittle := (isLittleO_log_rpow_atTop hη4).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hbound : ∀ᶠ y : ℝ in atTop, Real.log y ≤ y ^ (η / 4) := by
    filter_upwards [hlittle, Filter.eventually_ge_atTop (1 : ℝ)] with y hy hy1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hy1)] at hy
    have habs : |y ^ (η / 4)| = y ^ (η / 4) := by
      apply abs_of_nonneg
      exact Real.rpow_nonneg (by positivity) _
    calc Real.log y ≤ 1 * |y ^ (η / 4)| := hy
      _ = y ^ (η / 4) := by rw [one_mul, habs]
  have hcomp := tendsto_lT_local.eventually hbound
  have hL1 : ∀ᶠ P : ℕ in atTop, (1 : ℝ) ≤ lL P :=
    tendsto_lL_local.eventually (Filter.eventually_ge_atTop 1)
  have hTpos : ∀ᶠ P : ℕ in atTop, 0 < lT P :=
    tendsto_lT_local.eventually (Filter.eventually_gt_atTop 0)
  filter_upwards [hcomp, hL1, hTpos] with P hP hL hT
  have hlog : lL P ≤ (lT P) ^ (η / 4) := by
    simpa [lL, Function.comp] using hP
  have hsq : (lL P) ^ 2 ≤ ((lT P) ^ (η / 4)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hlog 2
  have hpow : ((lT P) ^ (η / 4)) ^ 2 = (lT P) ^ (η / 2) := by
    rw [← Real.rpow_mul_natCast hT.le]
    congr 1
    ring
  rwa [hpow] at hsq

private lemma tendsto_two_pow_local : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
  tendsto_atTop_mono (fun k => Nat.le_of_lt k.lt_two_pow_self) tendsto_id

private lemma tendsto_floor_lL_sq_mul_lT_rpow_neg
    (Kc : ℝ) (hKc : 0 < Kc) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun k : ℕ =>
      ((Nat.floor (Kc * lL (2 ^ k)) : ℝ) + 1) ^ 2 *
        (lT (2 ^ k)) ^ (-η)) atTop (nhds 0) := by
  have hTend : Tendsto (fun k : ℕ => lT (2 ^ k)) atTop atTop :=
    tendsto_lT_local.comp tendsto_two_pow_local
  have hsq : ∀ᶠ k : ℕ in atTop,
      (lL (2 ^ k)) ^ 2 ≤ (lT (2 ^ k)) ^ (η / 2) :=
    tendsto_two_pow_local.eventually (eventually_sq_lL_le_lT_rpow η hη)
  have hL1 : ∀ᶠ k : ℕ in atTop, (1 : ℝ) ≤ lL (2 ^ k) :=
    tendsto_two_pow_local.eventually
      (tendsto_lL_local.eventually (Filter.eventually_ge_atTop 1))
  have hTpos : ∀ᶠ k : ℕ in atTop, 0 < lT (2 ^ k) :=
    hTend.eventually (Filter.eventually_gt_atTop 0)
  have hupper : ∀ᶠ k : ℕ in atTop,
      ((Nat.floor (Kc * lL (2 ^ k)) : ℝ) + 1) ^ 2 *
        (lT (2 ^ k)) ^ (-η) ≤
      ((Kc + 2) ^ 2) * (lT (2 ^ k)) ^ (-(η / 2)) := by
    filter_upwards [hsq, hL1, hTpos] with k hsqk hL1k hTk
    have hLnonneg : 0 ≤ lL (2 ^ k) := by linarith
    have hxnonneg : 0 ≤ Kc * lL (2 ^ k) := mul_nonneg hKc.le hLnonneg
    have hfloorle : (Nat.floor (Kc * lL (2 ^ k)) : ℝ) + 1 ≤ Kc * lL (2 ^ k) + 2 := by
      have hfl := Nat.floor_le hxnonneg
      linarith
    have hnonneg1 : 0 ≤ (Nat.floor (Kc * lL (2 ^ k)) : ℝ) + 1 := by positivity
    have hle2 : Kc * lL (2 ^ k) + 2 ≤ (Kc + 2) * lL (2 ^ k) := by
      nlinarith
    have hsq3 : ((Nat.floor (Kc * lL (2 ^ k)) : ℝ) + 1) ^ 2 ≤
        (Kc * lL (2 ^ k) + 2) ^ 2 :=
      pow_le_pow_left₀ hnonneg1 hfloorle 2
    have hsq2 : (Kc * lL (2 ^ k) + 2) ^ 2 ≤ ((Kc + 2) * lL (2 ^ k)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle2 2
    have hsqle : ((Nat.floor (Kc * lL (2 ^ k)) : ℝ) + 1) ^ 2 ≤
        (Kc + 2) ^ 2 * (lL (2 ^ k)) ^ 2 := by
      calc ((Nat.floor (Kc * lL (2 ^ k)) : ℝ) + 1) ^ 2
          ≤ (Kc * lL (2 ^ k) + 2) ^ 2 := hsq3
        _ ≤ ((Kc + 2) * lL (2 ^ k)) ^ 2 := hsq2
        _ = (Kc + 2) ^ 2 * (lL (2 ^ k)) ^ 2 := by ring
    have hpow : (lT (2 ^ k)) ^ (η / 2) * (lT (2 ^ k)) ^ (-η) =
        (lT (2 ^ k)) ^ (-(η / 2)) := by
      rw [← Real.rpow_add hTk]
      congr 1
      ring
    calc ((Nat.floor (Kc * lL (2 ^ k)) : ℝ) + 1) ^ 2 *
          (lT (2 ^ k)) ^ (-η)
        ≤ ((Kc + 2) ^ 2 * (lL (2 ^ k)) ^ 2) * (lT (2 ^ k)) ^ (-η) :=
          mul_le_mul_of_nonneg_right hsqle (Real.rpow_nonneg hTk.le _)
      _ = (Kc + 2) ^ 2 * ((lL (2 ^ k)) ^ 2 * (lT (2 ^ k)) ^ (-η)) := by ring
      _ ≤ (Kc + 2) ^ 2 * ((lT (2 ^ k)) ^ (η / 2) * (lT (2 ^ k)) ^ (-η)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsqk (Real.rpow_nonneg hTk.le _))
            (by positivity)
      _ = (Kc + 2) ^ 2 * (lT (2 ^ k)) ^ (-(η / 2)) := by rw [hpow]
  have hlim : Tendsto (fun k : ℕ => (lT (2 ^ k)) ^ (-(η / 2))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < η / 2)).comp hTend
  have hlim' : Tendsto
      (fun k : ℕ => ((Kc + 2) ^ 2) * (lT (2 ^ k)) ^ (-(η / 2)))
      atTop (nhds 0) := by
    simpa using hlim.const_mul ((Kc + 2) ^ 2)
  have hnonneg : ∀ᶠ k : ℕ in atTop,
      0 ≤ ((Nat.floor (Kc * lL (2 ^ k)) : ℝ) + 1) ^ 2 *
        (lT (2 ^ k)) ^ (-η) := by
    filter_upwards [hTpos] with k hTk
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hTk.le _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim' hnonneg hupper

private lemma extra_energy_bad_fraction
    {A B : ℤ} (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {D_E : ℝ} (hD_E : 1 ≤ D_E)
    (hChar0 : ∀ (u m X : ℕ), 1 ≤ u → 2 ≤ m → 1 ≤ X → u ^ 2 ≤ X →
      ((EllipticCoverage.M4Char0.charZeroAbscissaTuples
        (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card : ℝ) ≤
        D_E ^ (2 * m) * (X : ℝ) ^ m *
          (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
            (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))))
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    Tendsto
      (fun k : ℕ =>
        (M3DensityAssembly.blockBadCount (extraEnergyBadSet A B K 1 ε) k : ℝ) /
          (M3DensityAssembly.blockPrimeCount k : ℝ))
      atTop (nhds 0) := by
  classical
  obtain ⟨C₀, D, hC₀, hD, P₀, hpropRaw⟩ :=
    EllipticCoverage.M4Energy.prop_dyadic_energy_of_charZero A B hΔ D_E hD_E hChar0
  let C₀' : ℝ := max C₀ 1
  have hC₀' : 0 < C₀' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₀'1 : 1 ≤ C₀' := le_max_right _ _
  have hprop : ∀ (P m u X : ℕ), P₀ ≤ P → 2 ≤ m → 1 ≤ u → 1 ≤ X → X < P → u ^ 2 ≤ X →
      0 < (goodPrimes A B P u).card ∧
      (1 / ((goodPrimes A B P u).card : ℝ)) *
        ∑ p ∈ (goodPrimes A B P u).attach,
          (letI : Fact p.1.Prime :=
             ⟨(M3Final.mem_dyadicBlock.mp (mem_goodPrimes.mp p.2).1).2.2.1⟩
           (M4Core.additiveEnergy (M4Core.dilatedIntervalPoints A B p.1 u X) m : ℝ)) ≤
        C₀' * ((X : ℝ) ^ m * D ^ (2 * m) *
          (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
            (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))) +
          (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
            Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
    intro P m u X hPP₀ hm hu hX hXP hu2X
    have h := hpropRaw P m u X hPP₀ hm hu hX hXP hu2X
    refine ⟨h.1, ?_⟩
    have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hlog2X : 0 ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_nonneg (by nlinarith)
    have hPpos : (0 : ℝ) < (P : ℝ) := by
      have hP0 : 0 < P := by omega
      exact_mod_cast hP0
    have hbrk_nonneg : 0 ≤ (X : ℝ) ^ m * D ^ (2 * m) *
          (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
            (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))) +
          (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
            Real.log (2 * (X : ℝ)) / (P : ℝ) := by
      apply add_nonneg
      · positivity
      · have h1 : 0 ≤ (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) := by positivity
        have h3 : 0 ≤ (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
            Real.log (2 * (X : ℝ)) := mul_nonneg h1 hlog2X
        have h4 : 0 ≤ ((m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
            Real.log (2 * (X : ℝ))) / (P : ℝ) := div_nonneg h3 hPpos.le
        simpa [mul_assoc] using h4
    have hmul : C₀ * ((X : ℝ) ^ m * D ^ (2 * m) *
          (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
            (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))) +
          (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
            Real.log (2 * (X : ℝ)) / (P : ℝ)) ≤
        C₀' * ((X : ℝ) ^ m * D ^ (2 * m) *
          (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
            (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))) +
          (m : ℝ) * (16 : ℝ) ^ m * (X : ℝ) ^ (2 * m) *
            Real.log (2 * (X : ℝ)) / (P : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ hbrk_nonneg
      exact le_max_left _ _
    exact h.2.trans hmul
  let Kc : ℝ := K + 2
  have hKc : 0 < Kc := by dsimp [Kc]; linarith
  have hKcK : K + 1 ≤ Kc := by dsimp [Kc]; linarith
  have hcoreEv := M4Size.eventually_mesh_core Kc 0 hKc le_rfl
  have hfloorEv := eventually_floor_condition Kc hKc
  have hratioEv := eventually_ratio_bound Kc hKc
  have hprodEv := eventually_product_le_X_minus Kc hKc D hD
  let c0 : ℝ := 4097 * (1 / 2 : ℝ) ^ (2 + ε)
  have hc0pos : 0 < c0 := by dsimp [c0]; positivity
  have htermEv : ∀ᶠ P : ℕ in atTop,
      (32 : ℝ) ≤ c0 * (lT P) ^ (ε / 2) := by
    have h := eventually_lT_rpow_ge (ε / 2) (32 / c0) (by positivity)
    filter_upwards [h] with P hP
    calc (32 : ℝ) = c0 * (32 / c0) := by field_simp [hc0pos.ne']
      _ ≤ c0 * (lT P) ^ (ε / 2) := mul_le_mul_of_nonneg_left hP hc0pos.le
  have hKcL2Ev : ∀ᶠ P : ℕ in atTop, (2 : ℝ) ≤ Kc * lL P := by
    have h := tendsto_lL_local.eventually (eventually_ge_atTop (2 / Kc))
    filter_upwards [h] with P hP
    calc (2 : ℝ) = Kc * (2 / Kc) := by field_simp [hKc.ne']
      _ ≤ Kc * lL P := mul_le_mul_of_nonneg_left hP hKc.le
  have hP₀Ev : ∀ᶠ P : ℕ in atTop, P₀ ≤ P := eventually_ge_atTop P₀
  have hT1Ev : ∀ᶠ P : ℕ in atTop, 1 ≤ lT P :=
    tendsto_lT_local.eventually (eventually_ge_atTop 1)
  have hgoodposEv : ∀ᶠ P : ℕ in atTop, P₀ ≤ P → 400000 ≤ P →
      0 < ((goodPrimes A B P 1).card : ℝ) := by
    filter_upwards [hcoreEv, hKcL2Ev, hT1Ev] with P hcore hKcL2 hT1
    intro hPP₀ hPbig
    have hcorem2 := hcore.2 2 le_rfl hKcL2 1 le_rfl (by simp)
    obtain ⟨_, _, _, hXpP, _, hXm1⟩ := hcorem2
    have hXple : X_minus P 2 ≤ X_plus P 2 :=
      X_minus_le_X_plus_local P 2
    have hXp1 : 1 ≤ X_plus P 2 := hXm1.trans hXple
    have h := hprop P 2 1 (X_plus P 2) hPP₀ le_rfl le_rfl hXp1 hXpP (by simpa using hXp1)
    exact_mod_cast h.1
  have hrawEv : ∀ᶠ P : ℕ in atTop, P₀ ≤ P → 400000 ≤ P →
      ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ Kc * lL P →
        (1 / ((goodPrimes A B P 1).card : ℝ)) *
          ∑ q ∈ (goodPrimes A B P 1).attach,
            (letI : Fact q.1.Prime :=
               ⟨(M3Final.mem_dyadicBlock.mp (mem_goodPrimes.mp q.2).1).2.2.1⟩
             (additiveEnergy (dilatedIntervalPoints A B q.1 1 (X_plus P m)) (m + 1) : ℝ) /
              (X_minus P m : ℝ) ^ (2 * (m + 1))) ≤
          ((1 / 2) ^ (2 + ε) * (16 : ℝ) ^ (m + 1) * (lT P) ^ (1 + ε) / (P : ℝ)) *
            (C₀' * (4097 * ((m : ℝ) + 1) * (lT P) ^ (-(ε / 2)))) := by
    filter_upwards [hcoreEv, hfloorEv, hratioEv, hprodEv, htermEv, hT1Ev]
      with P hcore hfloor hratio hprod hterm hT1
    intro hPP₀ hPbig m hm2 hmK
    let r : ℕ := m + 1
    have hr : (r : ℕ) = m + 1 := rfl
    have hrge3 : (3 : ℝ) ≤ (r : ℝ) := by
      dsimp [r]
      exact_mod_cast (by omega : 3 ≤ m + 1)
    have hcorem := hcore.2 m hm2 hmK 1 le_rfl (by simp)
    obtain ⟨_, _, _, hXpP, _, hXm1⟩ := hcorem
    have hXple : X_minus P m ≤ X_plus P m :=
      X_minus_le_X_plus_local P m
    have hXp1 : 1 ≤ X_plus P m := hXm1.trans hXple
    have hXmpos : (0 : ℝ) < (X_minus P m : ℝ) := by
      exact_mod_cast (by omega : 0 < X_minus P m)
    have hXpnonneg : (0 : ℝ) ≤ (X_plus P m : ℝ) := by positivity
    have hPpos : (0 : ℝ) < (P : ℝ) := by positivity
    have hTpos : (0 : ℝ) < lT P := lt_of_lt_of_le zero_lt_one hT1
    have hpropP := (hprop P r 1 (X_plus P m) hPP₀ (by omega) le_rfl hXp1 hXpP
      (by simpa using hXp1)).2
    have hdf := doubleFactorial_odd_le r
    have hXproot1 : (1 : ℝ) ≤ (X_plus P m : ℝ) ^ (1 / 48 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hXp1) (by norm_num)
    have hXsmall : (X_plus P m : ℝ) ^ (-(1 / 48 : ℝ)) ≤ 1 := by
      have hrootpos : 0 < (X_plus P m : ℝ) ^ (1 / 48 : ℝ) :=
        Real.rpow_pos_of_pos (by positivity) _
      have h := (div_le_one hrootpos).mpr hXproot1
      rw [Real.rpow_neg hXpnonneg]
      simpa [one_div] using h
    have hbase1 : (1 : ℝ) ≤ 2 * (r : ℝ) := by linarith
    have hpowle : (2 * (r : ℝ)) ^ r ≤ (2 * (r : ℝ)) ^ (2 * r) := by
      exact pow_le_pow_right₀ hbase1 (by nlinarith)
    have hbr : ((Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) +
        (2 * (r : ℝ)) ^ (2 * r) * (X_plus P m : ℝ) ^ (-(1 / 48 : ℝ)) ≤
        2 * (2 * (r : ℝ)) ^ (2 * r) := by
      calc ((Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) +
          (2 * (r : ℝ)) ^ (2 * r) * (X_plus P m : ℝ) ^ (-(1 / 48 : ℝ))
          ≤ (2 * (r : ℝ)) ^ r +
            (2 * (r : ℝ)) ^ (2 * r) * 1 := by
            apply add_le_add hdf
            exact mul_le_mul_of_nonneg_left hXsmall (by positivity)
        _ ≤ (2 * (r : ℝ)) ^ (2 * r) + (2 * (r : ℝ)) ^ (2 * r) := by
            exact add_le_add hpowle (by simp)
        _ = 2 * (2 * (r : ℝ)) ^ (2 * r) := by ring
    have hrr_nonneg : 0 ≤ (X_plus P m : ℝ) / (X_minus P m : ℝ) :=
      div_nonneg hXpnonneg hXmpos.le
    let s : ℝ := ((X_plus P m : ℝ) / (X_minus P m : ℝ)) ^ r
    have hs_nonneg : 0 ≤ s := pow_nonneg hrr_nonneg r
    have hs2 : s ^ 2 = ((X_plus P m : ℝ) / (X_minus P m : ℝ)) ^ (2 * r) := by
      dsimp [s]
      rw [pow_two, ← pow_add]
      congr 1
      ring
    have hs2le : s ^ 2 ≤ 16 := by
      rw [hs2]
      exact hratio m hm2 hmK
    have hratio_pow : s ≤ 4 := by
      nlinarith [sq_nonneg (s - 4), hs2le]
    have hlogXp : Real.log (2 * (X_plus P m : ℝ)) ≤ lT P := by
      have hXpP' : (X_plus P m : ℝ) < (P : ℝ) := by exact_mod_cast hXpP
      have hlt : 2 * (X_plus P m : ℝ) < 2 * (P : ℝ) := by nlinarith
      have h := Real.log_le_log (by positivity) hlt.le
      simpa [lT] using h
    have hXm_pow : (1 / 2) * (P : ℝ) ≤ (X_minus P m : ℝ) ^ m := by
      have h := floor_rpow_pow_ge_half (a := (P : ℝ)) (by positivity) hm2 (hfloor m hm2 hmK)
      simpa [X_minus] using h
    have hAdiv :
        ((X_plus P m : ℝ) ^ r * D ^ (2 * r) *
            (((Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) +
              (2 * (r : ℝ)) ^ (2 * r) * (X_plus P m : ℝ) ^ (-(1 / 48 : ℝ)))) /
          (X_minus P m : ℝ) ^ (2 * r) ≤ 16 / (P : ℝ) := by
      have hXmden : 0 < (X_minus P m : ℝ) ^ (2 * r) := pow_pos hXmpos _
      have hprod' := hprod m hm2 hmK
      have hDterm : D ^ (2 * r) * (2 * (r : ℝ)) ^ (2 * r) ≤
          (X_minus P m : ℝ) := by
        simpa [r] using hprod'
      have hstep :
          ((X_plus P m : ℝ) ^ r * D ^ (2 * r) *
              (((Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) +
                (2 * (r : ℝ)) ^ (2 * r) * (X_plus P m : ℝ) ^ (-(1 / 48 : ℝ)))) /
            (X_minus P m : ℝ) ^ (2 * r)
          ≤ ((X_plus P m : ℝ) ^ r * D ^ (2 * r) *
              (2 * (2 * (r : ℝ)) ^ (2 * r))) /
            (X_minus P m : ℝ) ^ (2 * r) := by
        gcongr
      have hpowexpr :
          (X_plus P m : ℝ) ^ r / (X_minus P m : ℝ) ^ (2 * r) =
            ((X_plus P m : ℝ) / (X_minus P m : ℝ)) ^ r /
              (X_minus P m : ℝ) ^ r := by
        rw [div_pow, div_div, ← pow_add]
        congr 1
        ring
      have hratio_pow' : ((X_plus P m : ℝ) / (X_minus P m : ℝ)) ^ r ≤ 4 := by
        simpa [s] using hratio_pow
      refine hstep.trans ?_
      calc ((X_plus P m : ℝ) ^ r * D ^ (2 * r) *
              (2 * (2 * (r : ℝ)) ^ (2 * r))) /
            (X_minus P m : ℝ) ^ (2 * r)
          = 2 * (D ^ (2 * r) * (2 * (r : ℝ)) ^ (2 * r)) *
              ((X_plus P m : ℝ) ^ r / (X_minus P m : ℝ) ^ (2 * r)) := by ring
        _ = 2 * (D ^ (2 * r) * (2 * (r : ℝ)) ^ (2 * r)) *
              (((X_plus P m : ℝ) / (X_minus P m : ℝ)) ^ r /
                (X_minus P m : ℝ) ^ r) := by rw [hpowexpr]
        _ ≤ 2 * (X_minus P m : ℝ) * (4 / (X_minus P m : ℝ) ^ r) := by
            have hden : 0 ≤ (X_minus P m : ℝ) ^ r := pow_nonneg hXmpos.le _
            have hc : 0 ≤ ((X_plus P m : ℝ) / (X_minus P m : ℝ)) ^ r /
                (X_minus P m : ℝ) ^ r :=
              div_nonneg (pow_nonneg hrr_nonneg _) hden
            have hb : 0 ≤ 2 * (X_minus P m : ℝ) := by positivity
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left hDterm (by norm_num))
              (div_le_div_of_nonneg_right hratio_pow' hden) hc hb
        _ = 8 / (X_minus P m : ℝ) ^ m := by
            field_simp [hXmpos.ne']
            rw [show r = m + 1 by rfl]
            ring
        _ ≤ 16 / (P : ℝ) := by
            rw [div_le_div_iff₀ (pow_pos hXmpos m) hPpos]
            nlinarith [hXm_pow]
    have hBdiv :
        ((r : ℝ) * (16 : ℝ) ^ r * (X_plus P m : ℝ) ^ (2 * r) *
            Real.log (2 * (X_plus P m : ℝ)) / (P : ℝ)) /
          (X_minus P m : ℝ) ^ (2 * r) ≤
        (r : ℝ) * (16 : ℝ) ^ (r + 1) * lT P / (P : ℝ) := by
      have hratio2 : ((X_plus P m : ℝ) ^ (2 * r) /
          (X_minus P m : ℝ) ^ (2 * r)) ≤ 16 := by
        rw [← div_pow]
        exact hratio m hm2 hmK
      have h := hratio2
      calc ((r : ℝ) * (16 : ℝ) ^ r * (X_plus P m : ℝ) ^ (2 * r) *
              Real.log (2 * (X_plus P m : ℝ)) / (P : ℝ)) /
            (X_minus P m : ℝ) ^ (2 * r)
          = ((r : ℝ) * (16 : ℝ) ^ r * Real.log (2 * (X_plus P m : ℝ)) / (P : ℝ)) *
              ((X_plus P m : ℝ) ^ (2 * r) / (X_minus P m : ℝ) ^ (2 * r)) := by ring
        _ ≤ ((r : ℝ) * (16 : ℝ) ^ r * lT P / (P : ℝ)) * 16 := by
            gcongr
        _ = (r : ℝ) * (16 : ℝ) ^ (r + 1) * lT P / (P : ℝ) := by
            rw [pow_succ]
            ring
    have hsum_eq :
        (1 / ((goodPrimes A B P 1).card : ℝ)) *
          ∑ q ∈ (goodPrimes A B P 1).attach,
            (letI : Fact q.1.Prime :=
               ⟨(M3Final.mem_dyadicBlock.mp (mem_goodPrimes.mp q.2).1).2.2.1⟩
             (additiveEnergy (dilatedIntervalPoints A B q.1 1 (X_plus P m)) (m + 1) : ℝ) /
              (X_minus P m : ℝ) ^ (2 * (m + 1))) =
        ((1 / ((goodPrimes A B P 1).card : ℝ)) *
          ∑ q ∈ (goodPrimes A B P 1).attach,
            (letI : Fact q.1.Prime :=
               ⟨(M3Final.mem_dyadicBlock.mp (mem_goodPrimes.mp q.2).1).2.2.1⟩
             (additiveEnergy (dilatedIntervalPoints A B q.1 1 (X_plus P m)) (m + 1) : ℝ))) /
          (X_minus P m : ℝ) ^ (2 * (m + 1)) := by
      rw [← Finset.sum_div]
      ring
    have hA := hAdiv
    have hB := hBdiv
    have hsplit : C₀' * ((X_plus P m : ℝ) ^ r * D ^ (2 * r) *
            (((Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) +
              (2 * (r : ℝ)) ^ (2 * r) * (X_plus P m : ℝ) ^ (-(1 / 48 : ℝ))) +
          (r : ℝ) * (16 : ℝ) ^ r * (X_plus P m : ℝ) ^ (2 * r) *
            Real.log (2 * (X_plus P m : ℝ)) / (P : ℝ)) /
        (X_minus P m : ℝ) ^ (2 * r) =
        C₀' * (((X_plus P m : ℝ) ^ r * D ^ (2 * r) *
            (((Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) +
              (2 * (r : ℝ)) ^ (2 * r) * (X_plus P m : ℝ) ^ (-(1 / 48 : ℝ)))) /
          (X_minus P m : ℝ) ^ (2 * r) +
          ((r : ℝ) * (16 : ℝ) ^ r * (X_plus P m : ℝ) ^ (2 * r) *
            Real.log (2 * (X_plus P m : ℝ)) / (P : ℝ)) /
            (X_minus P m : ℝ) ^ (2 * r)) := by ring
    have hconst_le : C₀' * (16 / (P : ℝ) + (r : ℝ) * (16 : ℝ) ^ (r + 1) * lT P / (P : ℝ)) ≤
        ((1 / 2) ^ (2 + ε) * (16 : ℝ) ^ (m + 1) * (lT P) ^ (1 + ε) / (P : ℝ)) *
          (C₀' * (4097 * ((m : ℝ) + 1) * (lT P) ^ (-(ε / 2)))) := by
      have h16r1 : (1 : ℝ) ≤ (16 : ℝ) ^ r := by
        simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num : (1 : ℝ) ≤ 16) r
      have hA1 : (1 : ℝ) ≤ (r : ℝ) * (16 : ℝ) ^ r * lT P := by
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ r)
        calc (1 : ℝ) = (1 : ℝ) * (1 : ℝ) * (1 : ℝ) := by ring
          _ ≤ (r : ℝ) * (16 : ℝ) ^ r * lT P := by gcongr
      have hnum : 16 + (r : ℝ) * (16 : ℝ) ^ (r + 1) * lT P ≤
          c0 * (r : ℝ) * (16 : ℝ) ^ r * (lT P) ^ (1 + ε / 2) := by
        have hstep : 16 + (r : ℝ) * (16 : ℝ) ^ (r + 1) * lT P ≤
            32 * ((r : ℝ) * (16 : ℝ) ^ r * lT P) := by
          have hpow : (16 : ℝ) ^ (r + 1) = 16 * (16 : ℝ) ^ r := by
            rw [pow_succ]
            ring
          rw [hpow]
          nlinarith [hA1]
        have hterm' : (32 : ℝ) * lT P ≤ c0 * (lT P) ^ (ε / 2) * lT P :=
          mul_le_mul_of_nonneg_right hterm hTpos.le
        have hpoweq : (lT P) ^ (ε / 2) * lT P = (lT P) ^ (1 + ε / 2) := by
          rw [← Real.rpow_add_one hTpos.ne']
          congr 1
          ring
        calc 16 + (r : ℝ) * (16 : ℝ) ^ (r + 1) * lT P
            ≤ 32 * ((r : ℝ) * (16 : ℝ) ^ r * lT P) := hstep
          _ = ((32 : ℝ) * lT P) * ((r : ℝ) * (16 : ℝ) ^ r) := by ring
          _ ≤ (c0 * (lT P) ^ (ε / 2) * lT P) * ((r : ℝ) * (16 : ℝ) ^ r) := by
              exact mul_le_mul_of_nonneg_right hterm' (by positivity)
          _ = c0 * (r : ℝ) * (16 : ℝ) ^ r * ((lT P) ^ (ε / 2) * lT P) := by ring
          _ = c0 * (r : ℝ) * (16 : ℝ) ^ r * (lT P) ^ (1 + ε / 2) := by rw [hpoweq]
      have hpoweq2 : (lT P) ^ (1 + ε / 2) =
          (lT P) ^ (1 + ε) * (lT P) ^ (-(ε / 2)) := by
        rw [show (1 : ℝ) + ε / 2 = (1 + ε) + (-(ε / 2)) by ring,
          Real.rpow_add hTpos]
      calc C₀' * (16 / (P : ℝ) + (r : ℝ) * (16 : ℝ) ^ (r + 1) * lT P / (P : ℝ))
          = (C₀' / (P : ℝ)) * (16 + (r : ℝ) * (16 : ℝ) ^ (r + 1) * lT P) := by ring
        _ ≤ (C₀' / (P : ℝ)) * (c0 * (r : ℝ) * (16 : ℝ) ^ r * (lT P) ^ (1 + ε / 2)) := by
            exact mul_le_mul_of_nonneg_left hnum (by positivity)
        _ = ((1 / 2) ^ (2 + ε) * (16 : ℝ) ^ (m + 1) * (lT P) ^ (1 + ε) / (P : ℝ)) *
              (C₀' * (4097 * ((m : ℝ) + 1) * (lT P) ^ (-(ε / 2)))) := by
            rw [hpoweq2]
            dsimp [c0, r]
            field_simp [hPpos.ne', hTpos.ne', hK.ne']
            push_cast
            ring
    rw [hsum_eq]
    calc ((1 / ((goodPrimes A B P 1).card : ℝ)) *
          ∑ q ∈ (goodPrimes A B P 1).attach,
            (letI : Fact q.1.Prime :=
               ⟨(M3Final.mem_dyadicBlock.mp (mem_goodPrimes.mp q.2).1).2.2.1⟩
             (additiveEnergy (dilatedIntervalPoints A B q.1 1 (X_plus P m)) (m + 1) : ℝ))) /
          (X_minus P m : ℝ) ^ (2 * (m + 1))
      _ ≤ C₀' * ((X_plus P m : ℝ) ^ r * D ^ (2 * r) *
            (((Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) +
              (2 * (r : ℝ)) ^ (2 * r) * (X_plus P m : ℝ) ^ (-(1 / 48 : ℝ))) +
          (r : ℝ) * (16 : ℝ) ^ r * (X_plus P m : ℝ) ^ (2 * r) *
            Real.log (2 * (X_plus P m : ℝ)) / (P : ℝ)) /
          (X_minus P m : ℝ) ^ (2 * r) := by
          rw [div_le_div_iff_of_pos_right (pow_pos hXmpos (2 * r))]
          simpa [r, mul_assoc, mul_left_comm, mul_comm] using hpropP
      _ = C₀' * (((X_plus P m : ℝ) ^ r * D ^ (2 * r) *
            (((Nat.doubleFactorial (2 * r - 1) : ℕ) : ℝ) +
              (2 * (r : ℝ)) ^ (2 * r) * (X_plus P m : ℝ) ^ (-(1 / 48 : ℝ)))) /
          (X_minus P m : ℝ) ^ (2 * r) +
          ((r : ℝ) * (16 : ℝ) ^ r * (X_plus P m : ℝ) ^ (2 * r) *
            Real.log (2 * (X_plus P m : ℝ)) / (P : ℝ)) /
            (X_minus P m : ℝ) ^ (2 * r)) := hsplit
      _ ≤ C₀' * (16 / (P : ℝ) + (r : ℝ) * (16 : ℝ) ^ (r + 1) * lT P / (P : ℝ)) := by
          gcongr
      _ ≤ ((1 / 2) ^ (2 + ε) * (16 : ℝ) ^ (m + 1) * (lT P) ^ (1 + ε) / (P : ℝ)) *
          (C₀' * (4097 * ((m : ℝ) + 1) * (lT P) ^ (-(ε / 2)))) := hconst_le
  have hk1Ev : ∀ᶠ k : ℕ in atTop, 1 ≤ k := eventually_ge_atTop 1
  have hpowTop : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hcoreBlockEv := hpowTop.eventually hcoreEv
  have hKcL2BlockEv := hpowTop.eventually hKcL2Ev
  have hPbigEv : ∀ᶠ k : ℕ in atTop, 400000 ≤ 2 ^ k :=
    hpowTop.eventually (eventually_ge_atTop 400000)
  have hP₀blockEv : ∀ᶠ k : ℕ in atTop, P₀ ≤ 2 ^ k :=
    hpowTop.eventually hP₀Ev
  have hrawBlockEv : ∀ᶠ k : ℕ in atTop,
      400000 ≤ 2 ^ k ∧
      ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ Kc * lL (2 ^ k) →
        (1 / ((goodPrimes A B (2 ^ k) 1).card : ℝ)) *
          ∑ q ∈ (goodPrimes A B (2 ^ k) 1).attach,
            (letI : Fact q.1.Prime :=
               ⟨(M3Final.mem_dyadicBlock.mp (mem_goodPrimes.mp q.2).1).2.2.1⟩
             (additiveEnergy (dilatedIntervalPoints A B q.1 1 (X_plus (2 ^ k) m)) (m + 1) : ℝ) /
              (X_minus (2 ^ k) m : ℝ) ^ (2 * (m + 1))) ≤
          ((1 / 2) ^ (2 + ε) * (16 : ℝ) ^ (m + 1) * (lT (2 ^ k)) ^ (1 + ε) / ((2 ^ k : ℕ) : ℝ)) *
            (C₀' * (4097 * ((m : ℝ) + 1) * (lT (2 ^ k)) ^ (-(ε / 2)))) := by
    filter_upwards [hpowTop.eventually hrawEv, hPbigEv, hP₀blockEv] with k hraw hPbig hP₀
    refine ⟨hPbig, ?_⟩
    intro m hm2 hmK
    exact hraw hP₀ hPbig m hm2 hmK
  have hgoodposBlockEv : ∀ᶠ k : ℕ in atTop,
      0 < ((goodPrimes A B (2 ^ k) 1).card : ℝ) := by
    filter_upwards [hpowTop.eventually hgoodposEv, hPbigEv, hP₀blockEv] with k hgood hPbig hP₀
    exact hgood hP₀ hPbig
  have hLKBlockEv : ∀ᶠ k : ℕ in atTop,
      K ≤ Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) :=
    hpowTop.eventually (tendsto_loglog_local.eventually (eventually_ge_atTop K))
  obtain ⟨C_size, _, hfreq_size⟩ :=
    M4Size.dyadic_size_mesh_bad_fraction A B hΔ K 0 hK le_rfl
  have hle_ratio : ∀ᶠ k : ℕ in atTop,
      (M3DensityAssembly.blockBadCount (extraEnergyBadSet A B K 1 ε) k : ℝ) /
        (M3DensityAssembly.blockPrimeCount k : ℝ) ≤
        (M3DensityAssembly.blockBadCount (M4Size.sizeBadSet A B K 0 C_size) k : ℝ) /
          (M3DensityAssembly.blockPrimeCount k : ℝ) +
        (32768 * C₀' * (((Nat.floor (Kc * lL (2 ^ k)) : ℝ) + 1) ^ 2)) *
          (lT (2 ^ k)) ^ (-(ε / 2)) := by
    filter_upwards [hk1Ev, hcoreBlockEv, hLKBlockEv, hrawBlockEv, hgoodposBlockEv,
      hPbigEv, hKcL2BlockEv] with k hk1 hcore hLK hraw hgoodpos hPbig hKcL2P
    let P : ℕ := 2 ^ k
    have hPdef : P = 2 ^ k := rfl
    have hcoreP : 400000 ≤ P := by simpa [P] using hcore.1
    have hT1 : 1 ≤ lT P := by
      have hKcL2 : (2 : ℝ) ≤ Kc * lL P := by simpa [P] using hKcL2P
      obtain ⟨_, _, _, _, h2, _⟩ :=
        hcore.2 2 le_rfl hKcL2 1 le_rfl (by simp)
      have h2' : (2 : ℝ) ≤ lT P := by simpa [lT, P] using h2
      linarith
    have hcoreX : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ Kc * lL P →
        X_plus P m < P ∧ 1 ≤ X_minus P m := by
      intro m hm hmK
      have hcorem := hcore.2 m hm (by simpa [P, lL, lT] using hmK) 1 le_rfl (by simp)
      obtain ⟨_, _, _, hXpP, _, hXm1⟩ := hcorem
      exact ⟨hXpP, hXm1⟩
    have hrawP : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ Kc * lL P →
        (1 / ((goodPrimes A B P 1).card : ℝ)) *
          ∑ q ∈ (goodPrimes A B P 1).attach,
            (letI : Fact q.1.Prime :=
               ⟨(M3Final.mem_dyadicBlock.mp (mem_goodPrimes.mp q.2).1).2.2.1⟩
             (additiveEnergy (dilatedIntervalPoints A B q.1 1 (X_plus P m)) (m + 1) : ℝ) /
              (X_minus P m : ℝ) ^ (2 * (m + 1))) ≤
          ((1 / 2) ^ (2 + ε) * (16 : ℝ) ^ (m + 1) * (lT P) ^ (1 + ε) / (P : ℝ)) *
            (C₀' * (4097 * ((m : ℝ) + 1) * (lT P) ^ (-(ε / 2)))) := by
      intro m hm hmK
      simpa [P, hPdef] using hraw.2 m hm hmK
    have hgoodposP : 0 < ((goodPrimes A B P 1).card : ℝ) := by
      simpa [P, hPdef] using hgoodpos
    have hLK' : K ≤ Real.log (Real.log (P : ℝ)) := by simpa [P, hPdef] using hLK
    have hloglog : ∀ p ∈ M3Final.dyadicBlock P,
        Real.log (Real.log (p : ℝ)) ≤ Real.log (Real.log (P : ℝ)) + 1 := by
      intro p hp
      have hmem := M3Final.mem_dyadicBlock.mp hp
      have hPle : P ≤ p := hmem.1
      have hpP : p < 2 * P := hmem.2.1
      have hPbig : 400000 ≤ P := hcoreP
      have hPpos : (0 : ℝ) < (P : ℝ) := by positivity
      have hlogPpos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
      have hlog2le : Real.log 2 ≤ Real.log (P : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ P))
      have hpleR : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast hPle
      have hppos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le hPpos hpleR
      have hlogp_le : Real.log (p : ℝ) ≤ Real.log (2 * (P : ℝ)) := by
        apply Real.log_le_log hppos
        exact_mod_cast hpP.le
      have hlog2P : Real.log (2 * (P : ℝ)) = Real.log 2 + Real.log (P : ℝ) := by
        rw [Real.log_mul (by norm_num) hPpos.ne']
      have hlogp_le2 : Real.log (p : ℝ) ≤ 2 * Real.log (P : ℝ) := by
        rw [hlog2P] at hlogp_le
        nlinarith
      have hloglogp : Real.log (Real.log (p : ℝ)) ≤ Real.log (2 * Real.log (P : ℝ)) := by
        apply Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < p))) hlogp_le2
      have hlog2logP : Real.log (2 * Real.log (P : ℝ)) =
          Real.log 2 + Real.log (Real.log (P : ℝ)) := by
        rw [Real.log_mul (by norm_num) hlogPpos.ne']
      rw [hlog2logP] at hloglogp
      have hlog2le1 : Real.log 2 ≤ 1 := by
        nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hbadle := extra_energy_bad_card_le (A := A) (B := B)
      (K := K) (Kc := Kc) (ε := ε) (C_size := C_size) (C₀ := C₀')
      hKc hKcK hK hε hC₀' (P := P) hcoreP hT1 hLK' hcoreX hgoodposP hrawP hloglog
    have hblockpos : 0 < (M3DensityAssembly.blockPrimeCount k : ℝ) := by
      rw [M4Size.blockPrimeCount_eq_dyadicBlock_card k hk1]
      exact_mod_cast M3Final.dyadicBlock_card_pos P hcoreP
    have heqEn : (((M4Size.dyadicBadFinset (extraEnergyBadSet A B K 1 ε) k).card : ℕ) : ℝ) =
        (M3DensityAssembly.blockBadCount (extraEnergyBadSet A B K 1 ε) k : ℝ) := by
      exact_mod_cast dyadicBadFinset_card_eq_blockBadCount (extraEnergyBadSet A B K 1 ε) hk1
    have heqSize : (((M4Size.dyadicBadFinset (M4Size.sizeBadSet A B K 0 C_size) k).card : ℕ) : ℝ) =
        (M3DensityAssembly.blockBadCount (M4Size.sizeBadSet A B K 0 C_size) k : ℝ) := by
      exact_mod_cast dyadicBadFinset_card_eq_blockBadCount (M4Size.sizeBadSet A B K 0 C_size) hk1
    have hblkcard : (((M3Final.dyadicBlock P).card : ℕ) : ℝ) =
        (M3DensityAssembly.blockPrimeCount k : ℝ) := by
      rw [M4Size.blockPrimeCount_eq_dyadicBlock_card k hk1]
    have hbadle' : (M3DensityAssembly.blockBadCount (extraEnergyBadSet A B K 1 ε) k : ℝ) ≤
        (M3DensityAssembly.blockBadCount (M4Size.sizeBadSet A B K 0 C_size) k : ℝ) +
          (32768 * C₀' * (((Nat.floor (Kc * lL P) : ℝ) + 1) ^ 2)) *
            (lT P) ^ (-(ε / 2)) *
          (M3DensityAssembly.blockPrimeCount k : ℝ) := by
      rw [← heqEn, ← heqSize, ← hblkcard]
      have h := hbadle
      -- reorder the final product
      calc (((M3Final.dyadicBlock P).filter (fun p => p ∈ extraEnergyBadSet A B K 1 ε)).card : ℝ)
          ≤ (((M3Final.dyadicBlock P).filter (fun p => p ∈ M4Size.sizeBadSet A B K 0 C_size)).card : ℝ) +
            ((M3Final.dyadicBlock P).card : ℝ) *
              (32768 * C₀' * (((Nat.floor (Kc * lL P) : ℝ) + 1) ^ 2)) *
                (lT P) ^ (-(ε / 2)) := h
        _ = (((M3Final.dyadicBlock P).filter (fun p => p ∈ M4Size.sizeBadSet A B K 0 C_size)).card : ℝ) +
              (32768 * C₀' * (((Nat.floor (Kc * lL P) : ℝ) + 1) ^ 2)) *
                (lT P) ^ (-(ε / 2)) * (((M3Final.dyadicBlock P).card : ℕ) : ℝ) := by ring
    have hstep :
        (M3DensityAssembly.blockBadCount (extraEnergyBadSet A B K 1 ε) k : ℝ) /
          (M3DensityAssembly.blockPrimeCount k : ℝ) ≤
        (M3DensityAssembly.blockBadCount (M4Size.sizeBadSet A B K 0 C_size) k : ℝ) /
          (M3DensityAssembly.blockPrimeCount k : ℝ) +
        (32768 * C₀' * (((Nat.floor (Kc * lL (2 ^ k)) : ℝ) + 1) ^ 2)) *
          (lT (2 ^ k)) ^ (-(ε / 2)) := by
      rw [div_le_iff₀ hblockpos]
      calc (M3DensityAssembly.blockBadCount (extraEnergyBadSet A B K 1 ε) k : ℝ)
          ≤ (M3DensityAssembly.blockBadCount (M4Size.sizeBadSet A B K 0 C_size) k : ℝ) +
              (32768 * C₀' * (((Nat.floor (Kc * lL P) : ℝ) + 1) ^ 2)) *
                (lT P) ^ (-(ε / 2)) *
              (M3DensityAssembly.blockPrimeCount k : ℝ) := hbadle'
        _ = ((M3DensityAssembly.blockBadCount (M4Size.sizeBadSet A B K 0 C_size) k : ℝ) /
              (M3DensityAssembly.blockPrimeCount k : ℝ) +
              (32768 * C₀' * (((Nat.floor (Kc * lL P) : ℝ) + 1) ^ 2)) *
                (lT P) ^ (-(ε / 2))) *
              (M3DensityAssembly.blockPrimeCount k : ℝ) := by
            field_simp [hblockpos.ne']
        _ = ((M3DensityAssembly.blockBadCount (M4Size.sizeBadSet A B K 0 C_size) k : ℝ) /
              (M3DensityAssembly.blockPrimeCount k : ℝ) +
              (32768 * C₀' * (((Nat.floor (Kc * lL (2 ^ k)) : ℝ) + 1) ^ 2)) *
                (lT (2 ^ k)) ^ (-(ε / 2))) *
              (M3DensityAssembly.blockPrimeCount k : ℝ) := by simp [P]
    exact hstep
  have herr : Tendsto
      (fun k : ℕ =>
        (32768 * C₀' * (((Nat.floor (Kc * lL (2 ^ k)) : ℝ) + 1) ^ 2)) *
          (lT (2 ^ k)) ^ (-(ε / 2)))
      atTop (nhds 0) := by
    have hpow := tendsto_floor_lL_sq_mul_lT_rpow_neg Kc hKc (ε / 2) (by positivity)
    simpa [mul_assoc] using hpow.const_mul (32768 * C₀')
  have hupper : ∀ᶠ k : ℕ in atTop,
      (M3DensityAssembly.blockBadCount (extraEnergyBadSet A B K 1 ε) k : ℝ) /
        (M3DensityAssembly.blockPrimeCount k : ℝ) ≤
        (M3DensityAssembly.blockBadCount (M4Size.sizeBadSet A B K 0 C_size) k : ℝ) /
          (M3DensityAssembly.blockPrimeCount k : ℝ) +
        (32768 * C₀' * (((Nat.floor (Kc * lL (2 ^ k)) : ℝ) + 1) ^ 2)) *
          (lT (2 ^ k)) ^ (-(ε / 2)) := hle_ratio
  have hnonneg : ∀ᶠ k : ℕ in atTop,
      0 ≤ (M3DensityAssembly.blockBadCount (extraEnergyBadSet A B K 1 ε) k : ℝ) /
        (M3DensityAssembly.blockPrimeCount k : ℝ) := by
    filter_upwards with k
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlim : Tendsto
      (fun k : ℕ =>
        (M3DensityAssembly.blockBadCount (M4Size.sizeBadSet A B K 0 C_size) k : ℝ) /
          (M3DensityAssembly.blockPrimeCount k : ℝ) +
        (32768 * C₀' * (((Nat.floor (Kc * lL (2 ^ k)) : ℝ) + 1) ^ 2)) *
          (lT (2 ^ k)) ^ (-(ε / 2)))
      atTop (nhds 0) := by
    simpa using hfreq_size.add herr
  exact squeeze_zero' hnonneg hupper hlim

/-- **Theorem 3 (`t:extra`).**  Sharp extra-range energy and coverage bounds,
with explicit constants `C_en = 4` and `C_cov = 1/8`. -/
theorem theorem_extra_of_charZero (A B : ℤ) (hΔ : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (D_E : ℝ) (hD_E : 1 ≤ D_E)
    (hChar0 : ∀ (u m X : ℕ), 1 ≤ u → 2 ≤ m → 1 ≤ X → u ^ 2 ≤ X →
      ((EllipticCoverage.M4Char0.charZeroAbscissaTuples
        (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) X (2 * m)).card : ℝ) ≤
        D_E ^ (2 * m) * (X : ℝ) ^ m *
          (((Nat.doubleFactorial (2 * m - 1) : ℕ) : ℝ) +
            (2 * m : ℝ) ^ (2 * m) * (X : ℝ) ^ (-(1 / 48 : ℝ))))
    (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
    ∃ S : Set ℕ, M3DensityAssembly.HasPrimeDensityOne S ∧
      ∃ C_en C_cov : ℝ, 0 < C_en ∧ 0 < C_cov ∧
      ∃ P₀ : ℕ, ∀ p ∈ S, P₀ ≤ p → ∀ (_hp : Fact p.Prime),
        M4Core.IsGoodPrime A B p ∧
        ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
          let Xp := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
          let F := M4Core.dilatedIntervalPoints A B p 1 Xp
          (p : ℝ) * M4Core.normalizedEnergy F (m + 1) ≤
            C_en * (16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε) ∧
          C_cov * (16 : ℝ) ^ (-(m + 1 : ℤ)) * (Real.log (p : ℝ)) ^ (-(1 + ε)) ≤
            ((Composition.mF F (m + 1)).card : ℝ) /
              (Fintype.card (M4Core.shortWeierstrassMod p A B).Point : ℝ) := by
  classical
  obtain ⟨C_size, hC_size, hfreq_size⟩ :=
    M4Size.dyadic_size_mesh_bad_fraction A B hΔ K 0 hK le_rfl
  have hsizeDens : M3DensityAssembly.HasPrimeDensityOne
      (M4Size.sizeBadSet A B K 0 C_size)ᶜ :=
    EllipticCoverage.M3Final.density_one_from_dyadic_energy_unconditional _ hfreq_size
  have henDens : M3DensityAssembly.HasPrimeDensityOne
      (extraEnergyBadSet A B K 1 ε)ᶜ :=
    EllipticCoverage.M3Final.density_one_from_dyadic_energy_unconditional _
      (extra_energy_bad_fraction (A := A) (B := B) hΔ hD_E hChar0 hK hε)
  let S : Set ℕ := (M4Size.sizeBadSet A B K 0 C_size)ᶜ ∩
    (extraEnergyBadSet A B K 1 ε)ᶜ
  have hS : M3DensityAssembly.HasPrimeDensityOne S :=
    M3DensityAssembly.hasPrimeDensityOne_inter hsizeDens henDens
  have hCpos : 0 < C_size * (K + 1) := by
    have hK1 : 0 < K + 1 := by linarith
    exact mul_pos hC_size hK1
  have hsqEv := eventually_log_sq_ge_const_mul_log_log (C_size * (K + 1)) hCpos
  have hfloorEv := eventually_floor_condition K hK
  have hloglog1Ev : ∀ᶠ p : ℕ in atTop,
      1 ≤ Real.log (Real.log (p : ℝ)) :=
    tendsto_loglog_local.eventually (eventually_ge_atTop 1)
  have hp6Ev : ∀ᶠ p : ℕ in atTop, (6 : ℝ) ≤ (p : ℝ) := by
    filter_upwards [eventually_ge_atTop 6] with p hp
    exact_mod_cast hp
  have hlogpEv : ∀ᶠ p : ℕ in atTop, 0 < Real.log (p : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with p hp
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hbody : ∀ᶠ p : ℕ in atTop,
      (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
        ((m : ℝ) + 1) * (C_size / (Real.log (p : ℝ)) ^ 2) ≤ 3 / 8) ∧
      (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
        2 * (m : ℝ) ≤ (p : ℝ) ^ (1 / (m : ℝ))) ∧
      (6 : ℝ) ≤ (p : ℝ) ∧ 0 < Real.log (p : ℝ) := by
    filter_upwards [hsqEv, hfloorEv, hloglog1Ev, hp6Ev, hlogpEv]
      with p hsq hfloor hloglog1 hp6 hlogp
    have hmul : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
        ((m : ℝ) + 1) * (C_size / (Real.log (p : ℝ)) ^ 2) ≤ 3 / 8 := by
      intro m hm hmK
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hrle : (m : ℝ) + 1 ≤ (K + 1) * Real.log (Real.log (p : ℝ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hloglog1 (by linarith : (0 : ℝ) ≤ K + 1)]
      have hlog2pos : 0 < (Real.log (p : ℝ)) ^ 2 := sq_pos_of_pos hlogp
      have hcoef : 0 < C_size / (Real.log (p : ℝ)) ^ 2 := div_pos hC_size hlog2pos
      have hstep : ((m : ℝ) + 1) * (C_size / (Real.log (p : ℝ)) ^ 2) ≤
          ((K + 1) * Real.log (Real.log (p : ℝ))) *
            (C_size / (Real.log (p : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hrle hcoef.le
      have hcombine : ((K + 1) * Real.log (Real.log (p : ℝ))) *
            (C_size / (Real.log (p : ℝ)) ^ 2) =
          ((C_size * (K + 1)) * Real.log (Real.log (p : ℝ))) /
            (Real.log (p : ℝ)) ^ 2 := by ring
      have hquarter : ((C_size * (K + 1)) * Real.log (Real.log (p : ℝ))) /
            (Real.log (p : ℝ)) ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ hlog2pos]
        nlinarith [hsq]
      nlinarith
    have hfl : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) →
        2 * (m : ℝ) ≤ (p : ℝ) ^ (1 / (m : ℝ)) := by
      intro m hm hmK
      have hp6nat : 6 ≤ p := by exact_mod_cast hp6
      have hp1nat : 1 < p := by omega
      have hLL : Real.log (Real.log (p : ℝ)) ≤ lL p := by
        dsimp [lL, lT]
        apply Real.log_le_log (Real.log_pos (by exact_mod_cast hp1nat))
        exact Real.log_le_log (by positivity : (0 : ℝ) < (p : ℝ))
          (by nlinarith [show (0 : ℝ) < (p : ℝ) by positivity])
      have hmKlL : (m : ℝ) ≤ K * lL p :=
        hmK.trans (mul_le_mul_of_nonneg_left hLL hK.le)
      exact hfloor m hm hmKlL
    exact ⟨hmul, hfl, hp6, hlogp⟩
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.1 hbody
  refine ⟨S, hS, 4, 1 / 8, by norm_num, by norm_num, P₀, ?_⟩
  intro p hpS hP₀le hp
  obtain ⟨hmul, hfloor, hp6, hlogp⟩ := hP₀ p hP₀le
  have hsize : p ∉ M4Size.sizeBadSet A B K 0 C_size := by
    simpa [S] using hpS.1
  have hen : p ∉ extraEnergyBadSet A B K 1 ε := by
    simpa [S] using hpS.2
  have hgood : M4Core.IsGoodPrime A B p := by
    by_contra h
    exact hsize ((M4Size.mem_sizeBadSet).mpr (Or.inl h))
  refine ⟨hgood, ?_⟩
  intro m hm hmK
  let Xp : ℕ := Nat.floor ((p : ℝ) ^ (1 / (m : ℝ)))
  let F : Finset (M4Core.shortWeierstrassMod p
      (A * (1 : ℤ) ^ 4) (B * (1 : ℤ) ^ 6)).Point :=
    M4Core.dilatedIntervalPoints A B p 1 Xp
  have hpRpos : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast (by exact hp.out.pos)
  have hp1 : 1 < p := hp.out.one_lt
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let δ : ℝ := C_size / (Real.log (p : ℝ)) ^ 2
  have hδr : ((m + 1 : ℕ) : ℝ) * δ ≤ 3 / 8 := by
    push_cast
    simpa [δ] using hmul m hm hmK
  have hδnonneg : 0 ≤ δ := by dsimp [δ]; positivity
  have hδle : δ ≤ 3 / 8 := by
    have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
    nlinarith [hδr, hδnonneg, h1]
  have hxfloor : 2 * (m : ℝ) ≤ (p : ℝ) ^ (1 / (m : ℝ)) := hfloor m hm hmK
  have hxge : (1 : ℝ) ≤ (p : ℝ) ^ (1 / (m : ℝ)) := by linarith
  have hXp1nat : 1 ≤ Xp := Nat.le_floor (by simpa [Xp] using hxge)
  have hXp1 : (1 : ℝ) ≤ (Xp : ℝ) := by exact_mod_cast hXp1nat
  have hXpnonneg : (0 : ℝ) ≤ (Xp : ℝ) := by positivity
  have hsizeBound : |((F.card : ℝ) - (Xp : ℝ))| ≤ δ * (Xp : ℝ) := by
    by_contra hcon
    have hlt : δ * (Xp : ℝ) < |((F.card : ℝ) - (Xp : ℝ))| := lt_of_not_ge hcon
    have hlt' : C_size * (Xp : ℝ) / (Real.log (p : ℝ)) ^ 2 <
        |((F.card : ℝ) - (Xp : ℝ))| := by
      simpa only [δ, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hlt
    apply hsize
    rw [M4Size.mem_sizeBadSet]
    refine Or.inr ⟨hp, m, 1, hm, hmK, by norm_num, ?_, ?_⟩
    · simp
    · simpa only [F, Xp, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hlt'
  have hFge : (1 - δ) * (Xp : ℝ) ≤ (F.card : ℝ) := by
    have habs := (abs_le.mp hsizeBound).1
    nlinarith
  have hFpos : 0 < (F.card : ℝ) := by
    have hcoef : (5 / 8 : ℝ) ≤ 1 - δ := by linarith
    have : (5 / 8 : ℝ) ≤ (F.card : ℝ) := by nlinarith [hFge, hXp1]
    linarith
  have hδpow : (5 / 8 : ℝ) ≤ (1 - δ) ^ (m + 1) := by
    have h := pow_one_sub_ge_of_mul_le (δ := δ) (c := (3 / 8 : ℝ)) (n := m + 1)
      (by omega) (by norm_num) (by norm_num) hδr
    linarith
  have hbase_nonneg : 0 ≤ (1 - δ) * (Xp : ℝ) := by
    have : 0 ≤ 1 - δ := by linarith
    exact mul_nonneg this hXpnonneg
  have hpowmono : ((1 - δ) * (Xp : ℝ)) ^ (m + 1) ≤ (F.card : ℝ) ^ (m + 1) :=
    pow_le_pow_left₀ hbase_nonneg hFge (m + 1)
  have hpow_coef : (5 / 8 : ℝ) * (Xp : ℝ) ^ (m + 1) ≤
      ((1 - δ) * (Xp : ℝ)) ^ (m + 1) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hδpow (pow_nonneg hXpnonneg _)
  have hFpow_rel : (5 / 8 : ℝ) * (Xp : ℝ) ^ (m + 1) ≤ (F.card : ℝ) ^ (m + 1) :=
    hpow_coef.trans hpowmono
  have hFpow2 : (25 / 64 : ℝ) * (Xp : ℝ) ^ (2 * (m + 1)) ≤
      (F.card : ℝ) ^ (2 * (m + 1)) := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (5 / 8 : ℝ) * (Xp : ℝ) ^ (m + 1))
      hFpow_rel 2
    have hrewrite : ((5 / 8 : ℝ) * (Xp : ℝ) ^ (m + 1)) ^ 2 =
        (25 / 64 : ℝ) * (Xp : ℝ) ^ (2 * (m + 1)) := by
      rw [mul_pow]
      have hx : ((Xp : ℝ) ^ (m + 1)) ^ 2 = (Xp : ℝ) ^ (2 * (m + 1)) := by
        rw [← pow_mul]
        congr 1
        ring
      rw [hx]
      norm_num
    have hrewrite' : ((F.card : ℝ) ^ (m + 1)) ^ 2 =
        (F.card : ℝ) ^ (2 * (m + 1)) := by
      rw [← pow_mul]; ring_nf
    simpa [hrewrite, hrewrite'] using hsq
  have henergyBound : (M4Core.additiveEnergy F (m + 1) : ℝ) ≤
      (16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε) *
        (Xp : ℝ) ^ (2 * (m + 1)) / (p : ℝ) := by
    by_contra hcon
    have hlt := lt_of_not_ge hcon
    apply hen
    rw [mem_extraEnergyBadSet]
    refine ⟨hp, m, hm, hmK, ?_⟩
    simpa [F, Xp, one_mul] using hlt
  let T : ℝ := (16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε) *
    (Xp : ℝ) ^ (2 * (m + 1)) / (p : ℝ)
  have hTpos : 0 < T := by
    have hlogpow : 0 < (Real.log (p : ℝ)) ^ (1 + ε) :=
      Real.rpow_pos_of_pos hlogp _
    have hXp2 : 0 < (Xp : ℝ) ^ (2 * (m + 1)) := pow_pos (by positivity) _
    dsimp [T]
    positivity
  have hTnonneg : 0 ≤ T := hTpos.le
  have hXp2pos : 0 < (Xp : ℝ) ^ (2 * (m + 1)) := pow_pos (by positivity) _
  have hFdenpos : 0 < (F.card : ℝ) ^ (2 * (m + 1)) := pow_pos hFpos _
  have hden_le : (25 / 64 : ℝ) * (Xp : ℝ) ^ (2 * (m + 1)) ≤
      (F.card : ℝ) ^ (2 * (m + 1)) := hFpow2
  have hnum : (p : ℝ) * (M4Core.additiveEnergy F (m + 1) : ℝ) ≤ (p : ℝ) * T :=
    mul_le_mul_of_nonneg_left (by simpa [T] using henergyBound) hpRpos.le
  have hstep1 : (p : ℝ) * (M4Core.additiveEnergy F (m + 1) : ℝ) /
        (F.card : ℝ) ^ (2 * (m + 1)) ≤
      (p : ℝ) * T / ((25 / 64 : ℝ) * (Xp : ℝ) ^ (2 * (m + 1))) := by
    calc (p : ℝ) * (M4Core.additiveEnergy F (m + 1) : ℝ) /
          (F.card : ℝ) ^ (2 * (m + 1))
        ≤ (p : ℝ) * T / (F.card : ℝ) ^ (2 * (m + 1)) :=
          (div_le_div_iff_of_pos_right hFdenpos).mpr hnum
      _ ≤ (p : ℝ) * T / ((25 / 64 : ℝ) * (Xp : ℝ) ^ (2 * (m + 1))) :=
          div_le_div_of_nonneg_left (mul_nonneg hpRpos.le hTnonneg)
            (by positivity : 0 < (25 / 64 : ℝ) * (Xp : ℝ) ^ (2 * (m + 1))) hden_le
  have hcalcEnergy : (p : ℝ) * T /
        ((25 / 64 : ℝ) * (Xp : ℝ) ^ (2 * (m + 1))) =
      (64 / 25 : ℝ) * (16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε) := by
    dsimp [T]
    field_simp [hpRpos.ne', hXp2pos.ne']
  have henergyTarget : (p : ℝ) * M4Core.normalizedEnergy F (m + 1) ≤
      4 * (16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε) := by
    have hA_nonneg : 0 ≤ (16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε) := by
      have := Real.rpow_pos_of_pos hlogp (1 + ε)
      positivity
    calc (p : ℝ) * M4Core.normalizedEnergy F (m + 1)
        = (p : ℝ) * (M4Core.additiveEnergy F (m + 1) : ℝ) /
            (F.card : ℝ) ^ (2 * (m + 1)) := by
          rw [M4Core.normalizedEnergy]
          ring
      _ ≤ (p : ℝ) * T / ((25 / 64 : ℝ) * (Xp : ℝ) ^ (2 * (m + 1))) := hstep1
      _ = (64 / 25 : ℝ) * (16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε) :=
          hcalcEnergy
      _ ≤ 4 * (16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε) := by
          nlinarith [hA_nonneg]
  refine ⟨henergyTarget, ?_⟩
  have hcs := Composition.cs_coverage F (m + 1)
  have hcs' : (((F.card : ℝ) ^ (m + 1)) ^ 2) ≤
      ((Composition.mF F (m + 1)).card : ℝ) *
        (M4Core.additiveEnergy F (m + 1) : ℝ) := by
    have h := hcs
    push_cast at h
    simpa [M4Core.additiveEnergy, Nat.cast_sum, Nat.cast_pow] using h
  have hXs : ((5 / 8 : ℝ) * (Xp : ℝ) ^ (m + 1)) ^ 2 ≤
      ((F.card : ℝ) ^ (m + 1)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hFpow_rel 2
  have hprod : ((5 / 8 : ℝ) * (Xp : ℝ) ^ (m + 1)) ^ 2 ≤
      ((Composition.mF F (m + 1)).card : ℝ) * T :=
    (hXs.trans hcs').trans
      (mul_le_mul_of_nonneg_left (by simpa [T] using henergyBound) (by positivity))
  have hFlow : ((5 / 8 : ℝ) * (Xp : ℝ) ^ (m + 1)) ^ 2 / T ≤
      ((Composition.mF F (m + 1)).card : ℝ) := by
    refine (div_le_iff₀ hTpos).mpr ?_
    simpa [mul_comm, mul_left_comm, mul_assoc] using hprod
  let E := Fintype.card (M4Core.shortWeierstrassMod p A B).Point
  haveI : Nonempty (M4Core.shortWeierstrassMod p A B).Point := ⟨0⟩
  have hEpos : 0 < (E : ℝ) := by
    dsimp [E]
    exact_mod_cast Fintype.card_pos
  have hEupper : (E : ℝ) ≤ 2 * (p : ℝ) := by
    have hhasse := (M4Core.hasse_card_point_bounds A B p hgood 1
      (by
        rw [Int.natCast_dvd_natCast]
        exact Nat.not_dvd_of_pos_of_lt (by norm_num) hp1)).2
    have hsqr : Real.sqrt (p : ℝ) ≤ ((p : ℝ) - 1) / 2 := by
      have hp4 : (4 : ℝ) ≤ (p : ℝ) := by linarith
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (p : ℝ)),
        Real.sqrt_nonneg (p : ℝ)]
    dsimp [E]
    nlinarith [hhasse]
  have hdiv := div_le_div_of_nonneg_right hFlow hEpos.le
  have hcalcCov : (((5 / 8 : ℝ) * (Xp : ℝ) ^ (m + 1)) ^ 2 / T) / (E : ℝ) =
      (25 / 64 : ℝ) * ((p : ℝ) /
        ((16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε))) / (E : ℝ) := by
    dsimp [T]
    field_simp [hpRpos.ne', hXp2pos.ne', hEpos.ne']
    ring
  have hApos : 0 < (16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε) := by
    have := Real.rpow_pos_of_pos hlogp (1 + ε)
    positivity
  have hpdiv : (1 : ℝ) / (2 * ((16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε))) ≤
      (p : ℝ) / (((16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε)) * (E : ℝ)) := by
    have hAEpos : 0 < ((16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε)) * (E : ℝ) :=
      mul_pos hApos hEpos
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * ((16 : ℝ) ^ (m + 1) *
      (Real.log (p : ℝ)) ^ (1 + ε))) hAEpos]
    nlinarith [hEupper, hApos]
  have hcovMid : (25 / 128 : ℝ) *
        ((16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε))⁻¹ ≤
      (((5 / 8 : ℝ) * (Xp : ℝ) ^ (m + 1)) ^ 2 / T) / (E : ℝ) := by
    rw [hcalcCov]
    have heq : (25 / 64 : ℝ) * ((p : ℝ) /
        ((16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε))) / (E : ℝ) =
        (25 / 64 : ℝ) * ((p : ℝ) /
          (((16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε)) * (E : ℝ))) := by
      field_simp [hApos.ne', hEpos.ne']
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hpdiv (by norm_num : (0 : ℝ) ≤ 25 / 64)
    have heq2 : (25 / 128 : ℝ) *
          ((16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε))⁻¹ =
        (25 / 64 : ℝ) * (1 / (2 * ((16 : ℝ) ^ (m + 1) *
          (Real.log (p : ℝ)) ^ (1 + ε)))) := by
      rw [one_div, mul_inv_rev]
      ring
    rw [heq2]
    exact hmul
  have hcovFinal : (1 / 8 : ℝ) * (16 : ℝ) ^ (-(m + 1 : ℤ)) *
        (Real.log (p : ℝ)) ^ (-(1 + ε)) ≤
      ((Composition.mF F (m + 1)).card : ℝ) / (E : ℝ) := by
    have hneg16 : (16 : ℝ) ^ (-(m + 1 : ℤ)) = ((16 : ℝ) ^ (m + 1))⁻¹ := by
      rw [zpow_neg]
      congr 1
    have hnegl : (Real.log (p : ℝ)) ^ (-(1 + ε)) =
        ((Real.log (p : ℝ)) ^ (1 + ε))⁻¹ := Real.rpow_neg hlogp.le _
    have hinvprod : ((16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε))⁻¹ =
        ((16 : ℝ) ^ (m + 1))⁻¹ * ((Real.log (p : ℝ)) ^ (1 + ε))⁻¹ := by
      rw [mul_inv_rev]
      ring
    have hcoef : (1 / 8 : ℝ) * (((16 : ℝ) ^ (m + 1))⁻¹ *
          ((Real.log (p : ℝ)) ^ (1 + ε))⁻¹) ≤
        (25 / 128 : ℝ) * (((16 : ℝ) ^ (m + 1))⁻¹ *
          ((Real.log (p : ℝ)) ^ (1 + ε))⁻¹) := by
      have hnn : 0 ≤ ((16 : ℝ) ^ (m + 1))⁻¹ * ((Real.log (p : ℝ)) ^ (1 + ε))⁻¹ := by
        positivity
      nlinarith
    calc (1 / 8 : ℝ) * (16 : ℝ) ^ (-(m + 1 : ℤ)) *
          (Real.log (p : ℝ)) ^ (-(1 + ε))
        = (1 / 8 : ℝ) * (((16 : ℝ) ^ (m + 1))⁻¹ *
            ((Real.log (p : ℝ)) ^ (1 + ε))⁻¹) := by
          rw [hneg16, hnegl, mul_assoc]
      _ ≤ (25 / 128 : ℝ) * (((16 : ℝ) ^ (m + 1))⁻¹ *
            ((Real.log (p : ℝ)) ^ (1 + ε))⁻¹) := hcoef
      _ = (25 / 128 : ℝ) *
            ((16 : ℝ) ^ (m + 1) * (Real.log (p : ℝ)) ^ (1 + ε))⁻¹ := by
          rw [hinvprod]
      _ ≤ (((5 / 8 : ℝ) * (Xp : ℝ) ^ (m + 1)) ^ 2 / T) / (E : ℝ) := hcovMid
      _ ≤ ((Composition.mF F (m + 1)).card : ℝ) / (E : ℝ) := hdiv
  simpa [E, F, Xp] using hcovFinal
