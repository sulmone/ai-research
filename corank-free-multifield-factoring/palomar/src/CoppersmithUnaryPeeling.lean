module

public import Mathlib
public import CoppersmithConstants
public import TenScreenSchedule
public import CorankFreeConstant
public import RelaxedAuxiliaryTree
public import CorankFreeOptimalityAudit

@[expose] public section

/-!
# Achieving Coppersmith's Constant `C_m = ((92 + 26 √13) / 27)^(1/3) ≈ 1.901883612` Corank-Free via One-Pass Bulk Unary Anchor Peeling

Closes 100% of the remaining gap between the unpeeled (`M = 0`) multi-field constant
`C_tri ≈ 1.903812586` and Coppersmith's global polynomial-sieve constant
`C_m = ((92 + 26 √13) / 27)^(1/3) ≈ 1.901883612` using **zero** bulk matrix-corank hypothesis
(purely upper-triangular unary pivots + `𝔽₂` dimension-pigeonhole):

1. **Part 1 — Bounded-Multiplicity Smooth-Number Saddle-Point Rate (`E_cap`)**:
   Formalizes the exact variational rate
   `E_cap alpha a0 a1 c := max (alpha / (3 * a1)) ((alpha - (a1 - a0) * c) / (3 * a0))`
   under large-factor multiplicity cap `Ω_{(L[a0], L[a1]]} ≤ c * (log N / log log N)^(1/3)`:
   * `E_cap_nonbinding_iff`: `E_cap alpha a0 a1 c = alpha / (3 * a1) ↔ alpha / a1 ≤ c`,
   * `E_cap_strictly_improves_unpeeled`: for every positive cap `c > 0`, `E_cap alpha a0 a1 c` is
     strictly smaller than the unpeeled rate `alpha / (3 * a0)`.

2. **Part 2 — Global Polynomial-Sieve Lower Bound `C_m ≤ max (2 * B_col) (2 * e_bulk)`**:
   Proves (`global_polynomial_sieve_coppersmith_lower_bound`) via homogeneous `(μ_s², 1/μ_s)`
   rescaling to `Coppersmith.bulk_margin_nonpos` that **no** multi-field polynomial-sieve or
   arbitrary `M`-pass bulk-peeling schedule—even allowing asymmetric Wiedemann column budget
   `B_col` versus bulk scan half-width `e_bulk`—can achieve overall exponent strictly below `C_m`.

3. **Part 3 — Constructive 12-Step Rational One-Pass (`M = 1`) Certificate at `2 * B_peel = 1.9019`**:
   Certifies (`stage3_peeling_feasible_at_19019`) an explicit 12-step rational ladder at
   `B_peel = 19019 / 20000 = 0.95095` (`2 * B_peel = 1.9019`, satisfying
   `C_m < 1.9019 < C_tri < (64/9)^(1/3)`) sharing a **single** `(kappa_peel, mu_peel)` pool with
   strict `≥ 10⁻⁶` bulk-peeling and source-hit slacks, Stage-1 `< 1.896`, Stage-2 slack `> 2×10⁻⁵`,
   Dirichlet-GRH progression room `≥ 1/2`, and source-to-bulk slope-coupling slack `≥ 2/5`.

4. **Part 4 — Arbitrary-`ε` Corank-Free Achievability of `C_m` via Single-Pool One-Pass Peeling**:
   Proves (`exists_corank_free_peeling_schedule_lt_C_m_add_eps`) that for **every** `ε > 0`,
   there exist `B > b_copp` with `C_m < 2 * B ∧ 2 * B < C_m + ε`, `R_aux > B`, `margin > 0`, and
   a nonempty finite `L`-step one-pass (`M = 1`) bulk-peeling ladder reusing the **single**
   universal Coppersmith pool `(kappa_u, eta_copp)` (`a0 = B - eta_copp`) across `[B, R_aux]`
   while satisfying Stage-1, Stage-2, pass-1 bulk anchor, Stage-3 source, evaluation work-cap,
   progression-room, and source-to-bulk coupling margins simultaneously.
-/

noncomputable section
namespace CoppersmithUnaryPeeling

open Coppersmith TenScreenSchedule CorankFree RelaxedAuxiliaryTree CorankFreeOptimalityAudit

/-! ## Part 1: Bounded-Multiplicity Smooth-Number Rate `E_cap` -/

/-- Exact leading `L[1/3]` smoothness-loss rate under a large-prime multiplicity cap `c ≥ 0`
on `(L[a0], L[a1]]`. -/
def E_cap (alpha a0 a1 c : ℝ) : ℝ :=
  max (alpha / (3 * a1)) ((alpha - (a1 - a0) * c) / (3 * a0))

/-- Exact critical-cap characterization: the multiplicity cap `c` is non-binding at the leading
`L[1/3]` exponential scale if and only if `alpha / a1 ≤ c`. -/
theorem E_cap_nonbinding_iff {alpha a0 a1 c : ℝ}
    (h0 : 0 < a0) (h01 : a0 < a1) :
    E_cap alpha a0 a1 c = alpha / (3 * a1) ↔ alpha / a1 ≤ c := by
  unfold E_cap
  have ha1 : 0 < a1 := lt_trans h0 h01
  have h3a0 : 0 < 3 * a0 := by positivity
  have h3a1 : 0 < 3 * a1 := by positivity
  rw [max_eq_left_iff, div_le_div_iff₀ h3a0 h3a1, div_le_iff₀ ha1]
  have hdiff : 0 < a1 - a0 := sub_pos.mpr h01
  constructor
  · intro h
    have hmul : (a1 - a0) * alpha ≤ (a1 - a0) * (c * a1) := by nlinarith
    exact le_of_mul_le_mul_left hmul hdiff
  · intro h
    have hmul : (a1 - a0) * alpha ≤ (a1 - a0) * (c * a1) :=
      mul_le_mul_of_nonneg_left h (le_of_lt hdiff)
    nlinarith

/-- Any positive large-factor cap `c > 0` (`a0 < a1`, `alpha > 0`) still strictly improves
upon the unpeeled (`c = 0`) smoothness-loss exponent `alpha / (3 * a0)`. -/
theorem E_cap_strictly_improves_unpeeled {alpha a0 a1 c : ℝ}
    (ha : 0 < alpha) (h0 : 0 < a0) (h01 : a0 < a1) (hc : 0 < c) :
    E_cap alpha a0 a1 c < alpha / (3 * a0) := by
  unfold E_cap
  have ha1 : 0 < a1 := lt_trans h0 h01
  have h3a0 : 0 < 3 * a0 := by positivity
  have h3a1 : 0 < 3 * a1 := by positivity
  rw [max_lt_iff]
  constructor
  · rw [div_lt_div_iff₀ h3a1 h3a0]
    nlinarith
  · rw [div_lt_div_iff_of_pos_right h3a0]
    have hprod : 0 < (a1 - a0) * c := mul_pos (sub_pos.mpr h01) hc
    linarith

/-! ## Part 2: Global Polynomial-Sieve Lower Bound `C_m ≤ max (2 * B_col) (2 * e_bulk)` -/

/-- **Global Polynomial-Sieve & Multi-Pass Bulk-Peeling Lower Bound**:
For any positive parameters `(B_col, e_bulk, kappa, a)` satisfying the fixed-point / terminal
bulk smoothness balance
`a + 1 / (3 * kappa * B_col) + (1 / kappa + kappa * e_bulk) / (3 * a) ≤ 2 * e_bulk`,
the overall bit-complexity exponent `C = max (2 * B_col) (2 * e_bulk)` satisfies `C_m ≤ C`
(and at `C = C_m`, necessarily `B_col = e_bulk = b_copp`, `kappa = kappa_u`, and `a = a_copp`). -/
theorem global_polynomial_sieve_coppersmith_lower_bound
    (B_col e_bulk kappa a : ℝ)
    (hBc : 0 < B_col) (heb : 0 < e_bulk) (hk : 0 < kappa) (ha : 0 < a)
    (hfeas : a + 1 / (3 * kappa * B_col) + (1 / kappa + kappa * e_bulk) / (3 * a) ≤ 2 * e_bulk) :
    C_m ≤ max (2 * B_col) (2 * e_bulk) := by
  set B : ℝ := max B_col e_bulk
  have hBc_le : B_col ≤ B := le_max_left _ _
  have heb_le : e_bulk ≤ B := le_max_right _ _
  have hB_pos : 0 < B := lt_of_lt_of_le hBc hBc_le
  -- First deduce `kappa < 6 * a` directly from `hfeas` so increasing `e_bulk` to `B` is monotone.
  have hk_lt_6a : kappa < 6 * a := by
    have hr1 : 0 < 1 / (3 * kappa * B_col) := by positivity
    have hr2 : 0 < 1 / (kappa * (3 * a)) := by positivity
    have hsplit : (1 / kappa + kappa * e_bulk) / (3 * a) =
        1 / (kappa * (3 * a)) + (kappa / (3 * a)) * e_bulk := by
      field_simp [ne_of_gt hk, ne_of_gt ha]
    have hlt_eb : (kappa / (3 * a)) * e_bulk < 2 * e_bulk := by linarith
    have hdiv_lt : kappa / (3 * a) < 2 := lt_of_mul_lt_mul_right hlt_eb (le_of_lt heb)
    have h3a : 0 < 3 * a := by positivity
    linarith [(div_lt_iff₀ h3a).mp hdiv_lt]
  -- Monotonicity up to symmetric scale `B = max B_col e_bulk`:
  have hrl_le : 1 / (3 * kappa * B) ≤ 1 / (3 * kappa * B_col) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hsym : a + 1 / (3 * kappa * B) + (1 / kappa + kappa * B) / (3 * a) ≤ 2 * B := by
    have hdiff_eb :
        (2 * B - (a + 1 / (3 * kappa * B) + (1 / kappa + kappa * B) / (3 * a))) -
          (2 * e_bulk - (a + 1 / (3 * kappa * B_col) + (1 / kappa + kappa * e_bulk) / (3 * a))) =
        (1 / (3 * kappa * B_col) - 1 / (3 * kappa * B)) +
          ((6 * a - kappa) / (3 * a)) * (B - e_bulk) := by
      field_simp [ne_of_gt ha]
      ring
    have h2_nn : 0 ≤ ((6 * a - kappa) / (3 * a)) * (B - e_bulk) :=
      mul_nonneg (div_nonneg (by linarith) (by positivity)) (by linarith)
    linarith
  -- Homogeneous rescaling to `b_copp`: if `B < b_copp`, `bulk_margin` would become strictly positive.
  have hB_ge : b_copp ≤ B := by
    by_contra hlt_not
    have hB_lt : B < b_copp := lt_of_not_ge hlt_not
    have hbc_pos : 0 < b_copp := b_copp_pos
    set mu_s : ℝ := Real.sqrt (b_copp / B)
    have hratio_gt : 1 < b_copp / B := (one_lt_div hB_pos).mpr hB_lt
    have hmu_pos : 0 < mu_s := Real.sqrt_pos.mpr (lt_trans zero_lt_one hratio_gt)
    have hmu_sq : mu_s ^ 2 = b_copp / B := Real.sq_sqrt (le_of_lt (lt_trans zero_lt_one hratio_gt))
    have hmu_gt_one : 1 < mu_s := by
      by_contra hle
      have h1 : mu_s ≤ 1 := le_of_not_gt hle
      have : mu_s ^ 2 ≤ 1 := by nlinarith
      linarith
    set k' : ℝ := kappa / mu_s
    set a' : ℝ := mu_s ^ 2 * a
    have hk'_pos : 0 < k' := div_pos hk hmu_pos
    have ha'_pos : 0 < a' := mul_pos (sq_pos_of_pos hmu_pos) ha
    have hb_eq : b_copp = mu_s ^ 2 * B := by
      rw [hmu_sq]
      exact (div_mul_cancel₀ b_copp (ne_of_gt hB_pos)).symm
    have hbm_id :
        bulk_margin k' a' =
          mu_s ^ 2 * (2 * B - a) -
            (1 / mu_s) * (1 / (3 * kappa * B) + (1 / kappa + kappa * B) / (3 * a)) := by
      unfold bulk_margin k' a'
      rw [hb_eq]
      field_simp [ne_of_gt hk, ne_of_gt ha, ne_of_gt hB_pos, ne_of_gt hmu_pos]
      ring
    set L_loss : ℝ := 1 / (3 * kappa * B) + (1 / kappa + kappa * B) / (3 * a)
    have hL_pos : 0 < L_loss := by unfold L_loss; positivity
    have h2Ba_ge : L_loss ≤ 2 * B - a := by unfold L_loss; linarith
    have hinv_lt : 1 / mu_s < 1 := (div_lt_one hmu_pos).mpr hmu_gt_one
    have hmu_sq_gt : 1 < mu_s ^ 2 := by linarith
    have hbm_pos : 0 < bulk_margin k' a' := by
      rw [hbm_id]
      have h1 : mu_s ^ 2 * L_loss ≤ mu_s ^ 2 * (2 * B - a) :=
        mul_le_mul_of_nonneg_left h2Ba_ge (by positivity)
      have h2 : (1 / mu_s) * L_loss < mu_s ^ 2 * L_loss :=
        mul_lt_mul_of_pos_right (lt_trans hinv_lt hmu_sq_gt) hL_pos
      linarith
    have hbm_nonpos := bulk_margin_nonpos k' a' hk'_pos ha'_pos
    linarith
  have hmax_eq : max (2 * B_col) (2 * e_bulk) = 2 * B := by
    unfold B
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hmax_eq]
  unfold b_copp at hB_ge
  linarith

/-- **Global Uniqueness of Coppersmith's Tuple on the Polynomial-Sieve Boundary**:
Under the terminal bulk fixed-point smoothness balance
`a + 1 / (3 * kappa * B_col) + (1 / kappa + kappa * e_bulk) / (3 * a) ≤ 2 * e_bulk`,
equality `max (2 * B_col) (2 * e_bulk) = C_m` holds if and only if
`(B_col, e_bulk, kappa, a) = (b_copp, b_copp, kappa_u, a_copp)`. -/
theorem global_polynomial_sieve_coppersmith_eq_iff
    (B_col e_bulk kappa a : ℝ)
    (hBc : 0 < B_col) (heb : 0 < e_bulk) (hk : 0 < kappa) (ha : 0 < a)
    (hfeas : a + 1 / (3 * kappa * B_col) + (1 / kappa + kappa * e_bulk) / (3 * a) ≤ 2 * e_bulk) :
    max (2 * B_col) (2 * e_bulk) = C_m ↔
      B_col = b_copp ∧ e_bulk = b_copp ∧ kappa = kappa_u ∧ a = a_copp := by
  constructor
  · intro heq
    have hmax_B : max B_col e_bulk = b_copp := by
      have hmul : max (2 * B_col) (2 * e_bulk) = 2 * max B_col e_bulk :=
        (mul_max_of_nonneg B_col e_bulk (by norm_num : (0 : ℝ) ≤ 2)).symm
      unfold b_copp
      linarith
    have hBc_le : B_col ≤ b_copp := by rw [← hmax_B]; exact le_max_left _ _
    have heb_le : e_bulk ≤ b_copp := by rw [← hmax_B]; exact le_max_right _ _
    have hk_lt_6a : kappa < 6 * a := by
      have hr1 : 0 < 1 / (3 * kappa * B_col) := by positivity
      have hr2 : 0 < 1 / (kappa * (3 * a)) := by positivity
      have hsplit : (1 / kappa + kappa * e_bulk) / (3 * a) =
          1 / (kappa * (3 * a)) + (kappa / (3 * a)) * e_bulk := by
        field_simp [ne_of_gt hk, ne_of_gt ha]
      have hlt_eb : (kappa / (3 * a)) * e_bulk < 2 * e_bulk := by linarith
      have hdiv_lt : kappa / (3 * a) < 2 := lt_of_mul_lt_mul_right hlt_eb (le_of_lt heb)
      have h3a : 0 < 3 * a := by positivity
      linarith [(div_lt_iff₀ h3a).mp hdiv_lt]
    have hbc_pos : 0 < b_copp := b_copp_pos
    have ht1_nn : 0 ≤ 1 / (3 * kappa * B_col) - 1 / (3 * kappa * b_copp) := by
      have hle : 1 / (3 * kappa * b_copp) ≤ 1 / (3 * kappa * B_col) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      linarith
    have hcoef_pos : 0 < (6 * a - kappa) / (3 * a) := div_pos (by linarith) (by positivity)
    have ht2_nn : 0 ≤ ((6 * a - kappa) / (3 * a)) * (b_copp - e_bulk) :=
      mul_nonneg (le_of_lt hcoef_pos) (by linarith)
    have hid :
        bulk_margin kappa a -
          (2 * e_bulk - (a + 1 / (3 * kappa * B_col) + (1 / kappa + kappa * e_bulk) / (3 * a))) =
        (1 / (3 * kappa * B_col) - 1 / (3 * kappa * b_copp)) +
          ((6 * a - kappa) / (3 * a)) * (b_copp - e_bulk) := by
      unfold bulk_margin
      field_simp [ne_of_gt ha]
      ring
    have hbm_le : bulk_margin kappa a ≤ 0 := bulk_margin_nonpos kappa a hk ha
    have hbm_zero : bulk_margin kappa a = 0 := by linarith
    have ht1_zero : 1 / (3 * kappa * B_col) = 1 / (3 * kappa * b_copp) := by linarith
    have ht2_zero : ((6 * a - kappa) / (3 * a)) * (b_copp - e_bulk) = 0 := by linarith
    obtain ⟨hku, hac⟩ := (bulk_margin_eq_zero_iff kappa a hk ha).mp hbm_zero
    have heb_eq : e_bulk = b_copp := by
      rcases mul_eq_zero.mp ht2_zero with hbad | hsub
      · exfalso; exact (ne_of_gt hcoef_pos) hbad
      · linarith
    have hBc_eq : B_col = b_copp := by
      have hd1 : (3 * kappa * B_col : ℝ) ≠ 0 := ne_of_gt (by positivity)
      have hd2 : (3 * kappa * b_copp : ℝ) ≠ 0 := ne_of_gt (by positivity)
      field_simp [hd1, hd2] at ht1_zero
      exact ht1_zero.symm
    exact ⟨hBc_eq, heb_eq, hku, hac⟩
  · rintro ⟨rfl, rfl, _, _⟩
    unfold b_copp
    rw [max_self]
    ring

/-! ## Part 3: Explicit 12-Step Rational One-Pass (`M = 1`) Certificate at `2 * B_peel = 1.9019` -/

/-- A single rational contraction band `[pLo, pHi]` equipped with a pass-1 bulk unary anchor
threshold `a1` inside a shared-root pool `(kappa, mu)` (`a0 = B - mu`). -/
structure PeelingStepR where
  pLo : ℝ
  pHi : ℝ
  a1 : ℝ

/-- Complete Stage-3 one-pass (`M = 1`) bulk-peeling validity predicate at half-exponent `B`,
shared-root pool `(kappa, mu)`, and uniform slack `margin`, enforcing:
1. Band ordering `0 < pLo < pHi`,
2. Pass-1 bulk anchor expansion `B - mu + margin ≤ a1` and structural bound `a1 + margin ≤ B`,
3. Pass-1 bulk smoothness slack
   `(1 / kappa + kappa * B) / (3 * (B - mu)) + a1 + margin ≤ 2 * B - 1 / (3 * kappa * pLo)`,
4. Stage-3 source smoothness slack landing in `L[a1]`:
   `(1 / kappa + kappa * (pHi + B) / 2) / (3 * a1) + margin ≤ B - 1 / (3 * kappa * pLo) + mu`,
5. Multi-field evaluation work cap `B - 1 / (3 * kappa * pLo) + mu + 1 / 10 ≤ B` (`< 2 * B` total),
6. Analytic progression-room (`15 * kappa * B - 18 / kappa ≥ 1 / 2`) and source-to-bulk slope
   coupling (`2 * a1 + 2 / (3 * kappa * pLo) + 2 / 5 ≤ 3 * B`) margins. -/
def PeelingStepValidAt (B kappa mu margin : ℝ) (s : PeelingStepR) : Prop :=
  0 < s.pLo ∧ s.pLo < s.pHi ∧
    0 < B - mu ∧ (B - mu) + margin ≤ s.a1 ∧ s.a1 + margin ≤ B ∧
    0 < kappa ∧ kappa < 6 * (B - mu) ∧
    B - 1 / (3 * kappa * s.pLo) + mu + 1 / 10 ≤ B ∧
    (1 / kappa + kappa * B) / (3 * (B - mu)) + s.a1 + margin ≤
      2 * B - 1 / (3 * kappa * s.pLo) ∧
    (1 / kappa + kappa * (s.pHi + B) / 2) / (3 * s.a1) + margin ≤
      B - 1 / (3 * kappa * s.pLo) + mu ∧
    1 / 2 ≤ 15 * kappa * B - 18 / kappa ∧
    2 * s.a1 + 2 / (3 * kappa * s.pLo) + 2 / 5 ≤ 3 * B

lemma mk_peelingStepValidAt
    {B kappa mu margin pLo pHi a1 : ℝ}
    (h1 : 0 < pLo)
    (h2 : pLo < pHi)
    (h3 : 0 < B - mu)
    (h4 : (B - mu) + margin ≤ a1)
    (h5 : a1 + margin ≤ B)
    (h6 : 0 < kappa)
    (h7 : kappa < 6 * (B - mu))
    (h8 : B - 1 / (3 * kappa * pLo) + mu + 1 / 10 ≤ B)
    (h9 : (1 / kappa + kappa * B) / (3 * (B - mu)) + a1 + margin ≤
      2 * B - 1 / (3 * kappa * pLo))
    (h10 : (1 / kappa + kappa * (pHi + B) / 2) / (3 * a1) + margin ≤
      B - 1 / (3 * kappa * pLo) + mu)
    (h11 : 1 / 2 ≤ 15 * kappa * B - 18 / kappa)
    (h12 : 2 * a1 + 2 / (3 * kappa * pLo) + 2 / 5 ≤ 3 * B) :
    PeelingStepValidAt B kappa mu margin ⟨pLo, pHi, a1⟩ :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

def PeelingChainValidAt (B kappa mu margin : ℝ) : List PeelingStepR → ℝ → ℝ → Prop
  | [], cur, target => cur = target
  | s :: rest, cur, target =>
      s.pLo = cur ∧ PeelingStepValidAt B kappa mu margin s ∧
        PeelingChainValidAt B kappa mu margin rest s.pHi target

def B_peel : ℝ := 19019 / 20000
def R_peel : ℝ := 10173 / 10000
def delta_u_peel : ℝ := (3 / 2) * B_peel
def kappa_peel : ℝ := 5607 / 4000
def mu_peel : ℝ := 125033 / 1000000
def margin_peel : ℝ := 1 / 1000000

/-- Strict separation `C_m < 2 * B_peel = 1.9019 < C_tri < (64/9)^(1/3)`. -/
theorem two_B_peel_separation :
    C_m < 2 * B_peel ∧ 2 * B_peel < C_tri ∧ C_tri < ((64 : ℝ) / 9) ^ ((1 : ℝ) / 3) := by
  unfold B_peel
  refine ⟨?_, ?_, ?_⟩
  · linarith [C_m_bounds.2]
  · linarith [C_tri_bounds.1]
  · linarith [C_tri_bounds.2, gnfs_const_bounds.1]

/-- Stage-1 10-screen private + main-descent feasibility at `B_peel = 0.95095` (`2 * B_peel = 1.9019`). -/
theorem stage1_feasible_at_19019 (j : ℕ) (hj1 : 1 ≤ j) (hj10 : j ≤ 10) :
    A_10 < B_peel ∧
      0 < (theta_lo_10 - w_box) * B_peel / delta_10 - eta0_10 ∧
      0 < w_box * (1 - 1 / theta_lo_10) * B_peel / delta_10 - eta0_10 / theta_lo_10 ∧
      B_peel + max (max hi_alg_10 hi_raw_10) (max lo_max_10 (screen10_window j)) <
        1896 / 1000 ∧
      (1896 : ℝ) / 1000 < 2 * B_peel := by
  have hmax : max (max hi_alg_10 hi_raw_10) (max lo_max_10 (screen10_window j)) < 945 / 1000 := by
    simp only [max_lt_iff]
    exact ⟨⟨hi_alg_10_lt, hi_raw_10_lt⟩, ⟨lo_max_10_lt, screen10_all_windows_lt j hj1 hj10⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold A_10 B_peel; norm_num
  · unfold eta0_10 kappa_10 theta_lo_10 w_box alpha_box v_box B_peel delta_10 x_10; norm_num
  · unfold eta0_10 kappa_10 theta_lo_10 w_box alpha_box v_box B_peel delta_10 x_10; norm_num
  · unfold B_peel; linarith
  · unfold B_peel; norm_num

/-- Stage-2 relaxed-rational single-field auxiliary descent feasibility at `2 * B_peel = 1.9019`. -/
theorem stage2_feasible_at_19019 :
    auxTerminalLoss B_peel R_peel delta_u_peel + 2 / 100000 < B_peel ∧
      auxFixedPoint B_peel R_peel delta_u_peel < B_peel ∧
      auxSourceJump B_peel R_peel delta_u_peel R_0_sched < 55 ∧
      (delta_u_peel / 2) / auxDenom B_peel R_peel delta_u_peel < 2 / 5 := by
  unfold auxTerminalLoss auxFixedPoint auxSourceJump auxDenom
    delta_u_peel B_peel R_peel R_0_sched
  norm_num

/-- Explicit 12-step one-pass (`M = 1`) bulk-peeling rational ladder bridging
`[B_peel, R_peel] = [0.95095, 1.0173]` at `2 * B_peel = 1.9019`. -/
def peelingSteps19019 : List PeelingStepR := [
  ⟨19019 / 20000, 951031 / 1000000, 825929 / 1000000⟩,
  ⟨951031 / 1000000, 475589 / 500000, 825951 / 1000000⟩,
  ⟨475589 / 500000, 951439 / 1000000, 825989 / 1000000⟩,
  ⟨951439 / 1000000, 951907 / 1000000, 413029 / 500000⟩,
  ⟨951907 / 1000000, 190549 / 200000, 826181 / 1000000⟩,
  ⟨190549 / 200000, 477121 / 500000, 826401 / 1000000⟩,
  ⟨477121 / 500000, 956909 / 1000000, 103349 / 125000⟩,
  ⟨956909 / 1000000, 961649 / 1000000, 827487 / 1000000⟩,
  ⟨961649 / 1000000, 970017 / 1000000, 103589 / 125000⟩,
  ⟨970017 / 1000000, 984627 / 1000000, 166169 / 200000⟩,
  ⟨984627 / 1000000, 63103 / 62500, 417241 / 500000⟩,
  ⟨63103 / 62500, 10173 / 10000, 840467 / 1000000⟩
]

theorem peelingSteps19019_valid :
    PeelingChainValidAt B_peel kappa_peel mu_peel margin_peel
      peelingSteps19019 B_peel R_peel := by
  simp only [PeelingChainValidAt, PeelingStepValidAt, peelingSteps19019,
    B_peel, R_peel, kappa_peel, mu_peel, margin_peel]
  norm_num

/-- Complete constructive rational certificate at `2 * B_peel = 1.9019 < C_tri`. -/
theorem stage3_peeling_feasible_at_19019 :
    peelingSteps19019.length = 12 ∧
      PeelingChainValidAt B_peel kappa_peel mu_peel margin_peel
        peelingSteps19019 B_peel R_peel ∧
      C_m < 2 * B_peel ∧
      2 * B_peel < C_tri :=
  ⟨rfl, peelingSteps19019_valid, two_B_peel_separation.1, two_B_peel_separation.2.1⟩

/-! ## Part 4: Arbitrary-`ε` Corank-Free Achievability of Coppersmith's Constant `C_m` -/

/-- Exact pass-1 bulk anchor cutoff at half-exponent `B`, rational filter level `P`, and margin `m`:
`a1_univ B P m := 2 * B - 1 / (3 * kappa_u * P) - (1 / kappa_u + kappa_u * B) / (3 * (B - eta_copp)) - m`. -/
def a1_univ (B P m : ℝ) : ℝ :=
  2 * B - 1 / (3 * kappa_u * P) - (1 / kappa_u + kappa_u * B) / (3 * (B - eta_copp)) - m

/-- Uniform `n`-step arithmetic-progression one-pass bulk-peeling ladder reusing `(kappa_u, eta_copp)`. -/
def uniformPeelingLadder (B m : ℝ) : ℕ → ℝ → ℝ → List PeelingStepR
  | 0, _, _ => []
  | n + 1, cur, dP =>
      ⟨cur, cur + dP, a1_univ B cur m⟩ :: uniformPeelingLadder B m n (cur + dP) dP

lemma uniformPeelingLadder_ne_nil (B m cur dP : ℝ) {n : ℕ} (hn : 0 < n) :
    uniformPeelingLadder B m n cur dP ≠ [] := by
  cases n with
  | zero => omega
  | succ k => simp [uniformPeelingLadder]

lemma uniformPeelingLadder_chain {B margin shift R_target dP : ℝ}
    (hstep : ∀ cur : ℝ, B ≤ cur → cur + dP ≤ R_target →
      PeelingStepValidAt B kappa_u eta_copp margin ⟨cur, cur + dP, a1_univ B cur shift⟩)
    (hdP : 0 < dP) :
    ∀ (n : ℕ) (cur : ℝ),
      B ≤ cur → cur + (n : ℝ) * dP ≤ R_target →
      PeelingChainValidAt B kappa_u eta_copp margin
        (uniformPeelingLadder B shift n cur dP) cur (cur + (n : ℝ) * dP)
  | 0, cur, _, _ => by simp [uniformPeelingLadder, PeelingChainValidAt]
  | k + 1, cur, hlo, hhi => by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) * dP := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hdP)
      have hcur_hi : cur + dP ≤ R_target := by push_cast at hhi; linarith
      have hnext_hi : (cur + dP) + (k : ℝ) * dP ≤ R_target := by push_cast at hhi; linarith
      refine ⟨rfl, hstep cur hlo hcur_hi, ?_⟩
      have hih := uniformPeelingLadder_chain hstep hdP k (cur + dP) (by linarith) hnext_hi
      have heq : (cur + dP) + (k : ℝ) * dP = cur + ((k + 1 : ℕ) : ℝ) * dP := by
        push_cast; ring
      rw [← heq]
      exact hih

/-- Core algebraic identity & positivity for a single pass-1 bulk-peeling step on `[P, P + dP]`
at `B = b_copp + delta` (`0 < delta ≤ 1 / 2000`), `B ≤ P`, `P + dP ≤ 103 / 100`, using the
universal Coppersmith pool `(kappa_u, eta_copp)`. -/
lemma universal_peeling_step_valid
    {delta P dP : ℝ}
    (hd0 : 0 < delta) (hd_hi : delta ≤ 1 / 2000)
    (hP_lo : b_copp + delta ≤ P)
    (hdP0 : 0 < dP) (hdP_hi : dP ≤ delta / 2)
    (hP_hi : P + dP ≤ 103 / 100) :
    PeelingStepValidAt (b_copp + delta) kappa_u eta_copp (delta / 10)
      ⟨P, P + dP, a1_univ (b_copp + delta) P (delta / 2)⟩ := by
  set B : ℝ := b_copp + delta with hB_def
  set a0 : ℝ := B - eta_copp with ha0_def
  set m : ℝ := delta / 10 with hm_def
  set a1 : ℝ := a1_univ B P (delta / 2) with ha1_def
  obtain ⟨hbc1, hbc2⟩ := b_copp_bounds
  obtain ⟨hac1, hac2⟩ := a_copp_bounds
  obtain ⟨hku1, hku2⟩ := kappa_u_bounds
  have heta_eq : eta_copp = b_copp - a_copp := rfl
  have ha0_eq : a0 = a_copp + delta := by
    rw [ha0_def, hB_def, heta_eq]
    ring
  have ha0_pos : 0 < a0 := by rw [ha0_eq]; linarith only [hac1, hd0]
  have hP_pos : 0 < P := by
    have hPlo' : b_copp + delta ≤ P := by rw [← hB_def]; exact hP_lo
    linarith only [hPlo', hbc1, hd0]
  have hku_pos : 0 < kappa_u := kappa_u_pos
  have hbc_pos : 0 < b_copp := b_copp_pos
  have hac_pos : 0 < a_copp := a_copp_pos
  have heta_pos : 0 < eta_copp := eta_copp_pos
  -- Exact Coppersmith balance equations:
  have hrl_copp : 1 / (3 * kappa_u * b_copp) = 2 * eta_copp := rational_loss_eq_two_eta
  have hal_copp : 1 / kappa_u + kappa_u * b_copp = 3 * a_copp ^ 2 := by
    have h1 := algebraic_loss_eq_a
    have h3a_ne : (3 * a_copp : ℝ) ≠ 0 := ne_of_gt (by positivity)
    linarith [(div_eq_iff h3a_ne).mp h1]
  -- Rational loss at P expressed via `2 * eta_copp * (b_copp / P)`:
  have hrl_P : 1 / (3 * kappa_u * P) = (2 * eta_copp * b_copp) / P := by
    have h1 : 1 / (3 * kappa_u * P) = (1 / (3 * kappa_u * b_copp)) * (b_copp / P) := by
      field_simp [ne_of_gt hku_pos, ne_of_gt hbc_pos, ne_of_gt hP_pos]
    rw [h1, hrl_copp]
    ring
  set s : ℝ := P - B with hs_def
  have hs_nn : 0 ≤ s := sub_nonneg.mpr hP_lo
  have hP_decomp : P = b_copp + delta + s := by rw [hs_def, hB_def]; ring
  have hrl_diff : 2 * eta_copp - 1 / (3 * kappa_u * P) = (2 * eta_copp * (delta + s)) / P := by
    rw [hrl_P, hP_decomp]
    field_simp [ne_of_gt hP_pos]
    ring
  -- Algebraic bulk loss difference at `B = b_copp + delta` and `a0 = a_copp + delta`:
  have hal_diff :
      a_copp - (1 / kappa_u + kappa_u * B) / (3 * a0) =
        ((3 * a_copp - kappa_u) * delta) / (3 * a0) := by
    have hnum_B : 1 / kappa_u + kappa_u * B = 3 * a_copp ^ 2 + kappa_u * delta := by
      rw [hB_def]
      have hdist_kb : kappa_u * (b_copp + delta) = kappa_u * b_copp + kappa_u * delta := by ring
      linarith only [hal_copp, hdist_kb]
    rw [hnum_B, ha0_eq]
    have h3a0_ne : (3 * (a_copp + delta) : ℝ) ≠ 0 := ne_of_gt (by linarith only [hac1, hd0])
    field_simp [h3a0_ne]
    ring
  have h3ac_ku_pos : 0 < ((3 * a_copp - kappa_u) * delta) / (3 * a0) := by
    apply div_pos
    · exact mul_pos (by linarith only [hac1, hku2]) hd0
    · positivity
  -- Exact decomposition of `rhs := B - 1 / (3 * kappa_u * P) + eta_copp` and `a1`:
  have hB_eta : B = a_copp + eta_copp + delta := by
    rw [hB_def, heta_eq]
    ring
  set rhs : ℝ := B - 1 / (3 * kappa_u * P) + eta_copp with hrhs_def
  have hrhs_eq : rhs = a_copp + delta + (2 * eta_copp * (delta + s)) / P := by
    rw [hrhs_def, hB_eta]
    linarith only [hrl_diff]
  have hrhs_ge_a0 : a0 ≤ rhs := by
    rw [ha0_eq, hrhs_eq]
    have hnn : 0 ≤ (2 * eta_copp * (delta + s)) / P :=
      div_nonneg (mul_nonneg (by positivity) (by linarith only [hd0, hs_nn])) (le_of_lt hP_pos)
    linarith only [hnn]
  have ha1_eq : a1 = rhs + delta / 2 + ((3 * a_copp - kappa_u) * delta) / (3 * a0) := by
    rw [ha1_def]
    unfold a1_univ
    rw [← ha0_def]
    linarith only [hrhs_def, hB_eta, hal_diff]
  have ha1_gt_rhs : rhs + delta / 2 < a1 := by linarith only [ha1_eq, h3ac_ku_pos]
  have ha1_pos : 0 < a1 := by linarith only [ha0_pos, hrhs_ge_a0, ha1_gt_rhs, hd0]
  -- Upper bound `a1 + m ≤ B` (`P ≤ 103 / 100`):
  have hP_le : P ≤ 103 / 100 := by linarith only [hP_hi, hdP0]
  have heta_bounds : (1250 : ℝ) / 10000 ≤ eta_copp ∧ eta_copp ≤ 1251 / 10000 := by
    rw [heta_eq]; constructor <;> linarith only [hbc1, hbc2, hac1, hac2]
  have hrl_num_lb : (230 : ℝ) / 1000 ≤ 1 / (3 * kappa_u * P) := by
    have h1 : (2 * eta_copp * b_copp) / (103 / 100) ≤ 1 / (3 * kappa_u * P) := by
      rw [hrl_P]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hP_le
    have hprod : (1250 / 10000 : ℝ) * (1901883 / 2000000) ≤ eta_copp * b_copp :=
      mul_le_mul heta_bounds.1 (le_of_lt hbc1) (by norm_num) (le_of_lt heta_pos)
    linarith only [h1, hprod]
  have hal_lb : a_copp - delta ≤ (1 / kappa_u + kappa_u * B) / (3 * a0) := by
    have hub : ((3 * a_copp - kappa_u) * delta) / (3 * a0) ≤ delta := by
      rw [div_le_iff₀ (by positivity), ha0_eq]
      have hstep : 3 * a_copp - kappa_u ≤ 3 * (a_copp + delta) := by linarith only [hku_pos, hd0]
      calc
        (3 * a_copp - kappa_u) * delta ≤ (3 * (a_copp + delta)) * delta :=
          mul_le_mul_of_nonneg_right hstep (le_of_lt hd0)
        _ = delta * (3 * (a_copp + delta)) := by ring
    linarith only [hal_diff, hub]
  have ha1_ub : a1 + m ≤ B := by
    rw [ha1_def, hm_def]
    unfold a1_univ
    rw [← ha0_def]
    linarith only [hB_eta, heta_bounds.2, hrl_num_lb, hal_lb, hd_hi]
  -- Work-cap bound `B - 1 / (3 * kappa_u * P) + eta_copp + 1 / 10 ≤ B`:
  have hwork : B - 1 / (3 * kappa_u * P) + eta_copp + 1 / 10 ≤ B := by
    linarith only [heta_bounds.2, hrl_num_lb]
  -- Bulk pass-1 smoothness slack:
  have hbulk_sl :
      (1 / kappa_u + kappa_u * B) / (3 * a0) + a1 + m ≤ 2 * B - 1 / (3 * kappa_u * P) := by
    rw [ha1_def, hm_def]
    unfold a1_univ
    rw [← ha0_def]
    linarith only [hd0]
  -- Stage-3 source smoothness slack `(1 / kappa_u + kappa_u * (P + dP + B) / 2) / (3 * a1) + m ≤ rhs`:
  have hsrc_sl :
      (1 / kappa_u + kappa_u * (P + dP + B) / 2) / (3 * a1) + m ≤ rhs := by
    have hrew_goal_iff :
        (1 / kappa_u + kappa_u * (P + dP + B) / 2) / (3 * a1) + m ≤ rhs ↔
          1 / kappa_u + kappa_u * (P + dP + B) / 2 ≤ 3 * a1 * (rhs - m) := by
      rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity), mul_comm (rhs - m) (3 * a1)]
    rw [hrew_goal_iff]
    have hac_lt_rhs : a_copp < rhs :=
      lt_of_lt_of_le (by rw [ha0_eq]; linarith only [hd0]) hrhs_ge_a0
    -- Compare `3 * a1 * (rhs - m)` against `3 * rhs ^ 2`:
    have ha1_rhs_lb : 3 * rhs ^ 2 + (11 / 10) * rhs * delta ≤ 3 * a1 * (rhs - m) := by
      rw [hm_def]
      have h1 : rhs + delta / 2 ≤ a1 := le_of_lt ha1_gt_rhs
      have hrm_nn : 0 ≤ rhs - delta / 10 := by
        linarith only [hac_lt_rhs, hac1, hd_hi]
      have hmul : 3 * (rhs + delta / 2) * (rhs - delta / 10) ≤ 3 * a1 * (rhs - delta / 10) :=
        mul_le_mul_of_nonneg_right (by linarith only [h1]) hrm_nn
      have hexp :
          3 * (rhs + delta / 2) * (rhs - delta / 10) =
            3 * rhs ^ 2 + (6 / 5) * rhs * delta - (3 / 20) * delta ^ 2 := by ring
      have hd_rhs : (3 / 20) * delta ≤ (1 / 10) * rhs := by
        linarith only [hac_lt_rhs, hac1, hd_hi]
      have hd_rhs2 : (3 / 20) * delta ^ 2 ≤ (1 / 10) * rhs * delta := by
        have hmd := mul_le_mul_of_nonneg_right hd_rhs (le_of_lt hd0)
        have hsqd : (3 / 20) * delta * delta = (3 / 20) * delta ^ 2 := by ring
        linarith only [hmd, hsqd]
      linarith only [hmul, hexp, hd_rhs2]
    -- Now compare `3 * rhs ^ 2` against `1 / kappa_u + kappa_u * (P + B) / 2`:
    have hrhs_lb2 : a_copp + delta + (2 * eta_copp / (103 / 100)) * s ≤ rhs := by
      rw [hrhs_eq]
      have h1 : (2 * eta_copp * s) / P ≤ (2 * eta_copp * (delta + s)) / P := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hP_pos)
        have h2ed : 0 ≤ 2 * eta_copp * delta := mul_nonneg (by positivity) (le_of_lt hd0)
        have hdist : 2 * eta_copp * (delta + s) - 2 * eta_copp * s = 2 * eta_copp * delta := by ring
        linarith only [h2ed, hdist]
      have h2 : (2 * eta_copp / (103 / 100)) * s ≤ (2 * eta_copp * s) / P := by
        rw [show (2 * eta_copp / (103 / 100)) * s = (2 * eta_copp * s) / (103 / 100) by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hP_le
      linarith only [h1, h2]
    have hsq_lb :
        3 * (a_copp + delta + (2 * eta_copp / (103 / 100)) * s) ^ 2 ≤ 3 * rhs ^ 2 := by
      set u0 : ℝ := a_copp + delta + (2 * eta_copp / (103 / 100)) * s
      have hu0_nn : 0 ≤ u0 := by unfold u0; positivity
      have hu0_le : u0 ≤ rhs := hrhs_lb2
      have hdiff_sq : 3 * rhs ^ 2 - 3 * u0 ^ 2 = 3 * (rhs - u0) * (rhs + u0) := by ring
      have hprod_nn : 0 ≤ 3 * (rhs - u0) * (rhs + u0) :=
        mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hu0_le)) (by linarith only [hu0_nn, hu0_le])
      linarith only [hdiff_sq, hprod_nn]
    have hnum_eq :
        1 / kappa_u + kappa_u * (P + dP + B) / 2 =
          3 * a_copp ^ 2 + kappa_u * delta + (kappa_u / 2) * s + (kappa_u / 2) * dP := by
      have hPB : P + dP + B = 2 * b_copp + 2 * delta + s + dP := by
        rw [hP_decomp, hB_def]; ring
      rw [hPB]
      have hdist_ku :
          kappa_u * (2 * b_copp + 2 * delta + s + dP) / 2 =
            kappa_u * b_copp + kappa_u * delta + (kappa_u / 2) * s + (kappa_u / 2) * dP := by ring
      linarith only [hal_copp, hdist_ku]
    have hsl_s : (kappa_u / 2) * s ≤ 6 * a_copp * (2 * eta_copp / (103 / 100)) * s := by
      apply mul_le_mul_of_nonneg_right _ hs_nn
      have hprod_ae : (825908 / 1000000 : ℝ) * (1250 / 10000) ≤ a_copp * eta_copp :=
        mul_le_mul (le_of_lt hac1) heta_bounds.1 (by norm_num) (le_of_lt hac_pos)
      linarith only [hku2, hprod_ae]
    have hsl_dP : (kappa_u / 2) * dP ≤ (11 / 10) * rhs * delta := by
      have hrhs_ac : (825908 : ℝ) / 1000000 ≤ rhs :=
        le_trans (le_of_lt hac1) (le_of_lt hac_lt_rhs)
      have h1 : (kappa_u / 2) * dP ≤ ((1401755 / 1000000) / 2) * (delta / 2) :=
        mul_le_mul (by linarith only [hku2]) hdP_hi (le_of_lt hdP0) (by norm_num)
      have h2 : (11 / 10) * ((825908 : ℝ) / 1000000) * delta ≤ (11 / 10) * rhs * delta :=
        mul_le_mul_of_nonneg_right (by linarith only [hrhs_ac]) (le_of_lt hd0)
      linarith only [h1, h2, hd0]
    have hsq_expand :
        3 * a_copp ^ 2 + 6 * a_copp * delta + 6 * a_copp * (2 * eta_copp / (103 / 100)) * s ≤
          3 * (a_copp + delta + (2 * eta_copp / (103 / 100)) * s) ^ 2 := by
      have hid :
          3 * (a_copp + delta + (2 * eta_copp / (103 / 100)) * s) ^ 2 -
            (3 * a_copp ^ 2 + 6 * a_copp * delta +
              6 * a_copp * (2 * eta_copp / (103 / 100)) * s) =
          3 * delta ^ 2 + 6 * delta * ((2 * eta_copp / (103 / 100)) * s) +
            3 * ((2 * eta_copp / (103 / 100)) * s) ^ 2 := by ring
      have hnn :
          0 ≤ 3 * delta ^ 2 + 6 * delta * ((2 * eta_copp / (103 / 100)) * s) +
            3 * ((2 * eta_copp / (103 / 100)) * s) ^ 2 := by positivity
      linarith only [hid, hnn]
    have h6ac_ku : kappa_u * delta ≤ 6 * a_copp * delta :=
      mul_le_mul_of_nonneg_right (by linarith only [hku2, hac1]) (le_of_lt hd0)
    rw [hnum_eq]
    linarith only [ha1_rhs_lb, hsq_lb, hsl_s, hsl_dP, hsq_expand, h6ac_ku]
  -- Analytic progression-room & source-to-bulk coupling margins:
  have hB_lb_num : (1901883 : ℝ) / 2000000 ≤ B := by
    rw [hB_def]; linarith only [hbc1, hd0]
  have hroom : 1 / 2 ≤ 15 * kappa_u * B - 18 / kappa_u := by
    have h18 : 18 / kappa_u ≤ 13 := by
      rw [div_le_iff₀ hku_pos]; linarith only [hku1]
    have h15 : (19 : ℝ) ≤ 15 * kappa_u * B := by
      have hp : (1401752 / 1000000 : ℝ) * (1901883 / 2000000) ≤ kappa_u * B :=
        mul_le_mul (le_of_lt hku1) hB_lb_num (by norm_num) (le_of_lt hku_pos)
      linarith only [hp]
    linarith only [h18, h15]
  have hcoup : 2 * a1 + 2 / (3 * kappa_u * P) + 2 / 5 ≤ 3 * B := by
    have ha1_le_B : a1 ≤ B := by
      have hub_m : a1 + delta / 10 ≤ B := by rw [← hm_def]; exact ha1_ub
      linarith only [hub_m, hd0]
    have hrl_ub : 2 / (3 * kappa_u * P) ≤ 4 * eta_copp := by
      have h1 : 1 / (3 * kappa_u * P) ≤ 1 / (3 * kappa_u * b_copp) := by
        apply one_div_le_one_div_of_le (by positivity)
        have hbc_P : b_copp ≤ P := by
          have hPlo' : b_copp + delta ≤ P := by rw [← hB_def]; exact hP_lo
          linarith only [hPlo', hd0]
        exact mul_le_mul_of_nonneg_left hbc_P (by positivity)
      have h2div : 2 / (3 * kappa_u * P) = 2 * (1 / (3 * kappa_u * P)) := by ring
      linarith only [hrl_copp, h1, h2div]
    linarith only [ha1_le_B, hrl_ub, hB_lb_num, heta_bounds.2]
  -- Assemble all conjuncts of `PeelingStepValidAt` without `whnf` unfolding of `ℝ` constants:
  refine mk_peelingStepValidAt
    (B := B) (kappa := kappa_u) (mu := eta_copp) (margin := m)
    (pLo := P) (pHi := P + dP) (a1 := a1)
    hP_pos (by linarith only [hdP0]) ?_ ?_ ha1_ub hku_pos ?_ hwork ?_ ?_ hroom hcoup
  · rw [← ha0_def]; exact ha0_pos
  · rw [← ha0_def, hm_def]; linarith only [hrhs_ge_a0, ha1_gt_rhs, hd0]
  · rw [← ha0_def, ha0_eq]; linarith only [hku2, hac1, hd0]
  · rw [← ha0_def]; exact hbulk_sl
  · rw [← hrhs_def]; exact hsrc_sl

/-- **Main Arbitrary-`ε` Corank-Free Coppersmith Achievability Theorem**:
For **every** `ε > 0`, there exist `B > b_copp` with `C_m < 2 * B ∧ 2 * B < C_m + ε`,
`R_aux > B`, strict positive slack `margin > 0`, and a nonempty finite one-pass (`M = 1`)
bulk-peeling ladder `steps : List PeelingStepR` (`steps ≠ []`) reusing the **single** universal
Coppersmith pool `(kappa_u, eta_copp)` (`a0 = B - eta_copp`) across `[B, R_aux]` such that:
* Stage-1 10-screen private + main descent runs strictly below `1.897 < 2 * B`,
* Stage-2 single-field auxiliary descent has strict terminal slack `auxTerminalLoss + margin ≤ B`,
* Stage-3 one-pass bulk peeling + rational ladder satisfies `PeelingChainValidAt` from `B` to `R_aux`. -/
theorem exists_corank_free_peeling_schedule_lt_C_m_add_eps
    (eps : ℝ) (heps : 0 < eps) :
    ∃ (B R_aux margin : ℝ) (steps : List PeelingStepR),
      b_copp < B ∧ C_m < 2 * B ∧ 2 * B < C_m + eps ∧
      B < R_aux ∧ 0 < margin ∧ steps ≠ [] ∧
      A_10 < B ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 10 →
        B + max (max hi_alg_10 hi_raw_10) (max lo_max_10 (screen10_window j)) < 1897 / 1000) ∧
      auxTerminalLoss B R_aux ((3 / 2) * B) + margin ≤ B ∧
      (((3 / 2) * B) / 2) / auxDenom B R_aux ((3 / 2) * B) < 2 / 5 ∧
      PeelingChainValidAt B kappa_u eta_copp margin steps B R_aux := by
  set delta : ℝ := min (eps / 4) (1 / 2000)
  have hd0 : 0 < delta := lt_min (by positivity) (by norm_num)
  have hd_eps : delta ≤ eps / 4 := min_le_left _ _
  have hd_hi : delta ≤ 1 / 2000 := min_le_right _ _
  set B : ℝ := b_copp + delta
  set B1 : ℝ := b_copp + delta / 2
  obtain ⟨hbc1, hbc2⟩ := b_copp_bounds
  have hB1_pos : 0 < B1 := by unfold B1; linarith
  have hB_pos : 0 < B := by unfold B; linarith
  set denom1 : ℝ := (9 / 4) * B1 ^ 2 - 1 / B1
  have hB1_bounds : (1901883 : ℝ) / 2000000 < B1 ∧ B1 < 952 / 1000 := by
    unfold B1; constructor <;> linarith
  have hB1_sq_bounds :
      ((1901883 : ℝ) / 2000000) ^ 2 ≤ B1 ^ 2 ∧ B1 ^ 2 ≤ ((952 : ℝ) / 1000) ^ 2 := by
    constructor
    · have := mul_le_mul (le_of_lt hB1_bounds.1) (le_of_lt hB1_bounds.1) (by norm_num) (le_of_lt hB1_pos)
      linarith [show B1 * B1 = B1 ^ 2 by ring]
    · have := mul_le_mul (le_of_lt hB1_bounds.2) (le_of_lt hB1_bounds.2) (le_of_lt hB1_pos) (by norm_num)
      linarith [show B1 * B1 = B1 ^ 2 by ring]
  have hden1_lb : (98 / 100 : ℝ) < denom1 := by
    have hinv : 1 / B1 < 1052 / 1000 := by
      rw [div_lt_div_iff₀ hB1_pos (by norm_num)]
      linarith [hB1_bounds.1]
    unfold denom1
    linarith [hB1_sq_bounds.1]
  have hden1_ub : denom1 < 99 / 100 := by
    have hinv : (1050 : ℝ) / 1000 < 1 / B1 := by
      rw [div_lt_div_iff₀ (by norm_num) hB1_pos]
      linarith [hB1_bounds.2]
    unfold denom1
    linarith [hB1_sq_bounds.2]
  set R_aux : ℝ := 1 / denom1
  have hden1_pos : 0 < denom1 := by linarith
  have hR_bounds : (101 : ℝ) / 100 < R_aux ∧ R_aux < 103 / 100 := by
    unfold R_aux
    constructor
    · rw [div_lt_div_iff₀ (by norm_num) hden1_pos]
      linarith
    · rw [div_lt_div_iff₀ hden1_pos (by norm_num)]
      linarith
  have hB_lt_R : B < R_aux := by unfold B; linarith [hR_bounds.1]
  -- Stage-2 strict terminal slack at `(B, R_aux, (3/2)*B)`:
  have hs2_B1 : 1 / B1 + 1 / R_aux = (9 / 4) * B1 ^ 2 := by
    have h1R : 1 / R_aux = denom1 := by
      unfold R_aux
      exact one_div_one_div denom1
    rw [h1R]
    unfold denom1
    ring
  have hs2_slack : auxTerminalLoss B R_aux ((3 / 2) * B) + delta / 10 ≤ B := by
    unfold auxTerminalLoss
    have hR_pos : 0 < R_aux := by linarith [hR_bounds.1]
    have hrew :
        1 / (3 * ((3 / 2) * B) * R_aux) + (1 / ((3 / 2) * B) + (3 / 2) * B * B) / (3 * B) =
          (2 / (9 * B)) * (1 / B + 1 / R_aux) + B / 2 := by
      field_simp [ne_of_gt hB_pos, ne_of_gt hR_pos]
      ring
    rw [hrew]
    have h1R : 1 / R_aux = (9 / 4) * B1 ^ 2 - 1 / B1 := by linarith [hs2_B1]
    have hB1_B : B1 < B := by unfold B1 B; linarith
    have hinv_B1 : 1 / B < 1 / B1 := one_div_lt_one_div_of_lt hB1_pos hB1_B
    have hsum_le : 1 / B + 1 / R_aux ≤ (9 / 4) * B1 ^ 2 := by linarith
    have hmul_le : (2 / (9 * B)) * (1 / B + 1 / R_aux) ≤ (2 / (9 * B)) * ((9 / 4) * B1 ^ 2) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    have hsimp : (2 / (9 * B)) * ((9 / 4) * B1 ^ 2) = (B1 ^ 2) / (2 * B) := by
      field_simp [ne_of_gt hB_pos]; ring
    rw [hsimp] at hmul_le
    have hgap : (B1 ^ 2) / (2 * B) + B / 2 + delta / 10 ≤ B := by
      have h2B : 0 < 2 * B := by positivity
      have hsub : B - ((B1 ^ 2) / (2 * B) + B / 2) = (B ^ 2 - B1 ^ 2) / (2 * B) := by
        field_simp [ne_of_gt hB_pos]; ring
      have hnum : (delta / 10) * (2 * B) ≤ B ^ 2 - B1 ^ 2 := by
        unfold B B1
        nlinarith
      have hdiv : delta / 10 ≤ (B ^ 2 - B1 ^ 2) / (2 * B) := (le_div_iff₀ h2B).mpr hnum
      linarith
    linarith
  -- Choose integer `L ≥ 1` so `dP := (R_aux - B) / L ≤ delta / 2`:
  obtain ⟨k_nat, hk_nat⟩ := exists_nat_gt ((R_aux - B) / (delta / 2))
  set L : ℕ := k_nat + 1
  have hL_pos : 0 < L := Nat.succ_pos k_nat
  have hL_real_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  set dP : ℝ := (R_aux - B) / (L : ℝ)
  have hdP0 : 0 < dP := div_pos (sub_pos.mpr hB_lt_R) hL_real_pos
  have hdP_hi : dP ≤ delta / 2 := by
    unfold dP
    rw [div_le_iff₀ hL_real_pos]
    have h1 : (R_aux - B) / (delta / 2) < (L : ℝ) := by
      unfold L
      push_cast
      linarith
    have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < delta / 2)).mp h1
    linarith
  set steps : List PeelingStepR := uniformPeelingLadder B (delta / 2) L B dP
  have hsteps_ne : steps ≠ [] := uniformPeelingLadder_ne_nil B (delta / 2) B dP hL_pos
  have hchain : PeelingChainValidAt B kappa_u eta_copp (delta / 10) steps B R_aux := by
    have hstep_fn : ∀ cur : ℝ, B ≤ cur → cur + dP ≤ R_aux →
        PeelingStepValidAt B kappa_u eta_copp (delta / 10)
          ⟨cur, cur + dP, a1_univ B cur (delta / 2)⟩ := by
      intro cur hlo hhi
      exact universal_peeling_step_valid hd0 hd_hi hlo hdP0 hdP_hi (by linarith [hR_bounds.2])
    have htot : B + (L : ℝ) * dP = R_aux := by
      unfold dP
      field_simp [ne_of_gt hL_real_pos]
      ring
    have hc := uniformPeelingLadder_chain hstep_fn hdP0 L B (le_refl B) (le_of_eq htot)
    rw [htot] at hc
    exact hc
  have hs1_rate : ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
      B + max (max hi_alg_10 hi_raw_10) (max lo_max_10 (screen10_window j)) < 1897 / 1000 := by
    intro j hj1 hj10
    have hmax : max (max hi_alg_10 hi_raw_10) (max lo_max_10 (screen10_window j)) < 945 / 1000 := by
      simp only [max_lt_iff]
      exact ⟨⟨hi_alg_10_lt, hi_raw_10_lt⟩, ⟨lo_max_10_lt, screen10_all_windows_lt j hj1 hj10⟩⟩
    have hB_ub : B < 952 / 1000 := by unfold B; linarith [hbc2, hd_hi]
    linarith only [hmax, hB_ub]
  have hs2_slope : (((3 / 2) * B) / 2) / auxDenom B R_aux ((3 / 2) * B) < 2 / 5 := by
    unfold auxDenom
    have hB_lb : (95 / 100 : ℝ) < B := by unfold B; linarith [hbc1, hd0]
    have hB_ub : B < 952 / 1000 := by unfold B; linarith [hbc2, hd_hi]
    have hBR_pos : 0 < 3 * ((3 / 2) * B) * R_aux := by
      have hR_pos : 0 < R_aux := by linarith [hR_bounds.1]
      positivity
    have hBR_lb : (4 : ℝ) < 3 * ((3 / 2) * B) * R_aux := by
      have h1 : (95 / 100 : ℝ) * (101 / 100) < B * R_aux :=
        mul_lt_mul hB_lb (le_of_lt hR_bounds.1) (by norm_num) (le_of_lt hB_pos)
      linarith
    have hinv_ub : 1 / (3 * ((3 / 2) * B) * R_aux) < 1 / 4 :=
      one_div_lt_one_div_of_lt (by norm_num) hBR_lb
    have hden_lb : (21 / 10 : ℝ) < 3 * (B - 1 / (3 * ((3 / 2) * B) * R_aux)) := by
      linarith only [hB_lb, hinv_ub]
    rw [div_lt_iff₀ (by linarith only [hden_lb])]
    linarith only [hB_ub, hden_lb]
  refine ⟨B, R_aux, delta / 10, steps, ?_, ?_, ?_, hB_lt_R, by positivity, hsteps_ne, ?_,
    hs1_rate, hs2_slack, hs2_slope, hchain⟩
  · unfold B; linarith
  · unfold B b_copp; linarith
  · unfold B b_copp; linarith
  · unfold B; linarith [A_10_lt_b_copp]

end CoppersmithUnaryPeeling

#print axioms CoppersmithUnaryPeeling.E_cap_nonbinding_iff
#print axioms CoppersmithUnaryPeeling.E_cap_strictly_improves_unpeeled
#print axioms CoppersmithUnaryPeeling.global_polynomial_sieve_coppersmith_lower_bound
#print axioms CoppersmithUnaryPeeling.global_polynomial_sieve_coppersmith_eq_iff
#print axioms CoppersmithUnaryPeeling.two_B_peel_separation
#print axioms CoppersmithUnaryPeeling.stage1_feasible_at_19019
#print axioms CoppersmithUnaryPeeling.stage2_feasible_at_19019
#print axioms CoppersmithUnaryPeeling.stage3_peeling_feasible_at_19019
#print axioms CoppersmithUnaryPeeling.exists_corank_free_peeling_schedule_lt_C_m_add_eps
end
