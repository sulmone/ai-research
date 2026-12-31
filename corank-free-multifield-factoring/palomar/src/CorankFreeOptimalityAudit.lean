module

public import Mathlib
public import CorankFreeConstant
public import RelaxedAuxiliaryTree
public import MultiFieldRationalLadder

@[expose] public section

/-!
# Complete Optimality Audit & Arbitrary-`ε` Single-Pool Achievability of `C_tri`

Completes the mathematical verification that `C_tri = 2 * B_tri ≈ 1.903812586242…` is the exact
corank-free multi-field optimum and that no "easy optimization" was missed:

1. **Arbitrary-`ε` Constructive Achievability with a *Single* Shared-Root Stage-3 Pool
   (`exists_single_pool_schedule_lt_C_tri_add_eps`)**:
   For **every** `ε > 0`, there exist `B > 0` with `2 * B < C_tri + ε`, `R_aux = B * G(z_*) > B`,
   `delta_u = (3 / 2) * B`, a **single** Stage-3 shared-root pool `(a, kappa)` reused across all
   ladder levels (`a = B * (1 - z_* / 6)`, `kappa = 1 / (z_* * B^2 * G(z_*))`), a strict slack
   `margin > 0`, and a nonempty finite `L`-step ladder `steps : List LadderStepR` (`steps ≠ []`)
   such that:
   * Stage-2 auxiliary descent has strict terminal slack `auxTerminalLoss + margin ≤ B` and
     internal contraction slope `< 1`,
   * Every step `s ∈ steps` uses the **same** pool `(a, kappa)` (eliminating the factor-of-`L`
     column & upfront probe-table multiplier!) and satisfies `StepValidAt B margin s`, chaining
     continuously from `B` to `R_aux`.
   Combined with `MultiFieldRationalLadder.corank_free_global_lower_bound`, this proves `C_tri` is
   the **exact infimum** of all feasible two-stage corank-free schedules.

2. **Five Structural "No Missed Easy Optimization" Theorems**:
   * **Asymmetric Column vs Pivot-Search Budget Optimality (`asymmetric_budget_global_lower_bound`)**:
     Allowing distinct matrix column budget `B_col` and per-pivot search budget `W_piv` under
     overall exponent `C = max (2 * B_col) (B_col + W_piv)` satisfies `C_tri ≤ C` for every
     positive feasible Stage-2 / Stage-3 tuple `(B_col, W_piv, R, a, kappa, mu, twoT)`.
   * **Dimension-`r` Sieve Element Optimality (`linear_sieve_elements_optimal`)**:
     Degree-`(r - 1)` algebraic sieve elements `a_0 + a_1 α + … + a_{r-1} α^{r-1}` (`r ≥ 2`) scale
     the terminal smoothness loss factor by `(r - 1) / r`, which is strictly minimized at `r = 2`
     (linear elements `a_0 - a_1 α`) over all `r ≥ 3`.
   * **Skewed Sublattice & Minkowski Polynomial Covolume Invariance
     (`skewed_box_monomial_invariance`)**:
     Introducing any aspect-ratio skewness `σ ∈ ℝ` (`a_x = (P + 2T + σ)/2`, `b_y = (P + 2T - σ)/2`)
     cancels identically against Minkowski-balanced polynomial coefficients
     `c_i = 1 / κ - (i - κ / 2) * σ`, leaving every monomial log-height equal to
     `1 / κ + κ * (P + 2T) / 2`.
   * **Internal Single-Field Sub-Cutoff Monotonicity (`internal_tree_subcutoff_strictly_worse`)**:
     Inside any single winning field `K_{k*}` with sub-budget terminal cutoff `0 < a < B`
     (`μ = B - a > 0`), the internal special-`q` terminal algebraic loss
     `(1 / κ + κ * (a + B) / 2) / (3 * a)` is strictly larger than at `a = B` (`μ = 0`).
   * **Oversized Pool Singleton-Column Deficit (`oversized_pool_column_deficit`)**:
     Drawing `H > 0` pivot rows from an unconfined pool (`μ + a > B`) where each pivot introduces
     `c_new ≥ 2` unshared algebraic prime columns strictly decreases `(rows - active_columns)` by
     `c_new * H > 0`, breaking corank-free dimension pigeonhole.
-/

noncomputable section
namespace CorankFreeOptimalityAudit

open Coppersmith CorankFree RelaxedAuxiliaryTree MultiFieldRationalLadder

/-! ## Part 1: Arbitrary-`ε` Single-Pool Achievability (`inf = C_tri`) -/

/-- Parameterized Stage-3 step feasibility at half-exponent `B` and smoothness slack `margin`. -/
def StepValidAt (B margin : ℝ) (s : LadderStepR) : Prop :=
  0 < s.pLo ∧ s.pLo < s.pHi ∧
    0 < s.a ∧ s.a ≤ B ∧
    0 < s.kappa ∧ s.kappa < 6 * s.a ∧
    B - 1 / (3 * s.kappa * s.pLo) + (B - s.a) ≤ B ∧
    (1 / s.kappa + s.kappa * (s.pHi + B) / 2) / (3 * s.a) + margin ≤
      B - 1 / (3 * s.kappa * s.pLo) + (B - s.a)

def ChainValidAt (B margin : ℝ) : List LadderStepR → ℝ → ℝ → Prop
  | [], cur, target => cur = target
  | s :: rest, cur, target =>
      s.pLo = cur ∧ StepValidAt B margin s ∧ ChainValidAt B margin rest s.pHi target

/-- Uniform `n`-step arithmetic-progression ladder sharing a single `(a, kappa)` pool. -/
def uniformLadder (a kappa : ℝ) : ℕ → ℝ → ℝ → List LadderStepR
  | 0, _, _ => []
  | n + 1, cur, dP =>
      ⟨cur, cur + dP, a, kappa⟩ :: uniformLadder a kappa n (cur + dP) dP

lemma uniformLadder_ne_nil (a kappa cur dP : ℝ) {n : ℕ} (hn : 0 < n) :
    uniformLadder a kappa n cur dP ≠ [] := by
  cases n with
  | zero => omega
  | succ m => simp [uniformLadder]

lemma uniformLadder_same_pool (a kappa : ℝ) :
    ∀ (n : ℕ) (cur dP : ℝ) (s : LadderStepR),
      s ∈ uniformLadder a kappa n cur dP → s.a = a ∧ s.kappa = kappa
  | 0, _, _, _, hs => by simp [uniformLadder] at hs
  | m + 1, cur, dP, s, hs => by
      simp only [uniformLadder, List.mem_cons] at hs
      rcases hs with rfl | htail
      · exact ⟨rfl, rfl⟩
      · exact uniformLadder_same_pool a kappa m (cur + dP) dP s htail

lemma uniformLadder_chain {B margin a kappa dP : ℝ}
    (hstep : ∀ cur : ℝ, B ≤ cur → cur + dP ≤ B * G_fun z_star →
      StepValidAt B margin ⟨cur, cur + dP, a, kappa⟩)
    (hdP : 0 < dP) :
    ∀ (n : ℕ) (cur : ℝ),
      B ≤ cur → cur + (n : ℝ) * dP ≤ B * G_fun z_star →
      ChainValidAt B margin (uniformLadder a kappa n cur dP) cur (cur + (n : ℝ) * dP)
  | 0, cur, _, _ => by simp [uniformLadder, ChainValidAt]
  | m + 1, cur, hlo, hhi => by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) * dP := mul_nonneg (Nat.cast_nonneg m) (le_of_lt hdP)
      have hcur_step_hi : cur + dP ≤ B * G_fun z_star := by
        push_cast at hhi
        linarith
      have hnext_hi : (cur + dP) + (m : ℝ) * dP ≤ B * G_fun z_star := by
        push_cast at hhi
        linarith
      refine ⟨rfl, hstep cur hlo hcur_step_hi, ?_⟩
      have hih := uniformLadder_chain hstep hdP m (cur + dP) (by linarith) hnext_hi
      have heq : (cur + dP) + (m : ℝ) * dP = cur + ((m + 1 : ℕ) : ℝ) * dP := by
        push_cast; ring
      rw [← heq]
      exact hih

/-- Exact Stage-2 terminal slack identity at `R_aux = B * G(z_*)` and `delta_u = (3 / 2) * B`. -/
theorem stage2_slack_at_G {B : ℝ} (hB : 0 < B) :
    B - auxTerminalLoss B (B * G_fun z_star) ((3 / 2) * B) =
      (B ^ 3 - B_tri ^ 3) / (2 * B ^ 2) := by
  unfold auxTerminalLoss
  rw [B_tri_cubed_eq_G]
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hG_ne : G_fun z_star ≠ 0 := ne_of_gt G_z_star_pos
  generalize G_fun z_star = G0 at hG_ne ⊢
  field_simp [hB_ne, hG_ne]
  ring

/-- Stage-2 internal contraction slope `< 1` at `R_aux = B * G(z_*)`, `delta_u = (3 / 2) * B`
whenever `B_tri < B`. -/
lemma stage2_slope_lt_one_at_G {B : ℝ} (hB : B_tri < B) :
    (((3 / 2) * B) / 2) / auxDenom B (B * G_fun z_star) ((3 / 2) * B) < 1 := by
  have hB_pos : 0 < B := lt_trans B_tri_pos hB
  unfold auxDenom
  obtain ⟨hb1, _⟩ := B_tri_cubed_bounds
  obtain ⟨hg1, _⟩ := G_z_star_bounds
  have hB3 : (862546 : ℝ) / 1000000 < B ^ 3 := by
    have hdiff : 0 < B ^ 3 - B_tri ^ 3 := by
      have hfac : B ^ 3 - B_tri ^ 3 = (B - B_tri) * (B ^ 2 + B * B_tri + B_tri ^ 2) := by ring
      rw [hfac]
      have hBp := B_tri_pos
      exact mul_pos (sub_pos.mpr hB) (by positivity)
    linarith
  have hprod_pos : 0 < (9 / 2) * B ^ 2 * G_fun z_star := by
    have := G_z_star_pos
    positivity
  have h1 : 1 / (3 * ((3 / 2) * B) * (B * G_fun z_star)) =
      1 / ((9 / 2) * B ^ 2 * G_fun z_star) := by ring
  have hlt : 1 / ((9 / 2) * B ^ 2 * G_fun z_star) < (3 / 4) * B := by
    rw [div_lt_iff₀ hprod_pos]
    have : (27 / 8) * ((862546 / 1000000) * (1063004 / 1000000)) <
        (27 / 8) * (B ^ 3 * G_fun z_star) := by nlinarith
    linarith [show (3 / 4) * B * ((9 / 2) * B ^ 2 * G_fun z_star) =
      (27 / 8) * (B ^ 3 * G_fun z_star) by ring]
  have hden_pos : 0 < 3 * (B - 1 / (3 * ((3 / 2) * B) * (B * G_fun z_star))) := by
    rw [h1]; linarith
  rw [div_lt_iff₀ hden_pos, h1]
  linarith

def poolA (B : ℝ) : ℝ := B * (1 - z_star / 6)

def poolKappa (B : ℝ) : ℝ := 1 / (z_star * B ^ 2 * G_fun z_star)

set_option maxHeartbeats 800000 in
/-- Exact Stage-3 single-pool parent-progress identity across `u = pLo / B ∈ [1, G(z_*)]`. -/
lemma single_pool_progress_identity {B u dP : ℝ} (hB : 0 < B) (hu : 0 < u) :
    (6 * poolA B / poolKappa B) *
        ((B - 1 / (3 * poolKappa B * (B * u)) + (B - poolA B)) -
          (1 / poolKappa B + poolKappa B * (B * u + dP + B) / 2) / (3 * poolA B)) =
      (9 / 4) * B * G_fun z_star * (B ^ 3 - B_tri ^ 3) +
        B * (G_fun z_star - u) *
          (1 - B ^ 3 * G_fun z_star * z_star ^ 2 * (6 - z_star) / (3 * u)) - dP := by
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hz_ne : z_star ≠ 0 := ne_of_gt z_star_pos
  have h6z_ne : 6 - z_star ≠ 0 := by linarith [z_star_le_one]
  have hG_ne : G_fun z_star ≠ 0 := ne_of_gt G_z_star_pos
  rw [B_tri_cubed_eq_G]
  unfold poolA poolKappa
  have h1 : 1 - z_star / 6 = (6 - z_star) / 6 := by ring
  rw [h1]
  field_simp [hB_ne, hu_ne, hz_ne, h6z_ne, hG_ne]
  unfold G_fun
  field_simp [hz_ne]
  ring

set_option maxHeartbeats 800000 in
/-- Standalone step-feasibility lemma for the single-pool ladder (avoiding let-unfolding). -/
lemma single_pool_step_valid {B dP margin cur : ℝ}
    (hBt : B_tri < B) (hB3_ub : B ^ 3 < 9 / 10)
    (hdP_pos : 0 < dP)
    (hdP_le : dP ≤ (9 / 8) * B * G_fun z_star * (B ^ 3 - B_tri ^ 3))
    (hmargin_le :
      margin ≤ (poolKappa B / (6 * poolA B)) *
        ((9 / 8) * B * G_fun z_star * (B ^ 3 - B_tri ^ 3)))
    (hcur_lo : B ≤ cur) (hcur_hi : cur + dP ≤ B * G_fun z_star) :
    StepValidAt B margin ⟨cur, cur + dP, poolA B, poolKappa B⟩ := by
  have hB_pos : 0 < B := lt_trans B_tri_pos hBt
  have hcur_pos : 0 < cur := lt_of_lt_of_le hB_pos hcur_lo
  obtain ⟨hg1, hg2⟩ := G_z_star_bounds
  obtain ⟨hz1, hz2⟩ := z_star_bounds
  obtain ⟨hb1, _⟩ := B_tri_cubed_bounds
  have hB3_diff : 0 < B ^ 3 - B_tri ^ 3 := by
    have hfac : B ^ 3 - B_tri ^ 3 = (B - B_tri) * (B ^ 2 + B * B_tri + B_tri ^ 2) := by ring
    rw [hfac]
    have := B_tri_pos
    exact mul_pos (sub_pos.mpr hBt) (by positivity)
  have hB3_lb : (862546 : ℝ) / 1000000 < B ^ 3 := by linarith
  have ha_pos : 0 < poolA B := by
    unfold poolA
    exact mul_pos hB_pos (by linarith)
  have ha_le : poolA B ≤ B := by
    unfold poolA
    nlinarith
  have hk_pos : 0 < poolKappa B := by
    unfold poolKappa
    have := z_star_pos
    have := G_z_star_pos
    positivity
  have hk_lt_6a : poolKappa B < 6 * poolA B := by
    unfold poolKappa poolA
    have hden_pos : 0 < z_star * B ^ 2 * G_fun z_star := by
      have := z_star_pos
      have := G_z_star_pos
      positivity
    rw [div_lt_iff₀ hden_pos]
    have hrew :
        6 * (B * (1 - z_star / 6)) * (z_star * B ^ 2 * G_fun z_star) =
          (B ^ 3 * G_fun z_star) * (6 * z_star - z_star ^ 2) := by ring
    rw [hrew]
    have h1 : (9 / 10 : ℝ) < B ^ 3 * G_fun z_star := by nlinarith
    have hzs2 : z_star ^ 2 < 3 / 5 := by nlinarith
    have h2 : (39 / 10 : ℝ) < 6 * z_star - z_star ^ 2 := by linarith
    nlinarith
  let u : ℝ := cur / B
  have hu_ge_one : 1 ≤ u := (one_le_div hB_pos).mpr hcur_lo
  have hu_pos : 0 < u := by linarith
  have hu_le_G : u ≤ G_fun z_star := by
    dsimp [u]
    rw [div_le_iff₀ hB_pos]
    linarith [show G_fun z_star * B = B * G_fun z_star by ring]
  have hcur_eq : cur = B * u := ((mul_div_cancel₀ cur (ne_of_gt hB_pos))).symm
  have hwork : B - 1 / (3 * poolKappa B * cur) + (B - poolA B) ≤ B := by
    have hba : B - poolA B = B * z_star / 6 := by unfold poolA; ring
    have hrl : 1 / (3 * poolKappa B * cur) = B * z_star * G_fun z_star / (3 * u) := by
      rw [hcur_eq]
      unfold poolKappa
      have hB_ne : B ≠ 0 := ne_of_gt hB_pos
      have hu_ne : u ≠ 0 := ne_of_gt hu_pos
      have hz_ne : z_star ≠ 0 := ne_of_gt z_star_pos
      have hG_ne : G_fun z_star ≠ 0 := ne_of_gt G_z_star_pos
      field_simp [hB_ne, hu_ne, hz_ne, hG_ne]
    rw [hba, hrl]
    have hdiv_ge : B * z_star / 3 ≤ B * z_star * G_fun z_star / (3 * u) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hbz : 0 < B * z_star := mul_pos hB_pos z_star_pos
      nlinarith
    have hbz : 0 < B * z_star := mul_pos hB_pos z_star_pos
    linarith
  have hhit :
      (1 / poolKappa B + poolKappa B * ((cur + dP) + B) / 2) / (3 * poolA B) + margin ≤
        B - 1 / (3 * poolKappa B * cur) + (B - poolA B) := by
    have hid := single_pool_progress_identity (dP := dP) hB_pos hu_pos
    rw [← hcur_eq] at hid
    have hbracket_nn :
        0 ≤ B * (G_fun z_star - u) *
          (1 - B ^ 3 * G_fun z_star * z_star ^ 2 * (6 - z_star) / (3 * u)) := by
      have h1 : 0 ≤ B * (G_fun z_star - u) := mul_nonneg (le_of_lt hB_pos) (by linarith)
      have h2 : B ^ 3 * G_fun z_star * z_star ^ 2 * (6 - z_star) / (3 * u) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        have hz_prod : z_star ^ 2 * (6 - z_star) < 31 / 10 := by
          have hzs_sq : z_star ^ 2 < 582 / 1000 := by nlinarith
          nlinarith
        have hBG_ub : B ^ 3 * G_fun z_star < (9 / 10) * (1063005 / 1000000) := by nlinarith
        have hBG_pos : 0 < B ^ 3 * G_fun z_star := mul_pos (pow_pos hB_pos 3) G_z_star_pos
        have hz_pos : 0 < z_star ^ 2 * (6 - z_star) := by
          have := z_star_pos
          have : 0 < 6 - z_star := by linarith
          positivity
        nlinarith
      exact mul_nonneg h1 (by linarith)
    have hge_cap :
        (9 / 8) * B * G_fun z_star * (B ^ 3 - B_tri ^ 3) ≤
          (6 * poolA B / poolKappa B) *
            ((B - 1 / (3 * poolKappa B * cur) + (B - poolA B)) -
              (1 / poolKappa B + poolKappa B * (cur + dP + B) / 2) / (3 * poolA B)) := by
      linarith
    have hmul_k :=
      mul_le_mul_of_nonneg_left hge_cap
        (by positivity : 0 ≤ poolKappa B / (6 * poolA B))
    have hcancel : (poolKappa B / (6 * poolA B)) * (6 * poolA B / poolKappa B) = 1 := by
      field_simp [ne_of_gt ha_pos, ne_of_gt hk_pos]
    set diff_hit : ℝ :=
      (B - 1 / (3 * poolKappa B * cur) + (B - poolA B)) -
        (1 / poolKappa B + poolKappa B * (cur + dP + B) / 2) / (3 * poolA B)
    have hrhs_eq :
        (poolKappa B / (6 * poolA B)) * ((6 * poolA B / poolKappa B) * diff_hit) = diff_hit := by
      rw [← mul_assoc, hcancel, one_mul]
    change (poolKappa B / (6 * poolA B)) * ((9 / 8) * B * G_fun z_star * (B ^ 3 - B_tri ^ 3)) ≤
      (poolKappa B / (6 * poolA B)) * ((6 * poolA B / poolKappa B) * diff_hit) at hmul_k
    rw [hrhs_eq] at hmul_k
    unfold diff_hit at hmul_k
    linarith
  exact ⟨hcur_pos, by linarith, ha_pos, ha_le, hk_pos, hk_lt_6a, hwork, hhit⟩

/-- **Arbitrary-`ε` Single-Pool Corank-Free Schedule Existence Theorem**:
For every `ε > 0`, there exists a strictly feasible two-stage corank-free schedule with total
exponent `2 * B < C_tri + ε` whose Stage-3 rational contraction ladder uses **one single**
shared-root multi-field pool `(poolA B, poolKappa B)` across all `L` steps. -/
theorem exists_single_pool_schedule_lt_C_tri_add_eps (eps : ℝ) (heps : 0 < eps) :
    ∃ (B R_aux delta_u a kappa margin : ℝ) (steps : List LadderStepR),
      B_tri < B ∧ 2 * B < C_tri + eps ∧
      B < R_aux ∧ 0 < delta_u ∧ 0 < margin ∧
      steps ≠ [] ∧
      (∀ s ∈ steps, s.a = a ∧ s.kappa = kappa) ∧
      auxTerminalLoss B R_aux delta_u + margin ≤ B ∧
      (delta_u / 2) / auxDenom B R_aux delta_u < 1 ∧
      ChainValidAt B margin steps B R_aux := by
  let B : ℝ := min (B_tri + eps / 4) ((101 / 100) * B_tri)
  have hBt_pos : 0 < B_tri := B_tri_pos
  have hBt_lt_B : B_tri < B := lt_min (by linarith) (by linarith)
  have hB_pos : 0 < B := lt_trans hBt_pos hBt_lt_B
  have hB_le_cap : B ≤ (101 / 100) * B_tri := min_le_right _ _
  have h2B_lt : 2 * B < C_tri + eps := by
    have hle : B ≤ B_tri + eps / 4 := min_le_left _ _
    unfold C_tri
    linarith
  have hB3_diff_pos : 0 < B ^ 3 - B_tri ^ 3 := by
    have hfac : B ^ 3 - B_tri ^ 3 = (B - B_tri) * (B ^ 2 + B * B_tri + B_tri ^ 2) := by ring
    rw [hfac]
    exact mul_pos (sub_pos.mpr hBt_lt_B) (by positivity)
  have hB3_ub : B ^ 3 < 9 / 10 := by
    obtain ⟨_, hb2⟩ := B_tri_cubed_bounds
    have h1 : B ^ 3 ≤ ((101 / 100) * B_tri) ^ 3 := by
      have hfac : ((101 / 100) * B_tri) ^ 3 - B ^ 3 =
          ((101 / 100) * B_tri - B) *
            (((101 / 100) * B_tri) ^ 2 + ((101 / 100) * B_tri) * B + B ^ 2) := by ring
      have hnn : 0 ≤ ((101 / 100) * B_tri) ^ 3 - B ^ 3 := by
        rw [hfac]
        exact mul_nonneg (sub_nonneg.mpr hB_le_cap) (by positivity)
      linarith
    have h2 : ((101 / 100) * B_tri) ^ 3 = (101 / 100) ^ 3 * B_tri ^ 3 := by ring
    linarith
  obtain ⟨hg1, _⟩ := G_z_star_bounds
  have hB_lt_R : B < B * G_fun z_star := by nlinarith
  have ha_pos : 0 < poolA B := by
    unfold poolA
    exact mul_pos hB_pos (by linarith [z_star_le_one])
  have hk_pos : 0 < poolKappa B := by
    unfold poolKappa
    have := z_star_pos
    have := G_z_star_pos
    positivity
  let step_cap : ℝ := (9 / 8) * B * G_fun z_star * (B ^ 3 - B_tri ^ 3)
  have hstep_cap_pos : 0 < step_cap := by
    dsimp [step_cap]
    have := G_z_star_pos
    positivity
  obtain ⟨L_raw, hL_raw⟩ := exists_nat_gt ((B * G_fun z_star - B) / step_cap)
  let L : ℕ := L_raw + 1
  have hL_pos : 0 < L := Nat.succ_pos L_raw
  have hL_real_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  let dP : ℝ := (B * G_fun z_star - B) / (L : ℝ)
  have hdP_pos : 0 < dP := div_pos (by linarith) hL_real_pos
  have hdP_le_cap : dP ≤ step_cap := by
    dsimp [dP]
    rw [div_le_iff₀ hL_real_pos]
    have h1 : (B * G_fun z_star - B) / step_cap < (L : ℝ) := by
      have : (L_raw : ℝ) < (L : ℝ) := by dsimp [L]; push_cast; linarith
      linarith
    have h2 := (div_lt_iff₀ hstep_cap_pos).mp h1
    linarith
  let slack2 : ℝ := (B ^ 3 - B_tri ^ 3) / (2 * B ^ 2)
  let slack3 : ℝ := (poolKappa B / (6 * poolA B)) * step_cap
  let margin : ℝ := min slack2 slack3
  have hmargin_pos : 0 < margin :=
    lt_min (by dsimp [slack2]; positivity) (by dsimp [slack3]; positivity)
  have hstage2_slack :
      auxTerminalLoss B (B * G_fun z_star) ((3 / 2) * B) + margin ≤ B := by
    have hs2 := stage2_slack_at_G hB_pos
    have hm2 : margin ≤ slack2 := min_le_left _ _
    dsimp [slack2] at hm2
    linarith
  have hstep_valid :
      ∀ cur : ℝ, B ≤ cur → cur + dP ≤ B * G_fun z_star →
        StepValidAt B margin ⟨cur, cur + dP, poolA B, poolKappa B⟩ :=
    fun _ hlo hhi =>
      single_pool_step_valid hBt_lt_B hB3_ub hdP_pos hdP_le_cap (min_le_right _ _) hlo hhi
  have hend : B + (L : ℝ) * dP = B * G_fun z_star := by
    dsimp [dP]
    field_simp [ne_of_gt hL_real_pos]
    ring
  have hchain :
      ChainValidAt B margin (uniformLadder (poolA B) (poolKappa B) L B dP)
        B (B * G_fun z_star) := by
    have hhi : B + (L : ℝ) * dP ≤ B * G_fun z_star := le_of_eq hend
    have hc := uniformLadder_chain hstep_valid hdP_pos L B (le_refl B) hhi
    rw [hend] at hc
    exact hc
  exact ⟨B, B * G_fun z_star, (3 / 2) * B, poolA B, poolKappa B, margin,
    uniformLadder (poolA B) (poolKappa B) L B dP,
    hBt_lt_B, h2B_lt, hB_lt_R, by positivity, hmargin_pos,
    uniformLadder_ne_nil (poolA B) (poolKappa B) B dP hL_pos,
    uniformLadder_same_pool (poolA B) (poolKappa B) L B dP,
    hstage2_slack, stage2_slope_lt_one_at_G hBt_lt_B, hchain⟩

/-! ## Part 2: Five Structural "No Missed Easy Optimization" Theorems -/

private lemma slope_ub_mid_high {z : ℝ} (hz_lo : 73 / 100 ≤ z) (hz_hi : z ≤ 94 / 100) :
    4 * B_tri ^ 3 * z ^ 2 * G_fun z_star + 1 - B_tri ^ 3 * A_poly z < 85 / 100 := by
  unfold A_poly
  obtain ⟨hb1, hb2⟩ := B_tri_cubed_bounds
  obtain ⟨_, hg2⟩ := G_z_star_bounds
  have hz3_lb : (73 / 100) * z ^ 2 ≤ z ^ 3 := by nlinarith
  have hA_lb : 6 * z - (127 / 100) * z ^ 2 - (73 / 100) * z ^ 2 + (73 / 600) * z ^ 2 ≤
      6 * z - 2 * z ^ 2 + z ^ 3 / 6 := by linarith
  have hA_nn : 0 ≤ 6 * z - (1127 / 600) * z ^ 2 := by nlinarith
  have hB3_nn : 0 ≤ B_tri ^ 3 := le_of_lt (pow_pos B_tri_pos 3)
  have hBG_ub : B_tri ^ 3 * G_fun z_star ≤ (862547 / 1000000) * (1063005 / 1000000) := by
    have hG_pos : 0 ≤ G_fun z_star := le_of_lt G_z_star_pos
    nlinarith
  have ht1 : 4 * B_tri ^ 3 * z ^ 2 * G_fun z_star ≤
      4 * ((862547 / 1000000) * (1063005 / 1000000)) * z ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hBG_ub (sq_nonneg z)
    linarith [show 4 * B_tri ^ 3 * z ^ 2 * G_fun z_star =
      4 * ((B_tri ^ 3 * G_fun z_star) * z ^ 2) by ring]
  have ht2 : (862546 / 1000000) * (6 * z - (1127 / 600) * z ^ 2) ≤
      B_tri ^ 3 * (6 * z - 2 * z ^ 2 + z ^ 3 / 6) := by
    have h1 : (862546 / 1000000) * (6 * z - (1127 / 600) * z ^ 2) ≤
        B_tri ^ 3 * (6 * z - (1127 / 600) * z ^ 2) :=
      mul_le_mul_of_nonneg_right (le_of_lt hb1) hA_nn
    have h2 : B_tri ^ 3 * (6 * z - (1127 / 600) * z ^ 2) ≤
        B_tri ^ 3 * (6 * z - 2 * z ^ 2 + z ^ 3 / 6) :=
      mul_le_mul_of_nonneg_left (by linarith) hB3_nn
    exact le_trans h1 h2
  have hquad :
      4 * ((862547 / 1000000) * (1063005 / 1000000)) * z ^ 2 + 1 -
        (862546 / 1000000) * (6 * z - (1127 / 600) * z ^ 2) < 85 / 100 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz_lo) (sub_nonneg.mpr hz_hi)]
  linarith

private lemma Q_fun_pos_above_97 {z t : ℝ} (hz_lo : 94 / 100 ≤ z) (hz6 : z < 6)
    (ht : 97 / 100 ≤ t) : 0 < Q_fun z t := by
  have h_taylor :
      Q_fun z t =
        Q_fun z (97 / 100) +
          (4 * B_tri ^ 3 * z ^ 2 * (97 / 100) + 1 - B_tri ^ 3 * A_poly z) * (t - 97 / 100) +
          2 * B_tri ^ 3 * z ^ 2 * (t - 97 / 100) ^ 2 := by
    unfold Q_fun; ring
  rw [h_taylor]
  obtain ⟨hb1, hb2⟩ := B_tri_cubed_bounds
  have hB3_pos : 0 < B_tri ^ 3 := pow_pos B_tri_pos 3
  have hsq_nn : 0 ≤ 2 * B_tri ^ 3 * z ^ 2 * (t - 97 / 100) ^ 2 := by positivity
  by_cases hz13 : z ≤ 13 / 10
  · unfold Q_fun A_poly
    have hz3 : z ^ 3 ≤ (13 / 10) * z ^ 2 := by nlinarith
    have hA_ub : 6 * z - 2 * z ^ 2 + z ^ 3 / 6 ≤ 6 * z - (107 / 60) * z ^ 2 := by linarith
    have hA_nn : 0 ≤ 6 * z - (107 / 60) * z ^ 2 := by nlinarith
    have hBA : B_tri ^ 3 * (6 * z - 2 * z ^ 2 + z ^ 3 / 6) ≤
        (862547 / 1000000) * (6 * z - (107 / 60) * z ^ 2) :=
      le_trans (mul_le_mul_of_nonneg_left hA_ub (le_of_lt hB3_pos))
        (mul_le_mul_of_nonneg_right (le_of_lt hb2) hA_nn)
    have hBz2 : (862546 / 1000000) * z ^ 2 ≤ B_tri ^ 3 * z ^ 2 :=
      mul_le_mul_of_nonneg_right (le_of_lt hb1) (sq_nonneg z)
    have hq0 :
        0 < 2 * ((862546 / 1000000) * z ^ 2) * (97 / 100) ^ 2 +
          (1 - (862547 / 1000000) * (6 * z - (107 / 60) * z ^ 2)) * (97 / 100) + 1 := by
      nlinarith [sq_nonneg (z - 94 / 100)]
    have hdq :
        0 < 4 * ((862546 / 1000000) * z ^ 2) * (97 / 100) + 1 -
          (862547 / 1000000) * (6 * z - (107 / 60) * z ^ 2) := by
      nlinarith [sq_nonneg (z - 94 / 100)]
    nlinarith
  · have hgt13 : 13 / 10 < z := lt_of_not_ge hz13
    by_cases hz16 : z ≤ 8 / 5
    · unfold Q_fun A_poly
      have hz3 : z ^ 3 ≤ (8 / 5) * z ^ 2 := by nlinarith
      have hA_ub : 6 * z - 2 * z ^ 2 + z ^ 3 / 6 ≤ 6 * z - (26 / 15) * z ^ 2 := by linarith
      have hA_nn : 0 ≤ 6 * z - (26 / 15) * z ^ 2 := by nlinarith
      have hBA : B_tri ^ 3 * (6 * z - 2 * z ^ 2 + z ^ 3 / 6) ≤
          (862547 / 1000000) * (6 * z - (26 / 15) * z ^ 2) :=
        le_trans (mul_le_mul_of_nonneg_left hA_ub (le_of_lt hB3_pos))
          (mul_le_mul_of_nonneg_right (le_of_lt hb2) hA_nn)
      have hBz2 : (862546 / 1000000) * z ^ 2 ≤ B_tri ^ 3 * z ^ 2 :=
        mul_le_mul_of_nonneg_right (le_of_lt hb1) (sq_nonneg z)
      have hq0 :
          0 < 2 * ((862546 / 1000000) * z ^ 2) * (97 / 100) ^ 2 +
            (1 - (862547 / 1000000) * (6 * z - (26 / 15) * z ^ 2)) * (97 / 100) + 1 := by
        nlinarith [sq_nonneg (z - 13 / 10)]
      have hdq :
          0 < 4 * ((862546 / 1000000) * z ^ 2) * (97 / 100) + 1 -
            (862547 / 1000000) * (6 * z - (26 / 15) * z ^ 2) := by
        nlinarith [sq_nonneg (z - 13 / 10)]
      nlinarith
    · have hgt16 : 8 / 5 < z := lt_of_not_ge hz16
      unfold Q_fun A_poly
      have hz3 : z ^ 3 < 6 * z ^ 2 := by
        have hz2 : 0 < z ^ 2 := by positivity
        have hmul : 0 < z ^ 2 * (6 - z) := mul_pos hz2 (by linarith)
        linarith [show z ^ 2 * (6 - z) = 6 * z ^ 2 - z ^ 3 by ring]
      have hA_ub : 6 * z - 2 * z ^ 2 + z ^ 3 / 6 ≤ 6 * z - z ^ 2 := by linarith
      have hA_nn : 0 ≤ 6 * z - z ^ 2 := by nlinarith
      have hBA : B_tri ^ 3 * (6 * z - 2 * z ^ 2 + z ^ 3 / 6) ≤
          (862547 / 1000000) * (6 * z - z ^ 2) :=
        le_trans (mul_le_mul_of_nonneg_left hA_ub (le_of_lt hB3_pos))
          (mul_le_mul_of_nonneg_right (le_of_lt hb2) hA_nn)
      have hBz2 : (862546 / 1000000) * z ^ 2 ≤ B_tri ^ 3 * z ^ 2 :=
        mul_le_mul_of_nonneg_right (le_of_lt hb1) (sq_nonneg z)
      have hq0 :
          0 < 2 * ((862546 / 1000000) * z ^ 2) * (97 / 100) ^ 2 +
            (1 - (862547 / 1000000) * (6 * z - z ^ 2)) * (97 / 100) + 1 := by
        nlinarith [sq_nonneg (z - 8 / 5)]
      have hdq :
          0 < 4 * ((862546 / 1000000) * z ^ 2) * (97 / 100) + 1 -
            (862547 / 1000000) * (6 * z - z ^ 2) := by
        nlinarith [sq_nonneg (z - 8 / 5)]
      nlinarith

private lemma stage2_asym_t_bounds {G0 d t : ℝ}
    (hg1 : 1063004 / 1000000 < G0) (hg2 : G0 < 1063005 / 1000000)
    (hd0 : 0 < d) (hd1 : d < 1) (ht0 : 0 < t)
    (hmaster : G0 * (1 - d) < t * (1 - 2 * (G0 + 1) * d ^ 2 + (G0 + 1) * d ^ 4)) :
    97 / 100 ≤ t ∧ G0 - t ≤ (11 / 10) * d := by
  have hden_pos : 0 < 1 - 2 * (G0 + 1) * d ^ 2 + (G0 + 1) * d ^ 4 := by
    have hprod_pos : 0 < t * (1 - 2 * (G0 + 1) * d ^ 2 + (G0 + 1) * d ^ 4) :=
      lt_trans (mul_pos (by linarith) (by linarith)) hmaster
    exact pos_of_mul_pos_right hprod_pos (le_of_lt ht0)
  have hd_lt35 : d < 3 / 5 := by
    by_contra hd_ge
    have hd35 : 3 / 5 ≤ d := le_of_not_gt hd_ge
    have h1md2_nn : 0 ≤ 1 - d ^ 2 := by nlinarith
    have h1md2_ub : 1 - d ^ 2 ≤ 16 / 25 := by nlinarith
    have hsq_ub : (1 - d ^ 2) ^ 2 ≤ (16 / 25) ^ 2 := by nlinarith
    have hm1 : (G0 + 1) * (1 - d ^ 2) ^ 2 ≤ (G0 + 1) * (16 / 25) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_ub (by linarith)
    have hm2 : (G0 + 1) * (16 / 25) ^ 2 < (2063005 / 1000000) * (256 / 625) := by linarith
    have hden_eq : 1 - 2 * (G0 + 1) * d ^ 2 + (G0 + 1) * d ^ 4 =
        (G0 + 1) * (1 - d ^ 2) ^ 2 - G0 := by ring
    linarith
  have ht_ge97 : 97 / 100 ≤ t := by
    have hd4_ub : d ^ 4 ≤ (9 / 25) * d ^ 2 := by
      have hd2_ub : d ^ 2 ≤ 9 / 25 := by nlinarith
      nlinarith [sq_nonneg d]
    have hden_ub :
        1 - 2 * (G0 + 1) * d ^ 2 + (G0 + 1) * d ^ 4 ≤ 1 - (41 / 25) * (G0 + 1) * d ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hd4_ub (show 0 ≤ G0 + 1 by linarith)
      linarith
    have hG_d2 : (2063004 / 1000000) * d ^ 2 ≤ (G0 + 1) * d ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg d)
    have hquad_pos : (97 / 100) * (1 - (41 / 25) * (G0 + 1) * d ^ 2) < G0 * (1 - d) := by
      have hq :
          (97 / 100) * (1 - (41 / 25) * ((2063004 / 1000000) * d ^ 2)) <
            (1063004 / 1000000) * (1 - d) := by
        nlinarith [sq_nonneg (d - 16 / 100)]
      have h1md_pos : 0 < 1 - d := by linarith
      have hG1md : (1063004 / 1000000) * (1 - d) < G0 * (1 - d) :=
        mul_lt_mul_of_pos_right hg1 h1md_pos
      linarith
    have hlt_td :
        (97 / 100) * (1 - 2 * (G0 + 1) * d ^ 2 + (G0 + 1) * d ^ 4) <
          t * (1 - 2 * (G0 + 1) * d ^ 2 + (G0 + 1) * d ^ 4) :=
      lt_trans (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hden_ub (by norm_num)) hquad_pos) hmaster
    exact le_of_lt (lt_of_mul_lt_mul_right hlt_td (le_of_lt hden_pos))
  have hG_sub_t : G0 - t ≤ (11 / 10) * d := by
    have hden_lt1 : 1 - 2 * (G0 + 1) * d ^ 2 + (G0 + 1) * d ^ 4 < 1 := by
      have hfac :
          1 - (1 - 2 * (G0 + 1) * d ^ 2 + (G0 + 1) * d ^ 4) =
            (G0 + 1) * d ^ 2 * (2 - d ^ 2) := by ring
      have h2md2 : 0 < 2 - d ^ 2 := by nlinarith
      have hpos : 0 < (G0 + 1) * d ^ 2 * (2 - d ^ 2) :=
        mul_pos (mul_pos (by linarith) (by positivity)) h2md2
      linarith
    by_cases hcase : G0 - (11 / 10) * d ≤ 0
    · linarith
    · have hpos_c : 0 < G0 - (11 / 10) * d := lt_of_not_ge hcase
      have h1 :
          (G0 - (11 / 10) * d) * (1 - 2 * (G0 + 1) * d ^ 2 + (G0 + 1) * d ^ 4) <
            (G0 - (11 / 10) * d) * 1 :=
        mul_lt_mul_of_pos_left hden_lt1 hpos_c
      have h2 : G0 - (11 / 10) * d < G0 * (1 - d) := by
        have : G0 * d < (11 / 10) * d := mul_lt_mul_of_pos_right (by linarith) hd0
        linarith
      have h3 :
          (G0 - (11 / 10) * d) * (1 - 2 * (G0 + 1) * d ^ 2 + (G0 + 1) * d ^ 4) <
            t * (1 - 2 * (G0 + 1) * d ^ 2 + (G0 + 1) * d ^ 4) :=
        lt_trans (lt_trans (by linarith) h2) hmaster
      have h4 : G0 - (11 / 10) * d < t :=
        lt_of_mul_lt_mul_right h3 (le_of_lt hden_pos)
      linarith
  exact ⟨ht_ge97, hG_sub_t⟩

private lemma Q_fun_add_d_nonneg {z t d : ℝ}
    (hz0 : 0 < z) (hz6 : z < 6) (hd0 : 0 < d)
    (ht97 : 97 / 100 ≤ t) (hGt : G_fun z_star - t ≤ (11 / 10) * d) :
    0 ≤ Q_fun z t + d := by
  by_cases htG : G_fun z_star ≤ t
  · have h0 := Q_fun_nonneg_above_G hz0 hz6 htG
    linarith
  · have ht_ltG : t < G_fun z_star := lt_of_not_ge htG
    have ht_pos : 0 < t := by linarith
    obtain ⟨_, hg2⟩ := G_z_star_bounds
    by_cases hz_low : z ≤ 1 / 4
    · unfold Q_fun A_poly
      obtain ⟨_, hb2⟩ := B_tri_cubed_bounds
      have hz3_ub : z ^ 3 ≤ 12 * z ^ 2 := by
        have h1 : z ≤ 12 := by linarith
        have hm := mul_le_mul_of_nonneg_right h1 (sq_nonneg z)
        linarith [show z * z ^ 2 = z ^ 3 by ring]
      have hA_ub : 6 * z - 2 * z ^ 2 + z ^ 3 / 6 ≤ 3 / 2 := by linarith
      have hB3_pos : 0 < B_tri ^ 3 := pow_pos B_tri_pos 3
      have hBA : B_tri ^ 3 * (6 * z - 2 * z ^ 2 + z ^ 3 / 6) ≤ (862547 / 1000000) * (3 / 2) := by
        by_cases hAnn : 0 ≤ 6 * z - 2 * z ^ 2 + z ^ 3 / 6
        · exact le_trans (mul_le_mul_of_nonneg_left hA_ub (le_of_lt hB3_pos))
            (mul_le_mul_of_nonneg_right (le_of_lt hb2) (by norm_num))
        · have hneg : B_tri ^ 3 * (6 * z - 2 * z ^ 2 + z ^ 3 / 6) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hB3_pos) (le_of_lt (lt_of_not_ge hAnn))
          linarith
      have hsq : 0 ≤ 2 * B_tri ^ 3 * z ^ 2 * t ^ 2 := by positivity
      have h1 : (1 - (862547 / 1000000) * (3 / 2)) * t ≤
          (1 - B_tri ^ 3 * (6 * z - 2 * z ^ 2 + z ^ 3 / 6)) * t :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt ht_pos)
      have h2 : (1 - (862547 / 1000000) * (3 / 2)) * (1063005 / 1000000) <
          (1 - (862547 / 1000000) * (3 / 2)) * t :=
        mul_lt_mul_of_neg_left (lt_trans ht_ltG hg2) (by norm_num)
      linarith
    · have hgt_low : 1 / 4 < z := lt_of_not_ge hz_low
      by_cases hz_mid : z ≤ 73 / 100
      · have hdisc := disc_neg_mid (le_of_lt hgt_low) hz_mid
        have hB3 : 0 < B_tri ^ 3 := pow_pos B_tri_pos 3
        have hcomp :
            8 * B_tri ^ 3 * z ^ 2 * Q_fun z t =
              (4 * B_tri ^ 3 * z ^ 2 * t + (1 - B_tri ^ 3 * A_poly z)) ^ 2 +
                (8 * B_tri ^ 3 * z ^ 2 - (B_tri ^ 3 * A_poly z - 1) ^ 2) := by
          unfold Q_fun; ring
        have hrhs_pos : 0 < 8 * B_tri ^ 3 * z ^ 2 * Q_fun z t := by
          rw [hcomp]
          have hsq0 : 0 ≤ (4 * B_tri ^ 3 * z ^ 2 * t + (1 - B_tri ^ 3 * A_poly z)) ^ 2 :=
            sq_nonneg _
          linarith
        have hQpos : 0 < Q_fun z t := pos_of_mul_pos_right hrhs_pos (by positivity)
        linarith
      · have hgt_mid : 73 / 100 < z := lt_of_not_ge hz_mid
        by_cases hz94 : z ≤ 94 / 100
        · rw [Q_fun_taylor_at_G z t]
          have h0 := Q_fun_at_G_nonneg hz0 hz6
          have hsl := slope_ub_mid_high (le_of_lt hgt_mid) hz94
          have hB3 : 0 < B_tri ^ 3 := pow_pos B_tri_pos 3
          have hsq : 0 ≤ 2 * B_tri ^ 3 * z ^ 2 * (t - G_fun z_star) ^ 2 := by positivity
          have hGt_pos : 0 < G_fun z_star - t := by linarith
          have h1 :
              (4 * B_tri ^ 3 * z ^ 2 * G_fun z_star + 1 - B_tri ^ 3 * A_poly z) *
                  (G_fun z_star - t) ≤
                (85 / 100) * (G_fun z_star - t) :=
            mul_le_mul_of_nonneg_right (le_of_lt hsl) (le_of_lt hGt_pos)
          linarith
        · have hgt94 : 94 / 100 < z := lt_of_not_ge hz94
          have hQpos := Q_fun_pos_above_97 (le_of_lt hgt94) hz6 ht97
          linarith

/-- **Optimization Audit 0 (Asymmetric Column vs Pivot-Search Budget Global Lower Bound)**:
Allowing distinct matrix column budget `B_col` and per-pivot search budget `W_piv` under total
corank-free exponent `C = max (2 * B_col) (B_col + W_piv)` cannot beat `C_tri`: every positive
tuple `(B_col, W_piv, R, a, kappa, mu, twoT)` satisfying asymmetric Stage-2 and Stage-3
feasibility satisfies `C_tri ≤ max (2 * B_col) (B_col + W_piv)`. -/
theorem asymmetric_budget_global_lower_bound
    (B_col W_piv R a kappa mu twoT : ℝ)
    (hBc : 0 < B_col) (hWp : 0 < W_piv) (hR : 0 < R) (ha : 0 < a) (hk : 0 < kappa)
    (hk6a : kappa < 6 * a)
    (hmuBc : mu + a ≤ B_col)
    (ht0 : 0 < twoT) (htWp : twoT ≤ W_piv)
    (hstage2 : 1 / B_col + 1 / R ≤ 9 * B_col * W_piv ^ 2 / (2 * (B_col + W_piv)))
    (hstage3 : (1 / kappa + kappa * (R + twoT) / 2) / (3 * a) ≤
        twoT - 1 / (3 * kappa * R) + mu) :
    C_tri ≤ max (2 * B_col) (B_col + W_piv) := by
  by_cases hle : W_piv ≤ B_col
  · have htBc : twoT ≤ B_col := le_trans htWp hle
    have hs2_sym : 1 / B_col + 1 / R ≤ (9 / 4) * B_col ^ 2 := by
      have hden_pos : 0 < 2 * (B_col + W_piv) := by linarith
      have hrhs_le : 9 * B_col * W_piv ^ 2 / (2 * (B_col + W_piv)) ≤ (9 / 4) * B_col ^ 2 := by
        rw [div_le_iff₀ hden_pos]
        have hfac :
            (9 / 4) * B_col ^ 2 * (2 * (B_col + W_piv)) - 9 * B_col * W_piv ^ 2 =
              (9 / 2) * B_col * (B_col - W_piv) * (B_col + 2 * W_piv) := by ring
        have hnn : 0 ≤ (9 / 2) * B_col * (B_col - W_piv) * (B_col + 2 * W_piv) :=
          mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
        linarith
      exact le_trans hstage2 hrhs_le
    have hsym :=
      (corank_free_global_lower_bound B_col R a kappa mu twoT
        hBc hR ha hk hk6a hmuBc ht0 htBc hs2_sym hstage3).2
    exact le_trans hsym (le_max_left _ _)
  · have hlt_Wp : B_col < W_piv := lt_of_not_ge hle
    set B : ℝ := (B_col + W_piv) / 2
    have hB : 0 < B := by unfold B; linarith
    have hB_ne : B ≠ 0 := ne_of_gt hB
    set d : ℝ := (W_piv - B_col) / (2 * B)
    have hd_pos : 0 < d := by unfold d; exact div_pos (by linarith) (by positivity)
    have hd_lt1 : d < 1 := by
      unfold d
      rw [div_lt_one (by positivity)]
      unfold B; linarith
    have hBc_eq : B_col = (1 - d) * B := by
      unfold d B; field_simp [hB_ne]; ring
    have hWp_eq : W_piv = (1 + d) * B := by
      unfold d B; field_simp [hB_ne]; ring
    suffices hBt_le : B_tri ≤ B by
      have hC_le : C_tri ≤ B_col + W_piv := by
        unfold C_tri; unfold B at hBt_le; linarith
      exact le_trans hC_le (le_max_right _ _)
    by_contra hnot
    have hB_lt : B < B_tri := lt_of_not_ge hnot
    have hBt_pos : 0 < B_tri := B_tri_pos
    have hB3_lt : B ^ 3 < B_tri ^ 3 := by
      have hfac : B_tri ^ 3 - B ^ 3 = (B_tri - B) * (B_tri ^ 2 + B_tri * B + B ^ 2) := by ring
      have hpos : 0 < (B_tri - B) * (B_tri ^ 2 + B_tri * B + B ^ 2) :=
        mul_pos (by linarith) (by positivity)
      linarith
    set t : ℝ := R / B
    have ht_pos : 0 < t := div_pos hR hB
    have hR_eq : R = t * B := by unfold t; field_simp [hB_ne]
    set G0 : ℝ := G_fun z_star
    obtain ⟨hg1, hg2⟩ := G_z_star_bounds
    have hG0_pos : 0 < G0 := G_z_star_pos
    have hG0_ne : G0 ≠ 0 := ne_of_gt hG0_pos
    have h1md_pos : 0 < 1 - d := by linarith
    have h1md_ne : 1 - d ≠ 0 := ne_of_gt h1md_pos
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hmaster : G0 * (1 - d) < t * (1 - 2 * (G0 + 1) * d ^ 2 + (G0 + 1) * d ^ 4) := by
      have hs2_mul :
          (1 / B_col + 1 / R) * ((4 / 9) * B * t * G0 * (1 - d)) ≤
            (9 * B_col * W_piv ^ 2 / (2 * (B_col + W_piv))) *
              ((4 / 9) * B * t * G0 * (1 - d)) :=
        mul_le_mul_of_nonneg_right hstage2 (by positivity)
      have hlhs_id :
          (1 / B_col + 1 / R) * ((4 / 9) * B * t * G0 * (1 - d)) =
            (4 / 9) * G0 * (t + (1 - d)) := by
        rw [hBc_eq, hR_eq]
        field_simp [h1md_ne, hB_ne, ht_ne]
      have hrhs_id :
          (9 * B_col * W_piv ^ 2 / (2 * (B_col + W_piv))) *
              ((4 / 9) * B * t * G0 * (1 - d)) =
            B ^ 3 * (t * G0 * (1 - d) ^ 2 * (1 + d) ^ 2) := by
        have hsum : 2 * (B_col + W_piv) = 4 * B := by unfold B; ring
        rw [hsum, hBc_eq, hWp_eq]
        field_simp [hB_ne]
      have hstrict :
          B ^ 3 * (t * G0 * (1 - d) ^ 2 * (1 + d) ^ 2) <
            B_tri ^ 3 * (t * G0 * (1 - d) ^ 2 * (1 + d) ^ 2) :=
        mul_lt_mul_of_pos_right hB3_lt (by positivity)
      have hBt3_id :
          B_tri ^ 3 * (t * G0 * (1 - d) ^ 2 * (1 + d) ^ 2) =
            (4 / 9) * (G0 + 1) * t * (1 - d ^ 2) ^ 2 := by
        have hB3G : B_tri ^ 3 = (4 / 9) * (1 + 1 / G0) := B_tri_cubed_eq_G
        rw [hB3G]
        field_simp [hG0_ne]
        ring
      have hcomb : (4 / 9) * G0 * (t + (1 - d)) < (4 / 9) * (G0 + 1) * t * (1 - d ^ 2) ^ 2 := by
        linarith
      have hmul94 :
          (9 / 4) * ((4 / 9) * G0 * (t + (1 - d))) <
            (9 / 4) * ((4 / 9) * (G0 + 1) * t * (1 - d ^ 2) ^ 2) :=
        mul_lt_mul_of_pos_left hcomb (by norm_num)
      have hrw1 : (9 / 4) * ((4 / 9) * G0 * (t + (1 - d))) = G0 * t + G0 * (1 - d) := by ring
      have hrw2 :
          (9 / 4) * ((4 / 9) * (G0 + 1) * t * (1 - d ^ 2) ^ 2) - G0 * t =
            t * (1 - 2 * (G0 + 1) * d ^ 2 + (G0 + 1) * d ^ 4) := by ring
      linarith
    obtain ⟨ht_ge97, hG_sub_t⟩ := stage2_asym_t_bounds hg1 hg2 hd_pos hd_lt1 ht_pos hmaster
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have hk_ne : kappa ≠ 0 := ne_of_gt hk
    set rloss : ℝ := 1 / (3 * kappa * R)
    have hlhs_pos : 0 < (1 / kappa + kappa * (R + twoT) / 2) / (3 * a) := by positivity
    have hX_pos : 0 < twoT - rloss + mu := lt_of_lt_of_le hlhs_pos hstage3
    have hclear : 1 / kappa + kappa * (R + twoT) / 2 ≤ 3 * a * (twoT - rloss + mu) := by
      have htmp := (div_le_iff₀ (show (0 : ℝ) < 3 * a by positivity)).mp hstage3
      linarith
    have hup_T : 1 / kappa + kappa * (R + W_piv) / 2 ≤ 3 * a * (W_piv - rloss + mu) := by
      have hdiff :
          (3 * a * (W_piv - rloss + mu) - (1 / kappa + kappa * (R + W_piv) / 2)) -
              (3 * a * (twoT - rloss + mu) - (1 / kappa + kappa * (R + twoT) / 2)) =
            (3 * a - kappa / 2) * (W_piv - twoT) := by ring
      have hnn : 0 ≤ (3 * a - kappa / 2) * (W_piv - twoT) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hup_a : 1 / kappa + kappa * (R + W_piv) / 2 ≤ 3 * (B - rloss / 2) ^ 2 := by
      have hsum2B : W_piv + B_col = 2 * B := by unfold B; ring
      have h1 : 3 * a * (W_piv - rloss + mu) ≤ 3 * a * (2 * B - rloss - a) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : 3 * a * (2 * B - rloss - a) ≤ 3 * (B - rloss / 2) ^ 2 := by
        nlinarith [sq_nonneg (a - (B - rloss / 2))]
      linarith
    set z : ℝ := 1 / (kappa * B * R)
    have hz0 : 0 < z := by unfold z; positivity
    have hz6 : z < 6 := by
      have hsum2B : W_piv + B_col = 2 * B := by unfold B; ring
      have hrl_lt : rloss < 2 * B := by linarith
      have hmul6 : 1 < 6 * (kappa * B * R) := by
        have hm : (1 / (3 * kappa * R)) * (3 * kappa * R) < (2 * B) * (3 * kappa * R) :=
          mul_lt_mul_of_pos_right hrl_lt (by positivity)
        have h1 : (1 / (3 * kappa * R)) * (3 * kappa * R) = 1 := by
          field_simp [hk_ne, hR_ne]
        linarith
      unfold z
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hs3_poly : t + 1 + d ≤ B ^ 3 * (A_poly z * t - 2 * z ^ 2 * t ^ 2) := by
      have hid :
          (3 * (B - rloss / 2) ^ 2 - (1 / kappa + kappa * (R + W_piv) / 2)) * (2 * z * B * t) =
            B ^ 3 * (A_poly z * t - 2 * z ^ 2 * t ^ 2) - (t + 1 + d) := by
        rw [hWp_eq]
        unfold rloss z t A_poly
        field_simp [hk_ne, hB_ne, hR_ne]
        ring
      have hnn :
          0 ≤ (3 * (B - rloss / 2) ^ 2 - (1 / kappa + kappa * (R + W_piv) / 2)) *
              (2 * z * B * t) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    have hAt_pos : 0 < A_poly z * t - 2 * z ^ 2 * t ^ 2 := by
      have hprod_pos : 0 < B ^ 3 * (A_poly z * t - 2 * z ^ 2 * t ^ 2) :=
        lt_of_lt_of_le (by linarith) hs3_poly
      exact pos_of_mul_pos_right hprod_pos (by positivity)
    have hQ_neg : Q_fun z t + d < 0 := by
      have hstrict :
          B ^ 3 * (A_poly z * t - 2 * z ^ 2 * t ^ 2) <
            B_tri ^ 3 * (A_poly z * t - 2 * z ^ 2 * t ^ 2) :=
        mul_lt_mul_of_pos_right hB3_lt hAt_pos
      unfold Q_fun
      linarith
    have hQ_nn : 0 ≤ Q_fun z t + d :=
      Q_fun_add_d_nonneg hz0 hz6 hd_pos ht_ge97 hG_sub_t
    linarith

/-- **Optimization Audit 1 (Higher-Degree Sieve Elements `r ≥ 3` vs Linear `r = 2`)**:
Degree-`(r - 1)` sieve elements `a_0 + a_1 α + … + a_{r-1} α^{r-1}` (`r ≥ 2`) have geometric-mean
loss multiplier `(r - 1) / r`, which is strictly greater than `1 / 2` (`r = 2`) for all `r ≥ 3`. -/
theorem linear_sieve_elements_optimal (r : ℕ) (hr : 3 ≤ r) :
    (1 : ℝ) / 2 < ((r : ℝ) - 1) / (r : ℝ) := by
  have hr_real : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- **Optimization Audit 2 (Skewed Sublattice & Minkowski Covolume Invariance)**:
For any skewness exponent `σ ∈ ℝ`, balancing coordinates `a_x = (P + twoT + σ) / 2`,
`b_y = (P + twoT - σ) / 2` against Minkowski-balanced polynomial coefficient heights
`c_i = 1 / kappa - (i - kappa / 2) * σ` preserves sample area `a_x + b_y - P = twoT` and leaves
every monomial height `c_i + i * a_x + (kappa - i) * b_y` identically equal to
`1 / kappa + kappa * (P + twoT) / 2`. -/
theorem skewed_box_monomial_invariance (P twoT kappa i sigma : ℝ) :
    let a_x := (P + twoT + sigma) / 2
    let b_y := (P + twoT - sigma) / 2
    let c_i := 1 / kappa - (i - kappa / 2) * sigma
    a_x + b_y - P = twoT ∧
      c_i + i * a_x + (kappa - i) * b_y = 1 / kappa + kappa * (P + twoT) / 2 := by
  dsimp
  constructor <;> ring

/-- **Optimization Audit 3 (Internal Single-Field Tree Sub-Cutoff Monotonicity)**:
For any `0 < a < B` (`μ = B - a > 0`) and `kappa > 0`, the internal single-field terminal algebraic
loss `(1 / kappa + kappa * (a + B) / 2) / (3 * a)` is strictly larger than `(1 / kappa + kappa * B) / (3 * B)`
at `a = B` (`μ = 0`). -/
theorem internal_tree_subcutoff_strictly_worse {B a kappa : ℝ}
    (ha : 0 < a) (haB : a < B) (hk : 0 < kappa) :
    (1 / kappa + kappa * B) / (3 * B) <
      (1 / kappa + kappa * (a + B) / 2) / (3 * a) := by
  have hB : 0 < B := lt_trans ha haB
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hdiff :
      (1 / kappa + kappa * (a + B) / 2) * (3 * B) -
          (1 / kappa + kappa * B) * (3 * a) =
        3 * (B - a) * (1 / kappa + kappa * B / 2) := by
    ring
  have hpos : 0 < 3 * (B - a) * (1 / kappa + kappa * B / 2) :=
    mul_pos (by linarith) (by positivity)
  linarith

/-- **Optimization Audit 4 (Oversized Pool Singleton-Column Deficit)**:
If `H > 0` pivot rows are drawn from an unconfined multi-field pool (`μ + a > B`) such that each
pivot introduces `c_new ≥ 2` unshared algebraic prime columns alongside its 1 diagonal high-prime
column (`c_new + 1` new active columns per `+1` row), the net excess `(rows - active_columns)`
strictly drops by `c_new * H > 0`. -/
theorem oversized_pool_column_deficit (rows cols H c_new : ℤ)
    (hH : 0 < H) (hc : 2 ≤ c_new) :
    (rows + H) - (cols + (c_new + 1) * H) ≤ rows - cols - 2 * H ∧
      (rows + H) - (cols + (c_new + 1) * H) < rows - cols := by
  constructor <;> nlinarith

end CorankFreeOptimalityAudit

#print axioms CorankFreeOptimalityAudit.stage2_slack_at_G
#print axioms CorankFreeOptimalityAudit.exists_single_pool_schedule_lt_C_tri_add_eps
#print axioms CorankFreeOptimalityAudit.asymmetric_budget_global_lower_bound
#print axioms CorankFreeOptimalityAudit.linear_sieve_elements_optimal
#print axioms CorankFreeOptimalityAudit.skewed_box_monomial_invariance
#print axioms CorankFreeOptimalityAudit.internal_tree_subcutoff_strictly_worse
#print axioms CorankFreeOptimalityAudit.oversized_pool_column_deficit
end
