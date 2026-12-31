module

public import Mathlib
public import CorankFreeConstant
public import TenScreenSchedule

@[expose] public section

/-!
# Stage 1 & Stage 2: Relaxed-Rational Single-Field Special-`q` Descent (`R_0 = 100 → R_aux`)

Formalizes Stage 1 (10-screen private `Pic(ℤ[√(-3N)])` + main-field descent to `R_0 = 100`) and
Stage 2 (single-field auxiliary special-`q` descent on `(L[R_aux], L[100]]` with terminal
algebraic cutoff `L[B]` and relaxed rational cofactor cutoff `L[R_aux]`):

1. **Exact Stage-2 Variational Lower Bound (`relaxed_stage2_lower_bound`)**:
   For any `B > 0`, `R_aux > 0`, and auxiliary degree parameter `0 < delta_u < 6 B`, terminal
   internal contraction (`auxFixedPoint B R_aux delta_u ≤ B`, equivalently
   `auxTerminalLoss B R_aux delta_u ≤ B`) forces
   `1 / B + 1 / R_aux ≤ (9 / 4) * B ^ 2`, achieved tightly at `delta_u = (3 / 2) * B`.
   (Setting `R_aux = B` recovers the single-field `(64/9)^(1/3)` barrier `9 B^3 ≥ 8`.)
2. **Constructive Feasibility at `2 * B_sched = 1.9040 < (64/9)^(1/3)`**:
   At concrete rational parameters `B_sched = 119 / 125 = 0.9520`, `R_aux_sched = 1013 / 1000`,
   `delta_u_sched = 711 / 500 = 1.422`, and `R_0_sched = 100`:
   * Stage-1 private 10-screen + main descent has positive contraction margins and total rate
     `< 1897 / 1000 < 2 * B_sched = 1904 / 1000 < (64/9)^(1/3)`,
   * Stage-2 auxiliary descent has strictly positive terminal slack `> 3 / 10000`, source jump
     `T_1(100) < 55 < 100`, and internal excess contraction slope `< 2 / 5` per tree level.
-/

noncomputable section
namespace RelaxedAuxiliaryTree

open Coppersmith CorankFree TenScreenSchedule

/-- Terminal internal special-`q` box smoothness loss at algebraic cutoff `B` and relaxed
rational cofactor cutoff `R_aux`. -/
def auxTerminalLoss (B R_aux delta_u : ℝ) : ℝ :=
  1 / (3 * delta_u * R_aux) + (1 / delta_u + delta_u * B) / (3 * B)

/-- Internal fixed-point norm exponent `T_*` of the relaxed-rational auxiliary recursion
`T_{r+1} = (s_R + 1/(3 delta_u B) + (delta_u / 6)(1 + T_r / B))`?
More precisely, in Brown Appendix A.2 (`u = T / (3 B)`, `D_0 = 3 (B - s_R)`):
`T_{r+1} = (1 / delta_u + (delta_u / 2)(B + T_r)) / (3 (B - s_R))`, equivalently
`T_* = (s_R + 1 / (3 delta_u B) + delta_u / 6) / (1 - delta_u / (6 B))`?
Let us check the exact fixed point of `3 (B - s_R) T = 1 / delta_u + (delta_u / 2)(B + T)`:
`(3 (B - s_R) - delta_u / 2) T = 1 / delta_u + delta_u * B / 2`, so `T ≤ B` iff
`1 / delta_u + delta_u * B ≤ 3 (B - s_R) * B`, i.e., `auxTerminalLoss B R_aux delta_u ≤ B`! -/
def auxDenom (B R_aux delta_u : ℝ) : ℝ :=
  3 * (B - 1 / (3 * delta_u * R_aux))

def auxNextLevel (B R_aux delta_u T : ℝ) : ℝ :=
  (1 / delta_u + delta_u * (B + T) / 2) / auxDenom B R_aux delta_u

def auxSourceJump (B R_aux delta_u R0 : ℝ) : ℝ :=
  (1 / delta_u + delta_u * (R0 + B) / 2) / auxDenom B R_aux delta_u

def auxFixedPoint (B R_aux delta_u : ℝ) : ℝ :=
  (1 / delta_u + delta_u * B / 2) / (auxDenom B R_aux delta_u - delta_u / 2)

/-- Equivalence between internal fixed-point feasibility `auxFixedPoint ≤ B` and terminal box
feasibility `auxTerminalLoss ≤ B`. -/
theorem auxFixedPoint_le_B_iff {B R_aux delta_u : ℝ}
    (hB : 0 < B) (hR : 0 < R_aux) (hd : 0 < delta_u)
    (hden : delta_u / 2 < auxDenom B R_aux delta_u) :
    auxFixedPoint B R_aux delta_u ≤ B ↔ auxTerminalLoss B R_aux delta_u ≤ B := by
  unfold auxFixedPoint auxDenom auxTerminalLoss
  have hsub_pos : 0 < 3 * (B - 1 / (3 * delta_u * R_aux)) - delta_u / 2 := by
    unfold auxDenom at hden; linarith
  rw [div_le_iff₀ hsub_pos]
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hR_ne : R_aux ≠ 0 := ne_of_gt hR
  have hd_ne : delta_u ≠ 0 := ne_of_gt hd
  constructor <;> intro h
  · rw [show 1 / (3 * delta_u * R_aux) + (1 / delta_u + delta_u * B) / (3 * B) =
        (B + R_aux + delta_u ^ 2 * B * R_aux) / (3 * delta_u * B * R_aux) by
      field_simp [hB_ne, hR_ne, hd_ne]; ring]
    rw [div_le_iff₀ (by positivity)]
    have hclear : (1 / delta_u + delta_u * B / 2) * (3 * delta_u * R_aux) ≤
        B * (3 * (B - 1 / (3 * delta_u * R_aux)) - delta_u / 2) * (3 * delta_u * R_aux) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    have hlhs : (1 / delta_u + delta_u * B / 2) * (3 * delta_u * R_aux) =
        3 * R_aux + (3 / 2) * delta_u ^ 2 * B * R_aux := by
      field_simp [hd_ne]
    have hrhs :
        B * (3 * (B - 1 / (3 * delta_u * R_aux)) - delta_u / 2) * (3 * delta_u * R_aux) =
          9 * delta_u * B ^ 2 * R_aux - 3 * B - (3 / 2) * delta_u ^ 2 * B * R_aux := by
      field_simp [hd_ne, hR_ne]; ring
    linarith
  · have hmul :
        (1 / (3 * delta_u * R_aux) + (1 / delta_u + delta_u * B) / (3 * B)) * (3 * B) ≤
          B * (3 * B) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    have hrew :
        (1 / (3 * delta_u * R_aux) + (1 / delta_u + delta_u * B) / (3 * B)) * (3 * B) =
          B / (delta_u * R_aux) + 1 / delta_u + delta_u * B := by
      field_simp [hB_ne, hR_ne, hd_ne]; ring
    have hrew2 :
        B * (3 * (B - 1 / (3 * delta_u * R_aux)) - delta_u / 2) =
          3 * B ^ 2 - B / (delta_u * R_aux) - delta_u * B / 2 := by
      field_simp [hd_ne, hR_ne]
    linarith

/-- Exact Stage-2 variational lower bound: any feasible relaxed-rational single-field special-`q`
descent with terminal algebraic cutoff `B` and rational cutoff `R_aux` satisfies
`1 / B + 1 / R_aux ≤ (9 / 4) * B ^ 2`. -/
theorem relaxed_stage2_lower_bound {B R_aux delta_u : ℝ}
    (hB : 0 < B) (hR : 0 < R_aux) (hd : 0 < delta_u)
    (hfeas : auxTerminalLoss B R_aux delta_u ≤ B) :
    1 / B + 1 / R_aux ≤ (9 / 4) * B ^ 2 := by
  unfold auxTerminalLoss at hfeas
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hR_ne : R_aux ≠ 0 := ne_of_gt hR
  have hd_ne : delta_u ≠ 0 := ne_of_gt hd
  have hmul :
      (1 / (3 * delta_u * R_aux) + (1 / delta_u + delta_u * B) / (3 * B)) *
        (3 * delta_u * B * R_aux) ≤ B * (3 * delta_u * B * R_aux) :=
    mul_le_mul_of_nonneg_right hfeas (by positivity)
  have hlhs :
      (1 / (3 * delta_u * R_aux) + (1 / delta_u + delta_u * B) / (3 * B)) *
        (3 * delta_u * B * R_aux) =
        B + R_aux + delta_u ^ 2 * B * R_aux := by
    field_simp [hB_ne, hR_ne, hd_ne]; ring
  rw [hlhs] at hmul
  have hsq :
      9 * (B + R_aux) + B * R_aux * (3 * delta_u - (9 / 2) * B) ^ 2 =
        9 * (B + R_aux + delta_u ^ 2 * B * R_aux - 3 * delta_u * B ^ 2 * R_aux) +
          (81 / 4) * B ^ 3 * R_aux := by
    ring
  have hnonneg : 0 ≤ B * R_aux * (3 * delta_u - (9 / 2) * B) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have h9 : 9 * (B + R_aux) ≤ (81 / 4) * B ^ 3 * R_aux := by
    linarith
  have hrw : 1 / B + 1 / R_aux = (B + R_aux) / (B * R_aux) := by
    field_simp [hB_ne, hR_ne]; ring
  rw [hrw, div_le_iff₀ (by positivity)]
  linarith

/-- Tightness of `relaxed_stage2_lower_bound` at optimal degree parameter `delta_u = (3/2) * B`. -/
theorem relaxed_stage2_optimal_delta {B R_aux : ℝ}
    (hB : 0 < B) (hR : 0 < R_aux)
    (hbound : 1 / B + 1 / R_aux ≤ (9 / 4) * B ^ 2) :
    auxTerminalLoss B R_aux ((3 / 2) * B) ≤ B := by
  unfold auxTerminalLoss
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hR_ne : R_aux ≠ 0 := ne_of_gt hR
  have hmul : (1 / B + 1 / R_aux) * (B * R_aux) ≤ ((9 / 4) * B ^ 2) * (B * R_aux) :=
    mul_le_mul_of_nonneg_right hbound (by positivity)
  have hl : (1 / B + 1 / R_aux) * (B * R_aux) = R_aux + B := by
    field_simp [hB_ne, hR_ne]
  rw [hl] at hmul
  have hgoal :
      1 / (3 * ((3 / 2) * B) * R_aux) + (1 / ((3 / 2) * B) + (3 / 2) * B * B) / (3 * B) =
        (2 * (R_aux + B)) / (9 * B ^ 2 * R_aux) + B / 2 := by
    field_simp [hB_ne, hR_ne]; ring
  rw [hgoal]
  have hdiv : (2 * (R_aux + B)) / (9 * B ^ 2 * R_aux) ≤ B / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-! ## Concrete Rational Schedule Parameters at `2 * B_sched = 1.9040 < (64/9)^(1/3)` -/

def B_sched : ℝ := 119 / 125
def R_aux_sched : ℝ := 1013 / 1000
def delta_u_sched : ℝ := 711 / 500
def R_0_sched : ℝ := 100

theorem two_B_sched_bounds :
    C_tri < 2 * B_sched ∧ 2 * B_sched < ((64 : ℝ) / 9) ^ ((1 : ℝ) / 3) := by
  unfold B_sched
  constructor
  · linarith [C_tri_bounds.2]
  · linarith [gnfs_const_bounds.1]

/-- Stage-1 10-screen private + main-descent schedule at terminal cutoff `B_sched = 0.9520` has
strictly larger contraction margins than `A_10 = 0.950941` and total exponent `< 1.897 < 1.9040`. -/
theorem stage1_feasible_at_B_sched (j : ℕ) (hj1 : 1 ≤ j) (hj10 : j ≤ 10) :
    0 < (theta_lo_10 - w_box) * B_sched / delta_10 - eta0_10 ∧
      0 < w_box * (1 - 1 / theta_lo_10) * B_sched / delta_10 - eta0_10 / theta_lo_10 ∧
      B_sched + max (max hi_alg_10 hi_raw_10) (max lo_max_10 (screen10_window j)) <
        1897 / 1000 ∧
      (1897 : ℝ) / 1000 < 2 * B_sched := by
  have hmax : max (max hi_alg_10 hi_raw_10) (max lo_max_10 (screen10_window j)) < 945 / 1000 := by
    simp only [max_lt_iff]
    exact ⟨⟨hi_alg_10_lt, hi_raw_10_lt⟩, ⟨lo_max_10_lt, screen10_all_windows_lt j hj1 hj10⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold eta0_10 kappa_10 theta_lo_10 w_box alpha_box v_box B_sched delta_10 x_10
    norm_num
  · unfold eta0_10 kappa_10 theta_lo_10 w_box alpha_box v_box B_sched delta_10 x_10
    norm_num
  · unfold B_sched
    linarith
  · unfold B_sched
    norm_num

/-- Stage-2 relaxed-rational single-field auxiliary descent verification at `2 * B_sched = 1.9040`,
`R_aux_sched = 1.013`, `delta_u_sched = 1.422`, `R_0_sched = 100`. -/
theorem stage2_feasible_at_B_sched :
    auxTerminalLoss B_sched R_aux_sched delta_u_sched < B_sched - 3 / 10000 ∧
      auxFixedPoint B_sched R_aux_sched delta_u_sched < B_sched - 5 / 10000 ∧
      auxSourceJump B_sched R_aux_sched delta_u_sched R_0_sched < 55 ∧
      (delta_u_sched / 2) / auxDenom B_sched R_aux_sched delta_u_sched < 2 / 5 := by
  unfold auxTerminalLoss auxFixedPoint auxSourceJump auxDenom
    B_sched R_aux_sched delta_u_sched R_0_sched
  norm_num

/-- Geometric contraction of internal excess norms `T - T_*` at rate `< 2 / 5` per auxiliary
descent level from any initial `T ≤ 55`. -/
theorem stage2_contraction_step (T : ℝ) :
    auxNextLevel B_sched R_aux_sched delta_u_sched T -
        auxFixedPoint B_sched R_aux_sched delta_u_sched =
      ((delta_u_sched / 2) / auxDenom B_sched R_aux_sched delta_u_sched) *
        (T - auxFixedPoint B_sched R_aux_sched delta_u_sched) := by
  unfold auxNextLevel auxFixedPoint auxDenom B_sched R_aux_sched delta_u_sched
  norm_num
  ring

end RelaxedAuxiliaryTree

#print axioms RelaxedAuxiliaryTree.auxFixedPoint_le_B_iff
#print axioms RelaxedAuxiliaryTree.relaxed_stage2_lower_bound
#print axioms RelaxedAuxiliaryTree.relaxed_stage2_optimal_delta
#print axioms RelaxedAuxiliaryTree.two_B_sched_bounds
#print axioms RelaxedAuxiliaryTree.stage1_feasible_at_B_sched
#print axioms RelaxedAuxiliaryTree.stage2_feasible_at_B_sched
#print axioms RelaxedAuxiliaryTree.stage2_contraction_step
end
