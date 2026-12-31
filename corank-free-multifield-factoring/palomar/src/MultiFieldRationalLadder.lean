module

public import Mathlib
public import CorankFreeConstant
public import RelaxedAuxiliaryTree

@[expose] public section

/-!
# Stage 3: Shared-Root Multi-Field Rational Contraction Ladder & Sharp `C_tri` Optimality

Formalizes both halves of the corank-free multi-field rational contraction theorem:

1. **Part A — Matching Sharp Global Lower Bound (`corank_free_global_lower_bound`)**:
   For **any** acyclic two-stage corank-free parameter tuple `(B, R, a, kappa, mu, twoT)`
   combining:
   * Stage-2 relaxed-rational single-field special-`q` feasibility
     `1 / B + 1 / R ≤ (9 / 4) * B ^ 2`, and
   * Stage-3 top-of-ladder multi-field shared-root rational contraction feasibility at `P = R`
     (`0 < a`, `0 < kappa < 6 * a`, `mu + a ≤ B`, `0 < twoT ≤ B`, and
     `(1 / kappa + kappa * (R + twoT) / 2) / (3 * a) ≤ twoT - 1 / (3 * kappa * R) + mu`),
   we prove **`B_tri ≤ B` and `C_tri ≤ 2 * B`**!
   This lower bound holds even without imposing the multi-field survivor-work cap
   `twoT - 1 / (3 * kappa * R) + mu ≤ B`: the strip sample budget `twoT ≤ B` and terminal column
   budget `mu + a ≤ B` alone force `2 * B ≥ C_tri ≈ 1.9038125862`.

2. **Part B — Explicit Verified 25-Step Rational Contraction Ladder at `2 * B_sched = 1.9040`**:
   Certifies an explicit 25-step rational sequence `B_sched = P_0 < P_1 < … < P_25 = R_aux_sched`
   (`119 / 125 = 0.9520 → 1013 / 1000 = 1.013`) where every level `j ∈ {1, …, 25}` satisfies:
   * terminal column budget `a_j + mu_j = B_sched`,
   * multi-field algebraic work cap `(B_sched - r_loss_j) + mu_j ≤ B_sched`, and
   * strict smoothness-hit slack `≥ 2 / 100000 > 0`,
   completing the constructive `2 * B_sched = 1.9040 < (64/9)^(1/3)` schedule verification.
-/

noncomputable section
namespace MultiFieldRationalLadder

open Coppersmith CorankFree RelaxedAuxiliaryTree

/-! ## Part A: Matching Sharp Global Variational Lower Bound `2 * B ≥ C_tri` -/

def A_poly (z : ℝ) : ℝ := 6 * z - 2 * z ^ 2 + z ^ 3 / 6

def Q_fun (z t : ℝ) : ℝ :=
  2 * B_tri ^ 3 * z ^ 2 * t ^ 2 + (1 - B_tri ^ 3 * A_poly z) * t + 1

lemma Q_fun_taylor_at_G (z t : ℝ) :
    Q_fun z t =
      Q_fun z (G_fun z_star) +
        (4 * B_tri ^ 3 * z ^ 2 * G_fun z_star + 1 - B_tri ^ 3 * A_poly z) *
          (t - G_fun z_star) +
        2 * B_tri ^ 3 * z ^ 2 * (t - G_fun z_star) ^ 2 := by
  unfold Q_fun
  ring

lemma Q_fun_at_G_eq (z : ℝ) (hz : z ≠ 0) :
    Q_fun z (G_fun z_star) =
      (G_fun z_star + 1) * ((8 / 9) * z ^ 2 * (G_fun z_star - G_fun z)) := by
  have hB3 := B_tri_cubed_eq_G
  have hG : G_fun z_star ≠ 0 := ne_of_gt G_z_star_pos
  unfold Q_fun A_poly
  rw [hB3]
  generalize G_fun z_star = G0 at hG ⊢
  unfold G_fun
  field_simp [hz, hG]
  ring

lemma Q_fun_at_G_nonneg {z : ℝ} (hz0 : 0 < z) (hz6 : z < 6) :
    0 ≤ Q_fun z (G_fun z_star) := by
  rw [Q_fun_at_G_eq z (ne_of_gt hz0)]
  have h1 : 0 < G_fun z_star + 1 := by linarith [G_z_star_pos]
  have h2 : 0 ≤ G_fun z_star - G_fun z :=
    sub_nonneg.mpr (G_z_star_ge_on_zero_six hz0 hz6)
  exact mul_nonneg (le_of_lt h1) (mul_nonneg (by positivity) h2)

lemma dQ_pos_low {z : ℝ} (hz0 : 0 < z) (hz_hi : z ≤ 1 / 4) :
    0 < 4 * B_tri ^ 3 * z ^ 2 * G_fun z_star + 1 - B_tri ^ 3 * A_poly z := by
  unfold A_poly
  obtain ⟨hb1, hb2⟩ := B_tri_cubed_bounds
  obtain ⟨hg1, _⟩ := G_z_star_bounds
  have hz3 : z ^ 3 ≤ (1 / 4) * z ^ 2 := by nlinarith
  have hA_ub : 6 * z - 2 * z ^ 2 + z ^ 3 / 6 ≤ 6 * z - (47 / 24) * z ^ 2 := by linarith
  have hB3_pos : 0 < B_tri ^ 3 := by linarith
  have hprod1 : B_tri ^ 3 * (6 * z - 2 * z ^ 2 + z ^ 3 / 6) ≤
      B_tri ^ 3 * (6 * z - (47 / 24) * z ^ 2) :=
    mul_le_mul_of_nonneg_left hA_ub (le_of_lt hB3_pos)
  have hquad_nn : 0 ≤ 6 * z - (47 / 24) * z ^ 2 := by nlinarith
  have hprod2 : B_tri ^ 3 * (6 * z - (47 / 24) * z ^ 2) ≤
      (862547 / 1000000) * (6 * z - (47 / 24) * z ^ 2) :=
    mul_le_mul_of_nonneg_right (le_of_lt hb2) hquad_nn
  have hBG : (862546 / 1000000) * (1063004 / 1000000) ≤ B_tri ^ 3 * G_fun z_star := by
    nlinarith
  have hterm1 :
      4 * ((862546 / 1000000) * (1063004 / 1000000)) * z ^ 2 ≤
        4 * B_tri ^ 3 * z ^ 2 * G_fun z_star := by
    have hmul := mul_le_mul_of_nonneg_right hBG (sq_nonneg z)
    linarith [show 4 * B_tri ^ 3 * z ^ 2 * G_fun z_star =
      4 * ((B_tri ^ 3 * G_fun z_star) * z ^ 2) by ring]
  have hpoly_pos :
      0 < 4 * ((862546 / 1000000) * (1063004 / 1000000)) * z ^ 2 + 1 -
        (862547 / 1000000) * (6 * z - (47 / 24) * z ^ 2) := by
    nlinarith [sq_nonneg (z - 1 / 4)]
  linarith

lemma dQ_pos_high_a {z : ℝ} (hz_lo : 73 / 100 ≤ z) (hz_hi : z ≤ 1) :
    0 < 4 * B_tri ^ 3 * z ^ 2 * G_fun z_star + 1 - B_tri ^ 3 * A_poly z := by
  unfold A_poly
  obtain ⟨hb1, hb2⟩ := B_tri_cubed_bounds
  obtain ⟨hg1, _⟩ := G_z_star_bounds
  have hz3 : z ^ 3 ≤ z ^ 2 := by nlinarith
  have hA_ub : 6 * z - 2 * z ^ 2 + z ^ 3 / 6 ≤ 6 * z - (11 / 6) * z ^ 2 := by linarith
  have hB3_pos : 0 < B_tri ^ 3 := by linarith
  have hprod1 : B_tri ^ 3 * (6 * z - 2 * z ^ 2 + z ^ 3 / 6) ≤
      B_tri ^ 3 * (6 * z - (11 / 6) * z ^ 2) :=
    mul_le_mul_of_nonneg_left hA_ub (le_of_lt hB3_pos)
  have hquad_nn : 0 ≤ 6 * z - (11 / 6) * z ^ 2 := by nlinarith
  have hprod2 : B_tri ^ 3 * (6 * z - (11 / 6) * z ^ 2) ≤
      (862547 / 1000000) * (6 * z - (11 / 6) * z ^ 2) :=
    mul_le_mul_of_nonneg_right (le_of_lt hb2) hquad_nn
  have hBG : (862546 / 1000000) * (1063004 / 1000000) ≤ B_tri ^ 3 * G_fun z_star := by
    nlinarith
  have hterm1 :
      4 * ((862546 / 1000000) * (1063004 / 1000000)) * z ^ 2 ≤
        4 * B_tri ^ 3 * z ^ 2 * G_fun z_star := by
    have hmul := mul_le_mul_of_nonneg_right hBG (sq_nonneg z)
    linarith [show 4 * B_tri ^ 3 * z ^ 2 * G_fun z_star =
      4 * ((B_tri ^ 3 * G_fun z_star) * z ^ 2) by ring]
  have hpoly_pos :
      0 < 4 * ((862546 / 1000000) * (1063004 / 1000000)) * z ^ 2 + 1 -
        (862547 / 1000000) * (6 * z - (11 / 6) * z ^ 2) := by
    nlinarith [sq_nonneg (z - 73 / 100)]
  linarith

lemma dQ_pos_high_b {z : ℝ} (hz_lo : 1 ≤ z) (hz6 : z < 6) :
    0 < 4 * B_tri ^ 3 * z ^ 2 * G_fun z_star + 1 - B_tri ^ 3 * A_poly z := by
  unfold A_poly
  obtain ⟨hb1, hb2⟩ := B_tri_cubed_bounds
  obtain ⟨hg1, _⟩ := G_z_star_bounds
  have hz3 : z ^ 3 < 6 * z ^ 2 := by
    have hz2 : 0 < z ^ 2 := by positivity
    have h6z : 0 < 6 - z := by linarith
    have hmul : 0 < z ^ 2 * (6 - z) := mul_pos hz2 h6z
    linarith [show z ^ 2 * (6 - z) = 6 * z ^ 2 - z ^ 3 by ring]
  have hA_ub : 6 * z - 2 * z ^ 2 + z ^ 3 / 6 < 6 * z - z ^ 2 := by linarith
  have hB3_pos : 0 < B_tri ^ 3 := by linarith
  have hprod1 : B_tri ^ 3 * (6 * z - 2 * z ^ 2 + z ^ 3 / 6) <
      B_tri ^ 3 * (6 * z - z ^ 2) :=
    mul_lt_mul_of_pos_left hA_ub hB3_pos
  have hquad_nn : 0 ≤ 6 * z - z ^ 2 := by nlinarith
  have hprod2 : B_tri ^ 3 * (6 * z - z ^ 2) ≤
      (862547 / 1000000) * (6 * z - z ^ 2) :=
    mul_le_mul_of_nonneg_right (le_of_lt hb2) hquad_nn
  have hBG : (862546 / 1000000) * (1063004 / 1000000) ≤ B_tri ^ 3 * G_fun z_star := by
    nlinarith
  have hterm1 :
      4 * ((862546 / 1000000) * (1063004 / 1000000)) * z ^ 2 ≤
        4 * B_tri ^ 3 * z ^ 2 * G_fun z_star := by
    have hmul := mul_le_mul_of_nonneg_right hBG (sq_nonneg z)
    linarith [show 4 * B_tri ^ 3 * z ^ 2 * G_fun z_star =
      4 * ((B_tri ^ 3 * G_fun z_star) * z ^ 2) by ring]
  have hpoly_pos :
      0 < 4 * ((862546 / 1000000) * (1063004 / 1000000)) * z ^ 2 + 1 -
        (862547 / 1000000) * (6 * z - z ^ 2) := by
    nlinarith [sq_nonneg (z - 1)]
  linarith

lemma disc_neg_mid {z : ℝ} (hz_lo : 1 / 4 ≤ z) (hz_hi : z ≤ 73 / 100) :
    (B_tri ^ 3 * A_poly z - 1) ^ 2 < 8 * B_tri ^ 3 * z ^ 2 := by
  unfold A_poly
  obtain ⟨hb1, hb2⟩ := B_tri_cubed_bounds
  have hz3_pos : 0 < z ^ 3 := by positivity
  have hz3_ub : z ^ 3 ≤ (73 / 100) * z ^ 2 := by nlinarith
  have hA_ub : 6 * z - 2 * z ^ 2 + z ^ 3 / 6 ≤ 6 * z - (1127 / 600) * z ^ 2 := by linarith
  have hA_lb : 6 * z - 2 * z ^ 2 ≤ 6 * z - 2 * z ^ 2 + z ^ 3 / 6 := by linarith
  have hupper : B_tri ^ 3 * (6 * z - 2 * z ^ 2 + z ^ 3 / 6) - 1 < (2626 / 1000) * z := by
    have h1 : B_tri ^ 3 * (6 * z - 2 * z ^ 2 + z ^ 3 / 6) ≤
        (862547 / 1000000) * (6 * z - (1127 / 600) * z ^ 2) := by
      have hnn : 0 ≤ 6 * z - (1127 / 600) * z ^ 2 := by nlinarith
      have hB_pos : 0 ≤ B_tri ^ 3 := by linarith
      exact le_trans (mul_le_mul_of_nonneg_left hA_ub hB_pos)
        (mul_le_mul_of_nonneg_right (le_of_lt hb2) hnn)
    nlinarith [sq_nonneg (z - 78 / 100)]
  have hlower : 1 - B_tri ^ 3 * (6 * z - 2 * z ^ 2 + z ^ 3 / 6) < (2626 / 1000) * z := by
    have h2 : (862546 / 1000000) * (6 * z - 2 * z ^ 2) ≤
        B_tri ^ 3 * (6 * z - 2 * z ^ 2 + z ^ 3 / 6) := by
      have hnn : 0 ≤ 6 * z - 2 * z ^ 2 := by nlinarith
      have hB_pos : 0 ≤ B_tri ^ 3 := by linarith
      exact le_trans (mul_le_mul_of_nonneg_right (le_of_lt hb1) hnn)
        (mul_le_mul_of_nonneg_left hA_lb hB_pos)
    have hconc : 0 < (862546 / 1000000) * (6 * z - 2 * z ^ 2) + (2626 / 1000) * z - 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hz_lo) (sub_nonneg.mpr hz_hi)]
    linarith
  have hsq1 :
      (B_tri ^ 3 * (6 * z - 2 * z ^ 2 + z ^ 3 / 6) - 1) ^ 2 < ((2626 / 1000) * z) ^ 2 := by
    nlinarith
  have hs_sq : ((2626 / 1000 : ℝ) * z) ^ 2 < 8 * B_tri ^ 3 * z ^ 2 := by
    have hz2 : 0 < z ^ 2 := by positivity
    nlinarith
  exact lt_trans hsq1 hs_sq

lemma Q_fun_nonneg_above_G {z t : ℝ} (hz0 : 0 < z) (hz6 : z < 6)
    (ht : G_fun z_star ≤ t) : 0 ≤ Q_fun z t := by
  by_cases hlow : z ≤ 1 / 4
  · rw [Q_fun_taylor_at_G z t]
    have h0 := Q_fun_at_G_nonneg hz0 hz6
    have hd := dQ_pos_low hz0 hlow
    have hB3 : 0 < B_tri ^ 3 := pow_pos B_tri_pos 3
    have hsq : 0 ≤ 2 * B_tri ^ 3 * z ^ 2 * (t - G_fun z_star) ^ 2 := by positivity
    nlinarith
  · have hgt_low : 1 / 4 < z := lt_of_not_ge hlow
    by_cases hmid : z ≤ 73 / 100
    · have hdisc := disc_neg_mid (le_of_lt hgt_low) hmid
      have hB3 : 0 < B_tri ^ 3 := pow_pos B_tri_pos 3
      have hcomp :
          8 * B_tri ^ 3 * z ^ 2 * Q_fun z t =
            (4 * B_tri ^ 3 * z ^ 2 * t + (1 - B_tri ^ 3 * A_poly z)) ^ 2 +
              (8 * B_tri ^ 3 * z ^ 2 - (B_tri ^ 3 * A_poly z - 1) ^ 2) := by
        unfold Q_fun
        ring
      have hrhs_pos : 0 < 8 * B_tri ^ 3 * z ^ 2 * Q_fun z t := by
        rw [hcomp]
        nlinarith [sq_nonneg (4 * B_tri ^ 3 * z ^ 2 * t + (1 - B_tri ^ 3 * A_poly z))]
      exact le_of_lt (pos_of_mul_pos_right hrhs_pos (by positivity))
    · have hgt_mid : 73 / 100 < z := lt_of_not_ge hmid
      rw [Q_fun_taylor_at_G z t]
      have h0 := Q_fun_at_G_nonneg hz0 hz6
      have hd : 0 < 4 * B_tri ^ 3 * z ^ 2 * G_fun z_star + 1 - B_tri ^ 3 * A_poly z := by
        by_cases hz1 : z ≤ 1
        · exact dQ_pos_high_a (le_of_lt hgt_mid) hz1
        · exact dQ_pos_high_b (le_of_lt (lt_of_not_ge hz1)) hz6
      have hB3 : 0 < B_tri ^ 3 := pow_pos B_tri_pos 3
      have hsq : 0 ≤ 2 * B_tri ^ 3 * z ^ 2 * (t - G_fun z_star) ^ 2 := by positivity
      nlinarith

lemma le_of_cubed_le {u v : ℝ} (hv : 0 ≤ v) (h : u ^ 3 ≤ v ^ 3) : u ≤ v := by
  by_contra huv
  have hlt : v < u := lt_of_not_ge huv
  have hdiff : 0 < u ^ 3 - v ^ 3 := by
    have hfac : u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) := by ring
    rw [hfac]
    have hpos2 : 0 < u ^ 2 + u * v + v ^ 2 := by
      have : 0 < u := lt_of_le_of_lt hv hlt
      positivity
    exact mul_pos (sub_pos.mpr hlt) hpos2
  linarith

/-- **Global Acyclic Corank-Free Variational Lower Bound**:
Any feasible two-stage corank-free schedule combining a single-field special-`q` auxiliary stage
down to `R` (`1 / B + 1 / R ≤ (9 / 4) * B ^ 2`) and a multi-field shared-root rational ladder
at `R` (`0 < a`, `0 < kappa < 6 * a`, `mu + a ≤ B`, `0 < twoT ≤ B`) satisfies `B_tri ≤ B` and
`C_tri ≤ 2 * B` (`2 * B ≥ 1.9038125862…`). -/
theorem corank_free_global_lower_bound
    (B R a kappa mu twoT : ℝ)
    (hB : 0 < B) (hR : 0 < R) (ha : 0 < a) (hk : 0 < kappa)
    (hk6a : kappa < 6 * a)
    (hmuB : mu + a ≤ B)
    (ht0 : 0 < twoT) (htB : twoT ≤ B)
    (hstage2 : 1 / B + 1 / R ≤ (9 / 4) * B ^ 2)
    (hstage3 : (1 / kappa + kappa * (R + twoT) / 2) / (3 * a) ≤
        twoT - 1 / (3 * kappa * R) + mu) :
    B_tri ≤ B ∧ C_tri ≤ 2 * B := by
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hk_ne : kappa ≠ 0 := ne_of_gt hk
  set rloss : ℝ := 1 / (3 * kappa * R)
  have hlhs_pos : 0 < (1 / kappa + kappa * (R + twoT) / 2) / (3 * a) := by positivity
  have hX_pos : 0 < twoT - rloss + mu := lt_of_lt_of_le hlhs_pos hstage3
  have h3a_pos : 0 < 3 * a := by positivity
  have hclear : 1 / kappa + kappa * (R + twoT) / 2 ≤ 3 * a * (twoT - rloss + mu) := by
    have htmp := (div_le_iff₀ h3a_pos).mp hstage3
    linarith
  have hup_T : 1 / kappa + kappa * (R + B) / 2 ≤ 3 * a * (B - rloss + mu) := by
    have hdiff :
        (3 * a * (B - rloss + mu) - (1 / kappa + kappa * (R + B) / 2)) -
            (3 * a * (twoT - rloss + mu) - (1 / kappa + kappa * (R + twoT) / 2)) =
          (3 * a - kappa / 2) * (B - twoT) := by ring
    have hnonneg : 0 ≤ (3 * a - kappa / 2) * (B - twoT) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hup_a : 1 / kappa + kappa * (R + B) / 2 ≤ 3 * (B - rloss / 2) ^ 2 := by
    have h1 : 3 * a * (B - rloss + mu) ≤ 3 * a * (2 * B - rloss - a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 3 * a * (2 * B - rloss - a) ≤ 3 * (B - rloss / 2) ^ 2 := by
      nlinarith [sq_nonneg (a - (B - rloss / 2))]
    linarith
  set t : ℝ := R / B
  set z : ℝ := 1 / (kappa * B * R)
  have ht_pos : 0 < t := div_pos hR hB
  have hz0 : 0 < z := by unfold z; positivity
  have hz6 : z < 6 := by
    have hrl_lt : rloss < 2 * B := by linarith
    have hmul6 : 1 < 6 * (kappa * B * R) := by
      have : (1 / (3 * kappa * R)) * (3 * kappa * R) < (2 * B) * (3 * kappa * R) :=
        mul_lt_mul_of_pos_right hrl_lt (by positivity)
      have h1 : (1 / (3 * kappa * R)) * (3 * kappa * R) = 1 := by
        field_simp [hk_ne, hR_ne]
      linarith
    unfold z
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hstage3_poly : t + 1 ≤ B ^ 3 * (A_poly z * t - 2 * z ^ 2 * t ^ 2) := by
    have hid :
        (3 * (B - rloss / 2) ^ 2 - (1 / kappa + kappa * (R + B) / 2)) * (2 * z * B * t) =
          B ^ 3 * (A_poly z * t - 2 * z ^ 2 * t ^ 2) - (t + 1) := by
      unfold rloss z t A_poly
      field_simp [hk_ne, hB_ne, hR_ne]
      ring
    have hnonneg :
        0 ≤ (3 * (B - rloss / 2) ^ 2 - (1 / kappa + kappa * (R + B) / 2)) * (2 * z * B * t) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  have hB_cubed_ge : B_tri ^ 3 ≤ B ^ 3 := by
    by_cases htG : t ≤ G_fun z_star
    · have h2_mul :
          (1 / B + 1 / R) * ((4 / 9) * B) ≤ ((9 / 4) * B ^ 2) * ((4 / 9) * B) :=
        mul_le_mul_of_nonneg_right hstage2 (by positivity)
      have hl : (1 / B + 1 / R) * ((4 / 9) * B) = (4 / 9) * (1 + 1 / t) := by
        unfold t
        field_simp [hB_ne, hR_ne]
      rw [hl] at h2_mul
      have hinv : 1 / G_fun z_star ≤ 1 / t :=
        one_div_le_one_div_of_le ht_pos htG
      rw [B_tri_cubed_eq_G]
      linarith
    · have ht_gt : G_fun z_star ≤ t := le_of_lt (lt_of_not_ge htG)
      have hQ := Q_fun_nonneg_above_G hz0 hz6 ht_gt
      have hQ_rew : Q_fun z t =
          (t + 1) - B_tri ^ 3 * (A_poly z * t - 2 * z ^ 2 * t ^ 2) := by
        unfold Q_fun
        ring
      have htri_le : B_tri ^ 3 * (A_poly z * t - 2 * z ^ 2 * t ^ 2) ≤ t + 1 := by
        linarith
      have hfac_pos : 0 < A_poly z * t - 2 * z ^ 2 * t ^ 2 := by
        have hpos_rhs : 0 < B ^ 3 * (A_poly z * t - 2 * z ^ 2 * t ^ 2) := by linarith
        exact pos_of_mul_pos_right hpos_rhs (le_of_lt (pow_pos hB 3))
      exact le_of_mul_le_mul_right (le_trans htri_le hstage3_poly) hfac_pos
  have hB_ge : B_tri ≤ B :=
    le_of_cubed_le (le_of_lt hB) hB_cubed_ge
  refine ⟨hB_ge, ?_⟩
  unfold C_tri
  linarith

/-! ## Part B: Explicit Verified 25-Step Rational Contraction Ladder (`2 * B_sched = 1.9040`) -/

structure LadderStepR where
  pLo : ℝ
  pHi : ℝ
  a : ℝ
  kappa : ℝ

/-- Real-valued Stage-3 multi-field rational contraction feasibility predicate at budget `B_sched`
with guaranteed positive smoothness-hit slack `≥ 2 / 100000`. -/
def StepValidReal (s : LadderStepR) : Prop :=
  0 < s.pLo ∧ s.pLo < s.pHi ∧
    0 < s.a ∧ s.a ≤ B_sched ∧
    0 < s.kappa ∧ s.kappa < 6 * s.a ∧
    B_sched - 1 / (3 * s.kappa * s.pLo) + (B_sched - s.a) ≤ B_sched ∧
    (1 / s.kappa + s.kappa * (s.pHi + B_sched) / 2) / (3 * s.a) + 2 / 100000 ≤
      B_sched - 1 / (3 * s.kappa * s.pLo) + (B_sched - s.a)

def ChainValidReal : List LadderStepR → ℝ → ℝ → Prop
  | [], cur, target => cur = target
  | s :: rest, cur, target =>
      s.pLo = cur ∧ StepValidReal s ∧ ChainValidReal rest s.pHi target

/-- Explicit 25-step rational contraction ladder from `B_sched = 119 / 125 = 0.9520` up to
`R_aux_sched = 1013 / 1000 = 1.013`. -/
def ladderStepsR : List LadderStepR := [
  ⟨119 / 125, 95829 / 100000, 82677 / 100000, 699 / 500⟩,
  ⟨95829 / 100000, 96413 / 100000, 41353 / 50000, 174 / 125⟩,
  ⟨96413 / 100000, 96953 / 100000, 82763 / 100000, 139 / 100⟩,
  ⟨96953 / 100000, 12181 / 12500, 82797 / 100000, 693 / 500⟩,
  ⟨12181 / 12500, 979 / 1000, 10353 / 12500, 691 / 500⟩,
  ⟨979 / 1000, 98311 / 100000, 5179 / 6250, 69 / 50⟩,
  ⟨98311 / 100000, 49341 / 50000, 518 / 625, 172 / 125⟩,
  ⟨49341 / 50000, 99017 / 100000, 41463 / 50000, 172 / 125⟩,
  ⟨99017 / 100000, 99317 / 100000, 20733 / 25000, 343 / 250⟩,
  ⟨99317 / 100000, 19917 / 20000, 82951 / 100000, 137 / 100⟩,
  ⟨19917 / 20000, 6239 / 6250, 10373 / 12500, 137 / 100⟩,
  ⟨6239 / 6250, 100037 / 100000, 16599 / 20000, 171 / 125⟩,
  ⟨100037 / 100000, 50113 / 50000, 83021 / 100000, 171 / 125⟩,
  ⟨50113 / 50000, 100393 / 100000, 41513 / 50000, 683 / 500⟩,
  ⟨100393 / 100000, 100541 / 100000, 83047 / 100000, 683 / 500⟩,
  ⟨100541 / 100000, 100671 / 100000, 83047 / 100000, 341 / 250⟩,
  ⟨100671 / 100000, 50393 / 50000, 41531 / 50000, 341 / 250⟩,
  ⟨50393 / 50000, 100887 / 100000, 20769 / 25000, 341 / 250⟩,
  ⟨100887 / 100000, 4039 / 4000, 83071 / 100000, 681 / 500⟩,
  ⟨4039 / 4000, 101053 / 100000, 83081 / 100000, 681 / 500⟩,
  ⟨101053 / 100000, 101121 / 100000, 83073 / 100000, 34 / 25⟩,
  ⟨101121 / 100000, 101181 / 100000, 83099 / 100000, 681 / 500⟩,
  ⟨101181 / 100000, 101233 / 100000, 5193 / 6250, 34 / 25⟩,
  ⟨101233 / 100000, 101279 / 100000, 41547 / 50000, 34 / 25⟩,
  ⟨101279 / 100000, 1013 / 1000, 5187 / 6250, 337 / 250⟩
]

theorem ladderStepsR_length : ladderStepsR.length = 25 := rfl

theorem ladderStepsR_valid : ChainValidReal ladderStepsR B_sched R_aux_sched := by
  simp only [ChainValidReal, StepValidReal, ladderStepsR, B_sched, R_aux_sched]
  norm_num

/-- Real-valued constructive certificate: the 25-step multi-field shared-root rational ladder
continuously bridges `[B_sched, R_aux_sched] = [0.9520, 1.013]` with positive smoothness slack
`≥ 2 / 100000` at every step, achieving total corank-free factoring rate
`2 * B_sched = 1.9040 < (64/9)^(1/3)`. -/
theorem stage3_ladder_feasible_at_B_sched :
    ladderStepsR.length = 25 ∧
      ChainValidReal ladderStepsR B_sched R_aux_sched ∧
      C_tri < 2 * B_sched ∧
      2 * B_sched < ((64 : ℝ) / 9) ^ ((1 : ℝ) / 3) :=
  ⟨ladderStepsR_length, ladderStepsR_valid, two_B_sched_bounds.1, two_B_sched_bounds.2⟩

end MultiFieldRationalLadder

#print axioms MultiFieldRationalLadder.corank_free_global_lower_bound
#print axioms MultiFieldRationalLadder.ladderStepsR_valid
#print axioms MultiFieldRationalLadder.stage3_ladder_feasible_at_B_sched
end
