/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CoppersmithUnaryPeeling

@[expose] public section

/-! Choose rational band endpoints and a rational anchor cutoff. A
small decrease of the real anchor cutoff preserves half of the slack. -/
noncomputable section
namespace RationalPeelingPlanCm

open Coppersmith CoppersmithUnaryPeeling Real

set_option maxRecDepth 19000
set_option maxHeartbeats 3800000

structure Step where
  lower : ℚ
  upper : ℚ
  anchor : ℚ

def Step.real (x : Step) : PeelingStepR :=
  ⟨x.lower, x.upper, x.anchor⟩

theorem rounding {B m : ℝ} {lo hi : ℚ} {x : ℝ}
    (Bnear : b_copp < B) (Bcap : B ≤ 1) (mPos : 0 < m)
    (hiCap : (hi:ℝ) ≤ 103/100)
    (valid : PeelingStepValidAt B kappa_u eta_copp m ⟨lo, hi, x⟩) :
    ∃ a : ℚ, 0 < (a:ℝ) ∧ (a:ℝ) < x ∧
      PeelingStepValidAt B kappa_u eta_copp (m/2) (Step.real ⟨lo, hi, a⟩) := by
  obtain ⟨p0, pLt, a0, lower, upper, κp, κcap, work, bulk, source, room, slope⟩ := valid
  dsimp only at p0 pLt lower upper work bulk source slope
  let δ := min (m/100) (1/100)
  have δp : 0<δ := lt_min (by positivity) (by norm_num)
  obtain ⟨a, close, small⟩ := exists_rat_btwn (show x-δ < x by linarith only [δp])
  have floor : (1/2:ℝ) ≤ x := by
    have balance := eta_add_a
    linarith only [balance, a_copp_bounds.1, lower, Bnear, mPos]
  have a49 : (49/100:ℝ) < a := by linarith only [close, floor, min_le_right (m/100) (1/100)]
  have ap : (0:ℝ) < a := (by norm_num : (0:ℝ) < 49/100).trans a49
  have xp : 0 < x := ap.trans small
  have near : x-(a:ℝ) ≤ m/100 := by linarith only [close, min_le_left (m/100) (1/100)]
  let numerator := 1/kappa_u+kappa_u*((hi:ℝ)+B)/2
  have κ1 : 1 ≤ kappa_u := by linarith only [kappa_u_bounds.1]
  have κ2 : kappa_u ≤ 2 := by linarith only [kappa_u_bounds.2]
  have sum0 : 0 ≤ (hi:ℝ)+B := by linarith only [p0,pLt,Bnear,b_copp_pos]
  have cap : numerator ≤ 4 := by
    dsimp only [numerator]
    have inv := (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) κ1)
    have prod := mul_le_mul_of_nonneg_right κ2 sum0
    linarith only [inv, prod, hiCap, Bcap]
  have diff : numerator/(3*(a:ℝ))-numerator/(3*x) =
      numerator*(x-(a:ℝ))/(3*x*(a:ℝ)) := by
    field_simp [ap.ne',xp.ne']
  have fraction : numerator*(x-(a:ℝ))/(3*x*(a:ℝ)) ≤ m/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 3*x*(a:ℝ))).mpr
    have left := (mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr small.le)).trans
      (mul_le_mul_of_nonneg_left near (by norm_num : (0:ℝ)≤4))
    have right : (7/10:ℝ) ≤ 3*x*(a:ℝ) := by
      have prod := mul_le_mul floor a49.le (by norm_num : (0:ℝ)≤49/100) xp.le
      rw [mul_assoc]
      linarith only [prod]
    have paid := mul_le_mul_of_nonneg_left right (half_pos mPos).le
    have constants : 4*(m/100) ≤ (m/2)*(7/10:ℝ) := by linarith only [mPos]
    exact left.trans (constants.trans paid)
  have moved : numerator/(3*(a:ℝ)) + m/2 ≤ numerator/(3*x)+m := by
    linarith only [fraction,diff]
  refine ⟨a, ap, small, p0, pLt, a0, ?_, ?_, κp, κcap, work, ?_, ?_, room, ?_⟩
  · dsimp only [Step.real]
    linarith only [lower, near, mPos]
  · dsimp only [Step.real]
    linarith only [upper, small, mPos]
  · dsimp only [Step.real]
    linarith only [bulk, small, mPos]
  · exact moved.trans source
  · dsimp only [Step.real]
    linarith only [slope, small]

theorem ladder {B δ : ℝ} (Bnear : b_copp < B) (Bcap : B ≤ 1)
    (base : B = b_copp+δ) (positive : 0 < δ) (small : δ ≤ 1/2000)
    (stride : ℚ) (sp : 0 < (stride:ℝ)) (ss : (stride:ℝ) ≤ δ/2) :
    ∀ (n : ℕ) (start : ℚ), B ≤ (start:ℝ) →
      (start:ℝ) + (n:ℝ)*stride ≤ 103/100 →
      ∃ xs : List Step, xs.length = n ∧
        PeelingChainValidAt B kappa_u eta_copp (δ/20) (xs.map Step.real)
          (start:ℝ) ((start:ℝ)+(n:ℝ)*stride) := by
  intro n
  induction n with
  | zero =>
    intro start _ _
    exact ⟨[], rfl, by simp [PeelingChainValidAt]⟩
  | succ n ih =>
    intro start lower upper
    let next := start + stride
    have next_eq : (next:ℝ) = (start:ℝ) + (stride:ℝ) := by simp [next]
    have tailTop : (next:ℝ)+(n:ℝ)*stride = (start:ℝ)+((n+1:ℕ):ℝ)*stride := by
      rw [next_eq, Nat.cast_succ]
      ring
    have firstTop : (start:ℝ)+(stride:ℝ) ≤ 103/100 := by
      rw [Nat.cast_succ] at upper
      have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) sp.le
      linarith only [h,upper]
    have lower' : b_copp+δ ≤ (start:ℝ) := base ▸ lower
    have first := universal_peeling_step_valid positive small lower' sp ss firstTop
    rw [←base, ←next_eq] at first
    obtain ⟨anchor, _, _, accepted⟩ := rounding Bnear Bcap
      (div_pos positive (by norm_num : (0:ℝ)<10)) (next_eq.symm ▸ firstTop) first
    have tailLower : B ≤ (next:ℝ) := by rw [next_eq]; linarith only [lower,sp]
    obtain ⟨tail, size, valid⟩ := ih next tailLower (tailTop.trans_le upper)
    refine ⟨⟨start,next,anchor⟩::tail, by simp [size], ?_⟩
    rw [←tailTop]
    change (start:ℝ) = (start:ℝ) ∧ PeelingStepValidAt B kappa_u eta_copp (δ/20)
      (Step.real ⟨start,next,anchor⟩) ∧ PeelingChainValidAt B kappa_u eta_copp
      (δ/20) (tail.map Step.real) (next:ℝ) ((next:ℝ)+(n:ℝ)*stride)
    exact ⟨rfl, by simpa only [div_div, show (10:ℝ)*2=20 by norm_num] using accepted, valid⟩

theorem schedule (slack : ℝ) (positive : 0 < slack) :
    ∃ (B : ℚ) (margin : ℝ) (xs : List Step), b_copp < (B:ℝ) ∧
      2*(B:ℝ) < C_m + slack/4 ∧ (B:ℝ) ≤ 24/25 ∧
      0 < margin ∧ xs ≠ [] ∧
      PeelingChainValidAt B kappa_u eta_copp margin (xs.map Step.real) B (103/100) := by
  let gap := min (slack/8) (1/2000)
  have gp : 0 < gap := lt_min (by positivity) (by norm_num)
  obtain ⟨B, lo, top⟩ := exists_rat_btwn (show b_copp < b_copp+gap by linarith only [gp])
  let δ := (B:ℝ)-b_copp
  have base : (B:ℝ) = b_copp+δ := by dsimp only [δ]; ring
  have dp : 0 < δ := sub_pos.mpr lo
  have ds : δ ≤ 1/2000 := by linarith only [top, min_le_right (slack/8) (1/2000)]
  have cap : (B:ℝ) ≤ 24/25 := by linarith only [base, ds, b_copp_bounds.2]
  let R : ℚ := 103/100
  have Rcast : (R:ℝ) = (103/100:ℝ) := by norm_num [R]
  have larger : B < R := by exact_mod_cast (show (B:ℝ) < (R:ℝ) by rw [Rcast]; linarith only [cap])
  obtain ⟨n, enough⟩ := exists_nat_gt (((R:ℝ)-(B:ℝ))/(δ/2))
  let count := n+1
  let stride := (R-B)/(count:ℚ)
  have cp : 0 < (count:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have cast : (stride:ℝ) = ((R:ℝ)-(B:ℝ))/(count:ℝ) := by
    simp [stride, Rat.cast_div, Rat.cast_sub]
  have sp : 0 < (stride:ℝ) := by rw [cast]; exact div_pos (sub_pos.mpr (by exact_mod_cast larger)) cp
  have ss : (stride:ℝ) ≤ δ/2 := by
    rw [cast, div_le_iff₀ cp, mul_comm]
    have e := (div_lt_iff₀ (half_pos dp)).mp enough
    dsimp only [count]
    push_cast
    linarith only [e, dp]
  have endAt : (B:ℝ)+(count:ℝ)*stride = (103/100:ℝ) := by
    rw [cast, ←Rcast]
    field_simp [cp.ne']
    ring
  obtain ⟨xs, size, valid⟩ := ladder lo (cap.trans (by norm_num)) base dp ds stride sp ss
    count B le_rfl endAt.le
  refine ⟨B, δ/20, xs, lo, ?_, cap, by positivity, ?_, ?_⟩
  · have constraint := min_le_left (slack/8) (1/2000)
    have equality : C_m = 2*b_copp := by unfold b_copp; ring
    linarith only [equality, top, constraint]
  · intro empty
    rw [empty, List.length_nil] at size
    exact (Nat.succ_ne_zero n) size.symm
  · rwa [endAt] at valid

end RationalPeelingPlanCm

#print axioms RationalPeelingPlanCm.rounding
#print axioms RationalPeelingPlanCm.schedule
