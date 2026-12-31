/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CoppersmithConstants
public import LatePrivateCutoffs
import all LatePrivateCutoffs

@[expose] public section

noncomputable section
namespace Wave3GAuxFieldAmplification

open Real Filter IntegerInputScales Coppersmith
open FifthOwnRationalPopulation (timeTop)
open scoped Topology

/-- Leave room between the per-field hit exponent and the combined
algebraic column exponent. The two executable cutoffs are rational. -/
theorem cutoffs {B margin : ℝ} (base : b_copp < B) (pos : 0 < margin)
    (small : margin ≤ eta_copp) :
    ∃ η A : ℚ, 0 < (η : ℝ) ∧ 0 < (A : ℝ) ∧
      eta_copp-3*margin/8 < (η : ℝ) ∧ (η : ℝ) < eta_copp-margin/4 ∧
      B-eta_copp < (A : ℝ) ∧ (A : ℝ) < B-eta_copp+margin/8 ∧
      (A : ℝ)+(η : ℝ) < B-margin/8 := by
  obtain ⟨η,hη,jη⟩ := exists_rat_btwn (show eta_copp-3*margin/8 < eta_copp-margin/4 by linarith)
  obtain ⟨A,hA,jA⟩ := exists_rat_btwn (show B-eta_copp < B-eta_copp+margin/8 by linarith)
  refine ⟨η,A,?_,?_,hη,jη,hA,jA,?_⟩
  · linarith only [small,pos,hη]
  · linarith only [hA,base,eta_add_a,a_copp_pos]
  · linarith only [jA,jη]

private theorem units_upper {A : ℚ} (pos : 0 < (A : ℝ)) {δ : ℝ} (slack : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (LatePrivateCutoffs.units A N : ℝ) ≤ exp (((A : ℝ)+δ)*H N) := by
  filter_upwards [(LatePrivateCutoffs.units_limit pos).eventually
    (Iio_mem_nhds (show (A : ℝ) < (A : ℝ)+δ by linarith)), timeTop.eventually_gt_atTop 0] with N bound Hp
  have unitPos : 0 < (LatePrivateCutoffs.units A N : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  rw [←exp_log unitPos,exp_le_exp]
  exact (div_lt_iff₀ Hp).mp bound |>.le

/-- The combined field count and per-field factor base have a strict
exponent gap even after any fixed polynomial in the field degree scale. -/
theorem column_gap {A η : ℚ} {B margin : ℝ}
    (a : 0 < (A : ℝ)) (e : 0 < (η : ℝ)) (pos : 0 < margin)
    (gap : (A : ℝ)+(η : ℝ) ≤ B-margin/8) :
    ∀ᶠ N : ℕ in atTop, (LatePrivateCutoffs.units A N : ℝ) *
      (LatePrivateCutoffs.units η N : ℝ) ≤ exp ((B-margin/16)*H N) := by
  filter_upwards [units_upper a (show 0 < margin/32 by positivity),
    units_upper e (show 0 < margin/32 by positivity), timeTop.eventually_ge_atTop 0] with N col pool H0
  calc
    _ ≤ exp (((A : ℝ)+margin/32)*H N)*exp (((η : ℝ)+margin/32)*H N) :=
      mul_le_mul col pool (Nat.cast_nonneg _) (exp_pos _).le
    _ ≤ _ := by
      rw [←exp_add,exp_le_exp]
      have scaled := mul_le_mul_of_nonneg_right gap H0
      linarith only [scaled]

/-- Each independent field slot pays its own probability of missing.
The product of those misses is smaller than every fixed exponential. -/
theorem miss {η : ℚ} {margin : ℝ} (ep : 0 < (η : ℝ)) (pos : 0 < margin)
    (lift : eta_copp-3*margin/8 ≤ (η : ℝ)) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, p ≤ 1 →
      exp (-((eta_copp-margin/2)*H N)) ≤ p →
      (1-p)^LatePrivateCutoffs.units η N ≤ exp (-(K*H N)) := by
  have floorLt : (η : ℝ)-margin/16 < η := by linarith
  filter_upwards [(LatePrivateCutoffs.units_limit ep).eventually (Ioi_mem_nhds floorLt),
    timeTop.eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop (2*K/(margin/16)^2)] with N lower Hpos Hbig
  intro p p1 hit
  have p0 := (exp_pos _).le.trans hit
  have unitPos : 0 < (LatePrivateCutoffs.units η N : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have slots : exp (((η : ℝ)-margin/16)*H N) ≤ (LatePrivateCutoffs.units η N : ℝ) := by
    rw [←exp_log unitPos,exp_le_exp]
    exact ((lt_div_iff₀ Hpos).mp lower).le
  have effective : exp ((margin/16)*H N) ≤ (LatePrivateCutoffs.units η N : ℝ)*p := by
    calc
      _ ≤ exp (((η : ℝ)-margin/16)*H N)*exp (-((eta_copp-margin/2)*H N)) := by
        rw [←exp_add,exp_le_exp]
        have scaled := mul_le_mul_of_nonneg_right lift Hpos.le
        linarith only [scaled]
      _ ≤ _ := mul_le_mul slots hit (exp_pos _).le unitPos.le
  have growth : K*H N ≤ exp ((margin/16)*H N) := by
    have m0 : 0 < margin/16 := by positivity
    have coeff : 2*K ≤ (margin/16)^2*H N := by
      have room := (div_le_iff₀ (sq_pos_of_pos m0)).mp Hbig
      simpa only [mul_comm] using room
    have paid := mul_le_mul_of_nonneg_right coeff Hpos.le
    have quad := quadratic_le_exp_of_nonneg (mul_nonneg m0.le Hpos.le)
    nlinarith only [paid,quad,mul_nonneg m0.le Hpos.le]
  have each : 1-p ≤ exp (-p) := by linarith only [add_one_le_exp (-p)]
  calc
    _ ≤ (exp (-p))^LatePrivateCutoffs.units η N := pow_le_pow_left₀ (sub_nonneg.mpr p1) each _
    _ ≤ _ := by
      rw [←exp_nat_mul,exp_le_exp]
      have h := growth.trans effective
      linarith only [h]

end Wave3GAuxFieldAmplification

#print axioms Wave3GAuxFieldAmplification.cutoffs
#print axioms Wave3GAuxFieldAmplification.column_gap
#print axioms Wave3GAuxFieldAmplification.miss
