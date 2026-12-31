/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRoute10
public import CoppersmithUnaryPeeling

@[expose] public section

noncomputable section
namespace Wave3GMainRoute10Scales

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open scoped Topology
open Wave3GMainRoute10 (sourceUpper10 sourceUpper10_log)
open Wave3GPrivateTenMainInputs (δ)
open TenScreenSchedule (theta_lo_10 R_10 lo_max_10)
open CoppersmithUnaryPeeling (B_peel)

set_option maxHeartbeats 3600000
set_option maxRecDepth 15000

def lowBandRate (d : ℝ) : ℝ := d*(theta_lo_10/3)+1/(3*d*R_10)

theorem low_band_rates :
    lowBandRate δ < B_peel ∧ B_peel < (83/100:ℝ)*(theta_lo_10/3) ∧
      B_peel < lowBandRate (83/100:ℝ) := by
  norm_num [lowBandRate,Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10,
    theta_lo_10,R_10,B_peel]

theorem terminal_above : ∀ᶠ N : ℕ in atTop,
    LatePrivateCutoffs.units (19019/20000) N < 2^FifthWindowCase.baseBits N := by
  have stock := AuxiliaryPrintedScales.alphabetScale (83/100) (9614997/10000000)
    (by norm_num) (by norm_num)
  have needed := LatePrivateCutoffs.units_limit (c:=19019/20000) (by norm_num)
  filter_upwards [needed.eventually_lt stock (by norm_num : ((19019/20000:ℚ):ℝ) < 9614997/10000000),
    timeTop.eventually_gt_atTop 0] with N h hp
  have log_lt := (div_lt_div_iff_of_pos_right hp).mp h
  have positive : (0:ℝ) < LatePrivateCutoffs.units (19019/20000) N :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have stockp : (0:ℝ) < AuxiliaryPrintedScales.alphabet (83/100) (9614997/10000000) N :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have t := (log_lt_log_iff positive stockp).mp log_lt
  exact_mod_cast t

theorem retimed_height_bounds : ∀ᶠ N : ℕ in atTop,
    workScale N ≤ log (Wave3GPrivateTenMainInputs.fieldHeight N:ℝ) ∧
      log (Wave3GPrivateTenMainInputs.fieldHeight N:ℝ) ≤ (5/4:ℝ)*workScale N := by
  let h := Wave3GPrivateTenMainInputs.field_height_scale
  filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (1:ℝ) < 500/409)),
    h.eventually (gt_mem_nhds (by norm_num : (500/409:ℝ) < 5/4)),
    workTop.eventually_gt_atTop 0] with N l u wp
  exact ⟨by simpa only [one_mul] using ((lt_div_iff₀ wp).mp l).le,
    ((div_lt_iff₀ wp).mp u).le⟩

/-- The parent box is wider than the largest private tag. Its
rational relative surplus survives changing the main degree and base,
because the exact lower box term only uses the common outer height. -/
theorem rational_volume {B : ℚ} :
    ∀ᶠ N : ℕ in atTop,∀ p : ℕ,0 < p → p ≤ sourceUpper10 N →
    (2/45:ℝ)*workScale N ≤ 
      2*log (Wave3GPrivateTenMainInputs.width N B (Wave3GPrivateTenMainInputs.top N):ℝ)-log (p:ℝ) := by
  filter_upwards [sourceUpper10_log,mainRanges,workTop.eventually_ge_atTop 0] with N upper scales wp
  intro p pp cut
  have logp := upper p pp cut
  have e := FifthWindowCase.widthMargin (FifthWindowCase.topBits N) (Wave3GPrivateTenMainInputs.base N B)
  have a : (5001:ℝ)*FifthWindowCase.topBits N ≤ 
      10000*(FifthWindowCase.boxBits (FifthWindowCase.topBits N) (Wave3GPrivateTenMainInputs.base N B):ℝ) := by
    exact_mod_cast e
  have pay := mul_le_mul_of_nonneg_right a (log_pos (by norm_num : (1:ℝ) < 2)).le
  have bound : (3/5:ℝ)*workScale N ≤ (FifthWindowCase.topBits N:ℝ)*log 2 := scales.1
  unfold Wave3GPrivateTenMainInputs.width Wave3GPrivateTenMainInputs.top
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  linarith only [logp,pay,bound,wp,
    show 5001*(FifthWindowCase.topBits N:ℝ)*log 2=
      5001*((FifthWindowCase.topBits N:ℝ)*log 2) by ring,
    show 10000*(FifthWindowCase.boxBits (FifthWindowCase.topBits N)
      (Wave3GPrivateTenMainInputs.base N B):ℝ)*log 2=
      10000*((FifthWindowCase.boxBits (FifthWindowCase.topBits N)
      (Wave3GPrivateTenMainInputs.base N B):ℝ)*log 2) by ring]


private theorem base_le_stock {B : ℚ} (bp : (0:ℝ)<B) (lo : (B:ℝ)<9614997/10000000) :
    ∀ᶠ N : ℕ in atTop,Wave3GPrivateTenMainInputs.base N B≤FifthWindowCase.baseBits N := by
  have stock := AuxiliaryPrintedScales.alphabetScale (83/100) (9614997/10000000)
    (by norm_num) (by norm_num)
  have retimed := LatePrivateCutoffs.units_limit bp
  filter_upwards [retimed.eventually_lt stock lo,timeTop.eventually_gt_atTop 0] with N h hp
  have g := (div_lt_div_iff_of_pos_right hp).mp h
  have positive : (0:ℝ)<LatePrivateCutoffs.units B N := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have stockp : (0:ℝ)<AuxiliaryPrintedScales.alphabet (83/100) (9614997/10000000) N :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have q : LatePrivateCutoffs.units B N≤2^FifthWindowCase.baseBits N :=
    by exact_mod_cast ((log_lt_log_iff positive stockp).mp g).le
  have v := Nat.size_le_size q
  unfold Wave3GPrivateTenMainInputs.base
  rw [Nat.size_pow] at v
  omega

/-- Keep the common outer level at stock topBits while replacing the
degree, field height and base in the finite rational experiment. -/
theorem retimed_ranges {B : ℚ} (bp : (0:ℝ)<B) (lo : (B:ℝ)<9614997/10000000) :
    ∀ᶠ N : ℕ in atTop,
      let V := Wave3GPrivateTenMainInputs.width N B (Wave3GPrivateTenMainInputs.top N)
      let M := Wave3GPrivateTenMainInputs.fieldHeight N
      (3/5:ℝ)*workScale N≤(FifthWindowCase.topBits N:ℝ)*log 2 ∧
      (FifthWindowCase.topBits N:ℝ)*log 2≤(4/5:ℝ)*workScale N ∧
      (3/10:ℝ)*workScale N≤log (V:ℝ) ∧ log (V:ℝ)≤(9/20:ℝ)*workScale N ∧
      workScale N≤log (M:ℝ) ∧ log (M:ℝ)≤(5/4:ℝ)*workScale N ∧
      1000*H N≤log ((2^rationalBits N:ℕ):ℝ) ∧ log ((2^rationalBits N:ℕ):ℝ)≤1100*H N := by
  filter_upwards [mainRanges,retimed_height_bounds,base_le_stock bp lo,workTop.eventually_ge_atTop 0]
    with N ⟨L,U,Vl,Vu,_,_,yl,yu⟩ ⟨Ml,Mu⟩ base W0
  intro V M
  have vpos : (0:ℝ)<V := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have outer : V≤FifthWindowCase.parentV N := by
    unfold V Wave3GPrivateTenMainInputs.width Wave3GPrivateTenMainInputs.top
      FifthWindowCase.parentV FifthWindowCase.boxBits
    exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right
      (by omega : 5001*FifthWindowCase.topBits N+5099*Wave3GPrivateTenMainInputs.base N B+9999≤
        5001*FifthWindowCase.topBits N+5099*FifthWindowCase.baseBits N+9999))
  have wide := FifthWindowCase.widthMargin (FifthWindowCase.topBits N) (Wave3GPrivateTenMainInputs.base N B)
  have low : (3/10:ℝ)*workScale N≤log (V:ℝ) := by
    unfold V Wave3GPrivateTenMainInputs.width Wave3GPrivateTenMainInputs.top
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    have x : (5001:ℝ)*FifthWindowCase.topBits N≤
      10000*(FifthWindowCase.boxBits (FifthWindowCase.topBits N) (Wave3GPrivateTenMainInputs.base N B):ℝ) :=
      by exact_mod_cast wide
    have pay := mul_le_mul_of_nonneg_right x (log_pos (by norm_num : (1:ℝ)<2)).le
    linarith only [L,pay,W0,
      show 5001*(FifthWindowCase.topBits N:ℝ)*log 2=
        5001*((FifthWindowCase.topBits N:ℝ)*log 2) by ring,
      show 10000*(FifthWindowCase.boxBits (FifthWindowCase.topBits N)
        (Wave3GPrivateTenMainInputs.base N B):ℝ)*log 2=
        10000*((FifthWindowCase.boxBits (FifthWindowCase.topBits N)
        (Wave3GPrivateTenMainInputs.base N B):ℝ)*log 2) by ring]
  exact ⟨L,U,low,(log_le_log vpos (Nat.cast_le.mpr outer)).trans Vu,Ml,Mu,yl,yu⟩

end Wave3GMainRoute10Scales

#print axioms Wave3GMainRoute10Scales.terminal_above
#print axioms Wave3GMainRoute10Scales.rational_volume

#print axioms Wave3GMainRoute10Scales.retimed_ranges
