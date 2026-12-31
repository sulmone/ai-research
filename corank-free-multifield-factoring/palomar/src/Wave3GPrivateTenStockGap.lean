/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenPaidProbability
public import LateMainSourceRate
import all LateMainSourceRate
import all Wave3GPrivateTenCutoffs
import all Wave3GPrivateTenBoxes

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenStockGap

open Filter Real Finset FifthOwnRationalPopulation FifthWindowCase
open Wave3GPrivateTenBoxes
open MainPrivateEntropyLimit (topCutoff topRate)
open MainRoutedSchedule (xfrac Bands windowBounds)
open scoped Topology Classical

open private multiplier from Wave3GPrivateTenCutoffs
open private bottom_scale top_scale from Wave3GPrivateTenBoxes

set_option maxHeartbeats 3300000

private theorem gap (j : Fin 10) (k : Fin 5) :
    multiplier j+1/100000 ≤ xfrac k ∨ xfrac k+1/100000 ≤ multiplier j := by
  fin_cases j <;> fin_cases k <;> norm_num [multiplier,xfrac]

private theorem bounds (j : Fin 10) : ∀ᶠ N : ℕ in atTop,
    (multiplier j-1/1000000)*topBits N < (bottom N j:ℝ) ∧
    (top N j:ℝ) < (multiplier j+1/1000000)*topBits N := by
  have pos : 0 < topRate := by unfold topRate; positivity
  have low : (multiplier j-1/1000000)*topRate < multiplier j*topRate :=
    mul_lt_mul_of_pos_right (by linarith) pos
  have high : multiplier j*topRate < (multiplier j+1/1000000)*topRate :=
    mul_lt_mul_of_pos_right (by linarith) pos
  have f (c : ℝ) : Tendsto (fun N : ℕ => (c*(topBits N:ℝ))/workScale N) atTop (𝓝 (c*topRate)) :=
    by simpa only [mul_div_assoc] using topCutoff.const_mul c
  filter_upwards [(f _).eventually_lt (bottom_scale j) low,(top_scale j).eventually_lt (f _) high,
    workTop.eventually_gt_atTop 0] with N d e wp
  exact ⟨(div_lt_div_iff_of_pos_right wp).mp d,(div_lt_div_iff_of_pos_right wp).mp e⟩

/-- No centered ten-screen dyadic band eventually belongs to any
stock five-screen window. Stock reached-band estimates therefore
need a genuine change in their hypothesis, even before field degree. -/
theorem stock_bands_disjoint :
    ∀ᶠ N : ℕ in atTop,∀ i : Bin N,∀ k : Fin 5,¬Bands N k i.2.val := by
  filter_upwards [eventually_all.mpr bounds,windowBounds] with N bin stock
  intro i k same
  have old := stock k i.2.val same
  have band := mem_Icc.mp i.2.property
  have lo : (bottom N i.1:ℝ) ≤ i.2.val := Nat.cast_le.mpr band.1
  have hi : (i.2.val:ℝ) ≤ top N i.1 := Nat.cast_le.mpr band.2
  have subtract : (((i.2.val-1:ℕ):ℝ)) ≤ i.2.val := Nat.cast_le.mpr (Nat.sub_le _ _)
  have p : (0:ℝ) ≤ topBits N := Nat.cast_nonneg _
  obtain r|r := gap i.1 k
  · have scale := mul_le_mul_of_nonneg_right r p
    linarith only [(bin i.1).2,old.1,hi,subtract,scale,p,
      show (multiplier i.1+1/1000000)*(topBits N:ℝ)=
        multiplier i.1*topBits N+(topBits N:ℝ)/1000000 by ring,
      show (multiplier i.1+1/100000)*(topBits N:ℝ)=
        multiplier i.1*topBits N+(topBits N:ℝ)/100000 by ring]
  · have scale := mul_le_mul_of_nonneg_right r p
    linarith only [(bin i.1).1,old.2,lo,scale,p,
      show (multiplier i.1-1/1000000)*(topBits N:ℝ)=
        multiplier i.1*topBits N-(topBits N:ℝ)/1000000 by ring,
      show (xfrac k+1/100000)*(topBits N:ℝ)=
        xfrac k*topBits N+(topBits N:ℝ)/100000 by ring]

end Wave3GPrivateTenStockGap

#print axioms Wave3GPrivateTenStockGap.stock_bands_disjoint
