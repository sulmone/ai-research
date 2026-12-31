/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRoutedDensity

@[expose] public section

noncomputable section
namespace Wave3GMainRoutedCrop

open Real
set_option maxRecDepth 6000

/-- A fixed radial crop, plus one parent factor, stays within the
300-work-scale allowance on a routed endpoint. -/
theorem bounds {X x y p W L U : ℝ}
    (W1 : 1≤W) (Xp : 0<X) (yp : 0<y) (pp : 0<p)
    (yCap : log y≤W) (pCap : log p≤W)
    (crop : X/(2*y^256*p)≤x) (xHi : x≤X)
    (rawLo : L≤log X) (rawHi : log X≤U) :
    0<x ∧ L-300*W≤log x ∧ log x≤U := by
  have den : 0<2*y^256*p := mul_pos (mul_pos (by norm_num) (pow_pos yp _)) pp
  have pos : 0<x := (div_pos Xp den).trans_le crop
  have xL := log_le_log (div_pos Xp den) crop
  rw [log_div Xp.ne' den.ne',
    log_mul (mul_pos (by norm_num : (0:ℝ)<2) (pow_pos yp _)).ne' pp.ne',
    log_mul (by norm_num) (pow_ne_zero _ yp.ne'),log_pow] at xL
  have l2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  norm_num only [Nat.cast_ofNat] at xL
  exact ⟨pos,by linarith only [rawLo,xL,yCap,pCap,l2,W1],(log_le_log pos xHi).trans rawHi⟩

end Wave3GMainRoutedCrop

#print axioms Wave3GMainRoutedCrop.bounds
