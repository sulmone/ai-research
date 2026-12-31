/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideCroppedAxisCm

@[expose] public section

/-! The ordinary retimed reference axis pays the radial crop and the
local saddle input at the exact floored radius. -/
noncomputable section
namespace RetimedWideOrdinaryCroppedSizeCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale scaleTop timeTop)
open OriginalUniformSignedScales (levelY)
open scoped Topology

set_option maxRecDepth 14000
set_option maxHeartbeats 3900000

theorem endpoint :
    ∀ᶠ N : ℕ in atTop, ∀ e h : ℕ, ∀ X : ℝ,
      (47/50:ℝ)*H N≤levelY e → 2≤X →
      Wave3GMainRetimedIdealPair.AxisBounds N 0 e X →
      4≤X/(((2^e:ℕ):ℝ)^(256:ℝ)) ∧ 13≤⌊X⌋₊ ∧ (L N)^16≤log X ∧
      rootScale N≤10*FixedContentBand.index e ⌊X⌋₊ 1 ∧
      FixedContentBand.index e ⌊X⌋₊ 1≤3*rootScale N ∧
      exp (-H N)≤PhysicalPointTest.ref (.ordinary (e:=e)) ⌊X⌋₊ h := by
  filter_upwards [scaleTop.eventually_ge_atTop 2600,timeTop.eventually_ge_atTop 1,
    IntegerInputScales.schedule 2] with N root Hwide sch
  intro e h X YL Xtwo axis
  let Y := levelY e
  let y := ((2^e:ℕ):ℝ)
  have Xp : 0<X := zero_lt_two.trans_le Xtwo
  have Hpos : 0<H N := zero_lt_one.trans_le Hwide
  have Yp : 0<Y := (mul_pos (by norm_num : (0:ℝ)<47/50) Hpos).trans_le YL
  have Ybig : (47/50:ℝ)≤Y := by linarith only [Hwide,YL]
  have yone : (1:ℝ)≤y := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have yp : 0<y := zero_lt_one.trans_le yone
  have fnear : X/2≤(⌊X⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one X,Xtwo]
  have ffar : (⌊X⌋₊:ℝ)≤X := Nat.floor_le Xp.le
  have fact : X/(2*y^(256:ℝ))≤(⌊X⌋₊:ℝ) :=
    (div_le_div_of_nonneg_left Xp.le (by norm_num : (0:ℝ)<2)
      (le_mul_of_one_le_right (by norm_num : (0:ℝ)≤2) (one_le_rpow yone (by norm_num)))).trans fnear
  obtain ⟨_floor,_,low,hi,ref⟩ := axis.cropped ⌊X⌋₊ 1 (by decide) (by decide) fact ffar
  have fpos : 0<(⌊X⌋₊:ℝ) := (half_pos Xp).trans_le fnear
  have logF : 260*Y≤log (⌊X⌋₊:ℝ) := by
    have h := mul_le_mul_of_nonneg_right ((le_trans root low : (2600:ℝ)≤_) ) Yp.le
    simp only [FixedContentBand.index,Nat.cast_one,div_one] at h
    change (2600:ℝ)*Y ≤ (10*(log (⌊X⌋₊:ℝ)/Y))*Y at h
    rw [mul_assoc,div_mul_cancel₀ _ Yp.ne'] at h
    linarith only [h]
  have logX := logF.trans (log_le_log fpos ffar)
  have logarithm : log y=Y := rfl
  have bottom : 4≤X/y^(256:ℝ) := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    apply (log_le_log_iff (by norm_num : (0:ℝ)<4) (div_pos Xp (rpow_pos_of_pos yp _))).mp
    rw [log_div Xp.ne' (rpow_pos_of_pos yp _).ne',log_rpow yp,logarithm]
    linarith only [h,logX,Ybig]
  have floor13 : 13≤⌊X⌋₊ := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)
    have z : (13:ℝ)≤(⌊X⌋₊:ℝ) := (log_le_log_iff (by norm_num) fpos).mp
      (by linarith only [logF,Ybig,h])
    exact_mod_cast z
  have amp : H N≤260*Y := by linarith only [YL,Hpos]
  have enough := sch.2.2.2.2.2.2.1.trans (amp.trans logX)
  have decay : exp (-H N)≤exp (-(966/1000:ℝ)*H N) :=
    exp_le_exp.mpr (by linarith only [Hpos])
  have ground := decay.trans ref
  exact ⟨bottom,floor13,enough,low,hi,ground⟩

end RetimedWideOrdinaryCroppedSizeCm

#print axioms RetimedWideOrdinaryCroppedSizeCm.endpoint
