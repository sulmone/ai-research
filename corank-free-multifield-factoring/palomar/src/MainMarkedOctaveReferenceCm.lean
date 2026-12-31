/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedCroppedAxisCm

@[expose] public section

/-! A complete Main parent band has a positive scalar reference at
the actual marked cofactor axis, including the fast levels. -/
noncomputable section
namespace MainMarkedOctaveReferenceCm

open Filter Real Finset IntegerInputScales
open FifthOwnRationalPopulation (workScale)
open FifthHighBoxes (E)
open PhysicalPointTest OriginalMainCalibration OriginalUniformSignedScales
open Wave3GMainRetimedIdealPair (AxisBounds)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 26500
set_option maxHeartbeats 5900000

theorem lower (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ e e' P h : ℕ,∀ X : ℝ,
      2≤X → 0<h → h≤N → (24/25:ℝ)*H N≤levelY e' → E e≤workScale N →
      AxisBounds N e e' X → ∀ lo : 2^e'≤P,∀ hi : 2*P≤2^e,
      let o : Mode e e' 1 (by norm_num) := .octave P (fun _=>1) lo hi (fun _ _=>⟨le_rfl,le_rfl⟩)
      exp (-H N)≤ref o.ask ⌊X⌋₊ h := by
  filter_upwards [bandReference rh grh 2 1 (966/1000) (34/1000) (by norm_num) zero_lt_one (by norm_num),
    FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N band H0
  intro e e' P h X X2 hp hN Ylo Ehi axis lo hi o
  have yp : 1≤((2^e':ℕ):ℝ) := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have near : X/(2*(((2^e':ℕ):ℝ)^(256:ℝ)))≤(⌊X⌋₊:ℝ) := by
    have power := one_le_rpow yp (by norm_num : (0:ℝ)≤256)
    apply (div_le_div_of_nonneg_left (zero_le_two.trans X2) (by norm_num : (0:ℝ)<2)
      (by linarith only [power])).trans
    linarith only [Nat.lt_floor_add_one X,X2]
  have each (p : ℕ) (hp : p∈CompleteBandMoment.allowed P h) :
      exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens e' ⌊X⌋₊ p := by
    have pg := mem_filter.mp (mem_filter.mp hp).1
    exact (axis.cropped ⌊X⌋₊ p pg.2.pos ((mem_Ioc.mp pg.1).2.trans hi) near
      (Nat.floor_le (zero_le_two.trans X2))).2.2.2.2
  have d := (log_le_log (Nat.cast_pos.mpr (Nat.mul_pos (by decide) ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo)))
    (Nat.cast_le.mpr hi)).trans ((show log ((2^e:ℕ):ℝ)≤E e by simp [E,log_pow]).trans Ehi)
  have level : H N≤2*levelY e' := by linarith only [Ylo,H0.le]
  have top : log ((2*P:ℕ):ℝ)≤2*ShortDescent.work N := by
    change log ((2*P:ℕ):ℝ)≤2*workScale N
    have W0 := (show 0≤E e by unfold E; positivity).trans Ehi
    linarith only [d,W0]
  have result := band e' ⌊X⌋₊ h P (fun _ => 1) lo (fun _ _ => ⟨le_rfl,le_rfl⟩) hp hN level top
    (by simpa only [neg_mul] using each)
  rw [show (966/1000:ℝ)+34/1000=1 by norm_num,one_mul] at result
  exact result

end MainMarkedOctaveReferenceCm

#print axioms MainMarkedOctaveReferenceCm.lower
