/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's RadialReferenceCharge.
Copyright (c) 2026 Adam Brown.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Wave3GSignedParameters

@[expose] public section

noncomputable section
namespace Wave3GProjectedReferenceRatio

open Real Filter Finset IntegerInputScales OriginalUniformSignedScales FixedContentBand
open FifthOwnRationalPopulation (rootScale workScale)
open scoped Classical Topology
set_option maxHeartbeats 1700000

/-- A comparison of the actual densities, in both directions, when
all projected endpoint logarithms lie in the same fixed H envelope. -/
theorem compare (rh : RiemannHypothesis) (K : ℝ) (K0 : 0≤K) :
    ∀ᶠ N : ℕ in atTop,∀(e x X : ℕ) (center : ℝ),
    64≤e → 0<x → 0<X → x≤X →
    (1/2:ℝ)*H N≤levelY e → levelY e≤workScale N →
    rootScale N≤10*index e X 1 → index e X 1≤3*rootScale N →
    |log (x:ℝ)-center|≤K*H N → |log (X:ℝ)-center|≤K*H N →
    let E := exp (4+32*(4*K+1)*L N)
    FixedContentBand.dens e x 1≤E*FixedContentBand.dens e X 1 ∧ FixedContentBand.dens e X 1≤E*FixedContentBand.dens e x 1 := by
  obtain ⟨v,law⟩ := eventually_atTop.mp ((PhysicalSmoothShift.logRatio rh).and PhysicalSmoothWindow.tolerable)
  let C := 4*K
  have C0 : 0≤C := mul_nonneg (by norm_num) K0
  filter_upwards [Wave3GSignedParameters.radialFromIndices C (max 1 v) C0,geometry] with N radial geo
  intro e x X center wide xp Xp xX Ylow Yhigh ud uU hx hX E
  let u := index e X 1
  let Y := levelY e
  let t := u*Y
  let J := log ((X:ℝ)/x)
  let y := ((2^e:ℕ):ℝ)
  let W := 32*(C+1)*L N
  have yp : 0<y := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have Xr : 0<(X:ℝ) := Nat.cast_pos.mpr Xp
  have J0 : 0≤J := log_nonneg ((one_le_div xr).mpr (Nat.cast_le.mpr xX))
  have Jcap : J≤C*Y := by
    dsimp only [J,C]
    rw [log_div Xr.ne' xr.ne']
    have v := mul_le_mul_of_nonneg_left Ylow (show 0≤4*K by positivity)
    linarith only [(abs_le.mp hx).1,(abs_le.mp hX).2,v]
  have lower : (X:ℝ)/(2*y^C)≤x := by
    have yC := rpow_pos_of_pos yp C
    apply (div_le_iff₀ (mul_pos (by norm_num) yC)).mpr
    apply (log_le_log_iff Xr (mul_pos xr (mul_pos (by norm_num) yC))).mp
    rw [log_mul xr.ne' (mul_pos (by norm_num) yC).ne', log_mul (by norm_num) yC.ne',log_rpow yp]
    have cap : log (X:ℝ)-log x≤C*Y := by simpa only [J,log_div Xr.ne' xr.ne'] using Jcap
    have z := log_nonneg (show (1:ℝ)≤2 by norm_num)
    change log (X:ℝ)≤log x+(log 2+C*Y)
    linarith only [cap,z]
  have r := radial e x 1 (X:ℝ) Xr xp (by decide) xp Ylow Yhigh
    (by simpa only [Nat.floor_natCast] using ud) (by simpa only [Nat.floor_natCast] using uU)
    lower (Nat.cast_le.mpr xX)
  rw [Nat.floor_natCast] at r
  have u1 : 1≤u := (le_max_left _ _).trans r.large
  have law' := law u ((le_max_right _ _).trans r.large)
  have Yp : 0<Y := (zero_lt_one.trans_le u1).trans_le r.lower
  have shift := law'.1 e J wide r.lower r.upper r.span
  have te : t=log (X:ℝ) := by
    change log ((X:ℝ)/(1:ℕ))/Y*Y=log X
    rw [Nat.cast_one,div_one,div_mul_cancel₀ _ Yp.ne']
  have ex : exp t=X := te ▸ exp_log Xr
  have ex' : exp (t-J)=x := by
    rw [exp_sub,ex,show exp J=(X:ℝ)/x from exp_log (div_pos Xr xr)]
    field_simp [Xr.ne',xr.ne']
  have tilt : 0≤(1-beta e X 1)*J := by
    apply mul_nonneg _ J0
    unfold beta
    simp only [Nat.cast_one,div_one]
    unfold SmoothRatios.saddle
    split
    · rename_i ht
      exact sub_nonneg.mpr (Classical.choose_spec ht).1.2
    · simp
  have d : 0<FixedContentBand.dens e X 1 := by
    simp only [FixedContentBand.dens,PhysicalSmoothProjection.density,Nat.cast_one,div_one]
    exact div_pos (SmoothRatios.positive (y:=2^e) (Nat.one_le_cast.mpr Xp)) Xr
  have d' : 0<FixedContentBand.dens e x 1 := by
    simp only [FixedContentBand.dens,PhysicalSmoothProjection.density,Nat.cast_one,div_one]
    exact div_pos (SmoothRatios.positive (y:=2^e) (Nat.one_le_cast.mpr xp)) xr
  change |log (PhysicalSmoothProjection.density (2^e) (exp (t-J))/
    PhysicalSmoothProjection.density (2^e) (exp t))-(1-SmoothRatios.saddle e t)*J|≤
      8*TiltedPrefix.tolerance u at shift
  rw [ex',ex,te] at shift
  have ratio : |log (FixedContentBand.dens e x 1/FixedContentBand.dens e X 1)-(1-beta e X 1)*J|≤8*TiltedPrefix.tolerance u := by
    simpa only [FixedContentBand.dens,beta,Nat.cast_one,div_one] using shift
  have high : log (FixedContentBand.dens e x 1/FixedContentBand.dens e X 1)≤4+W :=
    by linarith only [(abs_le.mp ratio).2,law'.2,r.tilt]
  have low : -4≤log (FixedContentBand.dens e x 1/FixedContentBand.dens e X 1) := by linarith only [(abs_le.mp ratio).1,law'.2,tilt]
  have upper := (div_le_iff₀ d).mp ((log_le_iff_le_exp (div_pos d' d)).mp high)
  have W0 : 0≤W := mul_nonneg (by dsimp only [W,C];linarith only [K0]) (by
    linarith only [geo.2.1,geo.2.2.1])
  have invhigh : log (FixedContentBand.dens e X 1/FixedContentBand.dens e x 1)≤4+W := by
    rw [log_div d.ne' d'.ne']
    rw [log_div d'.ne' d.ne'] at low
    linarith only [low,W0]
  exact ⟨upper,(div_le_iff₀ d').mp ((log_le_iff_le_exp (div_pos d d')).mp invhigh)⟩

theorem unit (e X : ℕ) (Xp : 0<X) : FixedContentBand.dens e X 1≤1 := by
  simp only [FixedContentBand.dens,PhysicalSmoothProjection.density,Nat.cast_one,div_one,SmoothRatios.Ψ,Nat.floor_natCast]
  apply (div_le_one (Nat.cast_pos.mpr Xp)).mpr
  have sub : Nat.smoothNumbersUpTo X (2^e+1)⊆Icc 1 X := by
    intro i hi
    obtain ⟨b,small⟩ := Nat.mem_smoothNumbersUpTo.mp hi
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers small),b⟩
  have cap := card_le_card sub
  rw [Nat.card_Icc] at cap
  exact_mod_cast (cap.trans_eq (by omega))

/-- The actual reference ratio is a fixed polynomial in D at the
input scale, including either order of the two projected endpoints. -/
theorem polynomial (rh : RiemannHypothesis) (K : ℝ) (K0 : 0≤K) :
    ∀ᶠ N : ℕ in atTop,∀(e x X : ℕ) (center : ℝ),
    64≤e → 0<x → 0<X →
    (1/2:ℝ)*H N≤levelY e → levelY e≤workScale N →
    rootScale N≤10*index e x 1 → index e x 1≤3*rootScale N →
    rootScale N≤10*index e X 1 → index e X 1≤3*rootScale N →
    |log (x:ℝ)-center|≤K*H N → |log (X:ℝ)-center|≤K*H N →
    FixedContentBand.dens e x 1≤(D N)^(1+64*(4*K+1))*FixedContentBand.dens e X 1 := by
  filter_upwards [compare rh K K0,geometry,Dtop.eventually_ge_atTop (exp 4)] with
    N ratio geo big
  intro e x X center wide xp Xp Ylow Yhigh xL xH XL XH hx hX
  have Dp := zero_lt_one.trans_le geo.1
  have lg : 4≤log (D N) := (log_exp 4).symm.le.trans (log_le_log (exp_pos _) big)
  have D2 : 2≤D N := (show (2:ℝ)≤exp 4 by linarith only [add_one_le_exp 4]).trans big
  have LL : L N≤2*log (D N) := by
    change log (2*D N)≤_
    rw [log_mul (by norm_num) Dp.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) D2]
  have c : exp (4+32*(4*K+1)*L N)≤(D N)^(1+64*(4*K+1)) := by
    rw [rpow_def_of_pos Dp,exp_le_exp]
    have h := mul_le_mul_of_nonneg_left LL (show 0≤32*(4*K+1) by positivity)
    linarith only [h,lg]
  have d0 : 0≤FixedContentBand.dens e X 1 := PhysicalPointTest.refNonneg (.ordinary (e:=e)) X 1
  have t : FixedContentBand.dens e x 1≤exp (4+32*(4*K+1)*L N)*FixedContentBand.dens e X 1 := by
    rcases le_total x X with h|h
    · exact (ratio e x X center wide xp Xp h Ylow Yhigh XL XH hx hX).1
    · exact (ratio e X x center wide Xp xp h Ylow Yhigh xL xH hX hx).2
  exact t.trans (mul_le_mul_of_nonneg_right c d0)

end Wave3GProjectedReferenceRatio

#print axioms Wave3GProjectedReferenceRatio.compare
#print axioms Wave3GProjectedReferenceRatio.polynomial
