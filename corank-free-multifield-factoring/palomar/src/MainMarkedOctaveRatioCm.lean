/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctaveReferenceCm
public import MainNativeBandCalibration
public import Batteries.Tactic.OpenPrivate
import all MainNativeBandCalibration

@[expose] public section

/-! Compare a child-divided octave component with the ordinary
parent reference at a second prime in the same band. -/
noncomputable section
namespace MainMarkedOctaveRatioCm

open Filter Real IntegerInputScales
open OriginalUniformSignedScales OriginalMainCalibration
open PhysicalPointTest (refNonneg)
open Wave3GMainRetimedIdealPair (AxisBounds)
open FifthOwnRationalPopulation (workScale)
open private floorReference densityIncrease from MainNativeBandCalibration
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 6700000

theorem compare (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop, ∀ e e' q p l : ℕ, ∀ X : ℝ,
      64≤e' → 4≤q → q≤2^e' → 2≤p → p≤2^e → 2≤l → l≤2^e → p≤2*l → l≤2*p →
      (2:ℝ)*q*l≤X → (24/25:ℝ)*H N≤levelY e' → levelY e'≤workScale N → AxisBounds N e e' X →
      FixedContentBand.dens e' ⌊X/(q:ℝ)⌋₊ p≤(D N)^(130:ℝ)*FixedContentBand.dens e' ⌊X/(l:ℝ)⌋₊ 1 := by
  obtain ⟨v,radial⟩ := RadialReferenceCharge.scalar rh
  filter_upwards [radialFromIndices 1 v (by norm_num),geometry,Dtop.eventually_ge_atTop (max 4 (exp 4))]
    with N scales geo large
  intro e e' q p l X bits q4 qY p2 pcap l2 lcap pl lp room Ylo Yhi axes
  let xq := X/(q:ℝ)
  let z := ⌊xq⌋₊
  let x := 2*z
  let y := (2^e':ℕ)
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr ((by decide : 0<4).trans_le q4)
  have q2 : (2:ℝ)≤q := Nat.cast_le.mpr ((by decide : 2≤4).trans q4)
  have lp0 : 0<l := (by decide : 0<2).trans_le l2
  have pp0 : 0<p := (by decide : 0<2).trans_le p2
  have lr : 0<(l:ℝ) := Nat.cast_pos.mpr lp0
  have Xp : 0<X := (show (0:ℝ)<2*q*l by positivity).trans_le room
  have xqp : 0<xq := div_pos Xp qp
  have lz : l≤z := Nat.le_floor (by
    change (l:ℝ)≤X/(q:ℝ)
    apply (le_div_iff₀ qp).mpr
    nlinarith only [room,mul_nonneg qp.le lr.le])
  have z2 : 2≤z := l2.trans lz
  have z0 : 0<z := (by decide : 0<2).trans_le z2
  have x0 : 0<x := Nat.mul_pos (by decide) z0
  have xL : X/(2*(y:ℝ)^(1:ℝ))≤(x:ℝ) := by
    rw [rpow_one]
    have first : X/(2*(y:ℝ))≤xq :=
      div_le_div_of_nonneg_left Xp.le qp (by have h : (q:ℝ)≤y := Nat.cast_le.mpr qY; linarith only [h,qp.le])
    apply first.trans
    have edge := Nat.lt_floor_add_one xq
    have z2' : (2:ℝ)≤z := Nat.cast_le.mpr z2
    change xq<(z:ℝ)+1 at edge
    simp only [x,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [edge,z2']
  have xU : (x:ℝ)≤X := by
    have zle : (z:ℝ)≤xq := Nat.floor_le xqp.le
    have a : 2*xq≤X := by
      dsimp only [xq]
      rw [←mul_div_assoc]
      apply (div_le_iff₀ qp).mpr
      simpa only [mul_comm X (q:ℝ)] using mul_le_mul_of_nonneg_right q2 Xp.le
    simp only [x,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [zle,a]
  have xOuter := axes.outer l lp0 lcap
  have atRadius := scales e' x l X Xp x0 lp0 (lz.trans (Nat.le_mul_of_pos_left _ (by decide)))
    Ylo Yhi xOuter.1 xOuter.2 xL xU
  have Xfloor : 0<⌊X⌋₊ := x0.trans_le (Nat.le_floor xU)
  have shifted := radial e' ⌊X⌋₊ x l (32*((1:ℝ)+1)*L N) bits Xfloor x0 atRadius
  have zoom : FixedContentBand.dens e' z p≤4*FixedContentBand.dens e' x l := by
    have pp : 0<(p:ℝ) := Nat.cast_pos.mpr pp0
    have pL : (p:ℝ)≤2*l := by exact_mod_cast pl
    have lP : (l:ℝ)≤2*p := by exact_mod_cast lp
    have zz : 0≤(z:ℝ) := Nat.cast_nonneg _
    apply densityIncrease _ _ _ _ _ _ pp0 lp0 z0 x0
    · simp only [x,Nat.cast_mul,Nat.cast_ofNat]
      apply (div_le_div_iff₀ pp lr).mpr
      nlinarith only [mul_le_mul_of_nonneg_right lP zz]
    · simp only [x,Nat.cast_mul,Nat.cast_ofNat]
      rw [←mul_div_assoc]
      apply (div_le_div_iff₀ lr pp).mpr
      nlinarith only [mul_le_mul_of_nonneg_right pL zz]
  have lfloor : 0<⌊X/(l:ℝ)⌋₊ := (by decide : 0<1).trans_le (Nat.le_floor (by
    apply (le_div_iff₀ lr).mpr
    have h := mul_le_mul_of_nonneg_right q2 lr.le
    rw [Nat.cast_one,one_mul]
    exact (show (l:ℝ)≤2*l by linarith only [lr.le]).trans <|
      h.trans <| (show (q:ℝ)*l≤2*(q:ℝ)*l by nlinarith only [mul_nonneg qp.le lr.le]).trans room))
  have centered := floorReference e' l X lfloor
  have expPrice : 4*exp (4+32*((1:ℝ)+1)*L N)≤(D N)^(130:ℝ) := by
    have d4 : 4≤D N := (le_max_left _ _).trans large
    have d0 := zero_lt_one.trans_le geo.1
    have dlog := log_le_log (exp_pos 4) ((le_max_right _ _).trans large)
    rw [log_exp] at dlog
    have LL : L N≤2*log (D N) := by
      change log (2*D N)≤2*log (D N)
      rw [log_mul (by norm_num) d0.ne']
      linarith only [log_le_log (by norm_num : (0:ℝ)<2) ((by norm_num : (2:ℝ)≤4).trans d4)]
    conv_lhs => arg 1; rw [←exp_log (by norm_num : (0:ℝ)<4)]
    rw [←exp_add,rpow_def_of_pos d0,exp_le_exp]
    linarith only [dlog,LL,log_le_log (by norm_num : (0:ℝ)<4) d4]
  have source0 : 0≤FixedContentBand.dens e' ⌊X/(l:ℝ)⌋₊ 1 := refNonneg .ordinary _ 0
  calc
    _ ≤ 4*FixedContentBand.dens e' x l := zoom
    _ ≤ 4*(exp (4+32*((1:ℝ)+1)*L N)*FixedContentBand.dens e' ⌊X⌋₊ l) :=
      mul_le_mul_of_nonneg_left shifted (by norm_num)
    _ ≤ (4*exp (4+32*((1:ℝ)+1)*L N))*FixedContentBand.dens e' ⌊X/(l:ℝ)⌋₊ 1 := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left centered (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right expPrice source0

end MainMarkedOctaveRatioCm

#print axioms MainMarkedOctaveRatioCm.compare
