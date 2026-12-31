/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's OriginalMainProxyCap.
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

public import Wave3GMainRetimedFarPair
public import Wave3GMainFloorCalibration
public import Wave3GMainRetimedAxisBounds
public import OriginalMainProxyCap
import all OriginalMainProxyCap
import all OriginalMainPhysicalVolume

@[expose] public section

noncomputable section
namespace Wave3GMainFloorProxy

open Filter Real IntegerInputScales OriginalMainCalibration OriginalUniformSignedScales
open OriginalUniformCellGeometry PhysicalPointTest SignedPhysicalScore PhysicalGeometricCells
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open Wave3GMainRetimedIdealPair (AxisBounds)
open Wave3GMainRetimedFarPair (score)
open scoped Classical Topology

open private sideRef from OriginalMainPhysicalVolume

set_option maxRecDepth 16000
set_option maxHeartbeats 4300000

/-- The actual one-axis score has Brown's pointwise proxy bound on
its retimed radial crop. The grid does not depend on the partner. -/
theorem cap (rh : RiemannHypothesis) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ (n e e' h : ℕ) (X : ℝ) (o : Mode e e' ω ω0),
    0<h → 0<X → (47/50:ℝ)*H N≤levelY e' → levelY e'≤workScale N →
    4≤X/(((2^e':ℕ):ℝ)^(256:ℝ)) → AxisBounds N e e' X →
    ∀m : ℕ,
    let f := score N n e' h X o.ask m
    let proxy := (test o.ask).read m-f
    |f|≤1 ∧ 0≤proxy ∧ proxy≤2*(h.size:ℝ)*exp (4+32*257*L N)*ref o.ask ⌊X⌋₊ h := by
  obtain ⟨vr,compare⟩ := RadialReferenceCharge.actual rh
  filter_upwards [Wave3GMainFloorCalibration.radialFromIndices 256 vr (by norm_num),saddleScale 20 1 (by norm_num),
    scaleTop.eventually_ge_atTop 2048,timeTop.eventually_ge_atTop 100] with N radial saddle large Hbig
  intro n e e' h X o hp Xp Ylo YU baseWidth bounds m f proxy
  let d := ref o.ask ⌊X⌋₊ h
  let y : ℕ := 2^e'
  let a := rootScale N
  let Y := levelY e'
  let r := exp (-(printedMeshCost N 100 ((n:ℝ)+2)))
  let B' := X/(y:ℝ)^(256:ℝ)
  let J := radialCount X r B'
  have Y1 : 1≤Y := by linarith only [Ylo,Hbig]
  have Yp := zero_lt_one.trans_le Y1
  have r0 : 0<r := exp_pos _
  have y1 : (1:ℝ)≤y := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have yp := zero_lt_one.trans_le y1
  have Bp : 0<B' := div_pos Xp (rpow_pos_of_pos yp _)
  have BX : B'≤X := div_le_self Xp.le (one_le_rpow y1 (by norm_num))
  have base : 4≤B' := baseWidth
  obtain ⟨j,last,next⟩ := PhysicalGeometricCells.stop Bp BX r0
  have next' : level X r (j+1)<B' := by
    rw [PhysicalGeometricCells.edge (X:=X) r0 j] at next
    exact (mul_lt_mul_iff_right₀ (by linarith only [r0] : 0<1+r)).mp next
  have Jj : J=j := radialCountAt Xp.le r0 ⟨last,next'⟩
  have a0 : 0≤a := by linarith only [large]
  have W0 : 0≤workScale N := Yp.le.trans YU
  have YL : H N≤20*levelY e' := by change H N≤20*Y;linarith only [Ylo,Y1]
  have YH : levelY e'≤20*ShortDescent.work N := YU.trans (le_mul_of_one_le_left W0 (by norm_num))
  have body (i : Fin J) :
      let x := node X r (i.val+1)
      0≤correctedRef o.ask h x ∧ correctedRef o.ask h x≤(h.size:ℝ)*exp (4+32*257*L N)*d := by
    intro x
    have leJ : i.val+1≤j := Jj ▸ Nat.succ_le_of_lt i.isLt
    have enough := last.trans (down Xp.le r0 leJ)
    have real0 : 0≤level X r (i.val+1) := Bp.le.trans enough
    have small := Nat.lt_floor_add_one (level X r (i.val+1))
    change level X r (i.val+1)<(x:ℝ)+1 at small
    have near : X/(2*(y:ℝ)^(256:ℝ))≤(x:ℝ) := by
      rw [mul_comm (2:ℝ),←div_div]
      change B'/2≤(x:ℝ)
      linarith only [small,enough,base]
    have far : (x:ℝ)≤X := (Nat.floor_le real0).trans (by
      simpa only [level,pow_zero,div_one] using down Xp.le r0 (Nat.zero_le (i.val+1)))
    have data (p : ℕ) (pj : p∈parents o.ask h) :=
      let pp := o.parentBounds pj
      let site :=  bounds.2 x p pp.1 pp.2 near far
      let outer := bounds.1 p pp.1 pp.2
      And.intro site outer
    have fit (p : ℕ) (pj : p∈parents o.ask h) : 0<FixedContentBand.beta e' x p := by
      let u := FixedContentBand.index e' x p
      have uL := (data p pj).1.2.2.1
      have uH := (data p pj).1.2.2.2.1
      have u0 : 0≤u := by change a≤10*u at uL; linarith only [uL,a0]
      obtain ⟨_,_,_,_,s,_,_⟩ := saddle e' u (by change a≤20*u; linarith only [uL,u0])
        (by change u≤20*a; linarith only [uH,a0]) YL YH
      have id : u*Y=log ((x:ℝ)/p) := div_mul_cancel₀ _ Yp.ne'
      change 3/4≤SmoothRatios.saddle e' (u*Y) at s
      rw [id] at s
      exact (by norm_num : (0:ℝ)<3/4).trans_le s
    have ⟨pos,cap⟩ := UnitReferenceCeiling.reference o.ask h x hp fit
    have good : RadialReferenceCharge.admitted o.ask vr (log ((⌊X⌋₊:ℝ)/x)) (32*257*L N) ⌊X⌋₊ x h := by
      apply sideRef o vr (32*257*L N)
      intro p pj
      have pp := (o.parentBounds pj).1
      have facts := data p pj
      have pLe := facts.1.2.1
      simpa only [show (256:ℝ)+1=257 by norm_num] using
        radial e' x p X Xp (pp.trans_le pLe) pp pLe Ylo YU facts.2.1 facts.2.2 near far
    have bits := (saddle e' a (by change a≤20*a;linarith only [a0])
      (by change a≤20*a;linarith only [a0]) YL YH).1
    have xp : 0<x := Nat.cast_pos.mp ((half_pos Bp).trans_le (by
      rw [show B'/2=X/(2*(y:ℝ)^(256:ℝ)) by dsimp only [B'];rw [div_div,mul_comm _ (2:ℝ)]]
      exact near))
    have X0 : 0<⌊X⌋₊ := xp.trans_le (Nat.le_floor far)
    have s := compare e' ⌊X⌋₊ x h o.ask (32*257*L N) bits X0 xp good
    exact ⟨pos,cap.trans ((mul_le_mul_of_nonneg_left s (Nat.cast_nonneg h.size)).trans_eq (by ring))⟩
  have test := SinglePointResidual.unit o.ask h N J 2 X r (fun i => (body i).1) m
  change |f|≤1 at test
  have bd : 0≤2*(h.size:ℝ)*exp (4+32*257*L N)*d := mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (exp_pos _).le) (refNonneg _ _ _)
  refine ⟨test,?_⟩
  change 0≤(PhysicalPointTest.test o.ask).read m-SinglePointResidual.read o.ask h N J 2 X r m ∧
    (PhysicalPointTest.test o.ask).read m-SinglePointResidual.read o.ask h N J 2 X r m≤_
  unfold SinglePointResidual.read
  split
  · rename_i ex
    let i := Classical.choose ex
    let x := node X r (i.val+1)
    let len := length X r i.val
    let c := correctedRef o.ask h x
    let u := (PhysicalPointTest.test o.ask)
    let z := IntegerPhaseDenominator.z N
    let U := IntegerPhaseDenominator.U N 2
    let g := m.gcd (DeterminantExceptions.modulus z h)
    let p := PhysicalSignedPhase.proxy u x len h z U c g
    change 0≤u.read m-(u.read m-p) ∧ u.read m-(u.read m-p)≤_
    rw [sub_sub_cancel]
    have cap := (body i).2
    exact ⟨PhysicalSignedPhase.proxyNonneg _ _ _ _ _ _ (body i).1 _,
      (min_le_right _ _).trans (by linarith only [cap])⟩
  · rw [sub_self]
    exact ⟨le_rfl,bd⟩


end Wave3GMainFloorProxy

#print axioms Wave3GMainFloorProxy.cap
