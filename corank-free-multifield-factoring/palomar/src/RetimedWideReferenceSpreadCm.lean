/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's OriginalMainNearGeometry.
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

public import RetimedWideRadiusSpreadCm
public import Wave3GMainFloorCalibration

@[expose] public section

/-! Compare the exact retimed point references within one tagged
fibre. The comparison is polynomial in the input logarithm. -/
noncomputable section
namespace RetimedWideReferenceSpreadCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint ActualFieldDegree OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale timeTop scaleTop)
open RetimedWideGeometryCm (degreeRate)
open RetimedWideOrdinaryGeometryCm (Window)
open FixedContentBand PhysicalSmoothProjection SmoothRatios PhysicalPointTest
open scoped Topology Classical

set_option maxRecDepth 18000
set_option maxHeartbeats 7200000

private theorem scalar (rh : RiemannHypothesis) :
    ∃v : ℝ,∀(e X x p : ℕ) (B : ℝ),64≤e → 0<X → 0<x →
    let J := log ((X:ℝ)/x)
    RadialReferenceCharge.RangeAt v J B e X x p → beta e X p≤1 → x≤X →
    dens e x p≤exp (4+B)*dens e X p ∧ dens e X p≤exp 4*dens e x p := by
  obtain ⟨v,law⟩ := eventually_atTop.mp ((PhysicalSmoothShift.logRatio rh).and PhysicalSmoothWindow.tolerable)
  refine ⟨max 1 v,?_⟩
  intro e X x p B wide Xp xp J r bU order
  let u := index e X p
  let Y := log (((2^e:ℕ):ℝ))
  let t := u*Y
  have us : 1≤u := (le_max_left _ _).trans r.large
  have law' := law u ((le_max_right _ _).trans r.large)
  have up : 0<u := zero_lt_one.trans_le us
  have yp : 0<Y := up.trans_le r.lower
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr r.positive
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have Xr : 0<(X:ℝ) := Nat.cast_pos.mpr Xp
  have te : t=log ((X:ℝ)/p) := div_mul_cancel₀ _ yp.ne'
  have ex : exp t=(X:ℝ)/p := te ▸ exp_log (div_pos Xr pr)
  have ex' : exp (t-J)=(x:ℝ)/p := by
    rw [exp_sub,ex,show exp J=(X:ℝ)/x from exp_log (div_pos Xr xr)]
    field_simp [pr.ne',xr.ne',Xr.ne']
  have bound := abs_le.mp (law'.1 e J wide r.lower r.upper r.span)
  have exactDens := bound.2
  change log (density (2^e) (exp (t-J))/density (2^e) (exp t))-(1-saddle e t)*J≤8*TiltedPrefix.tolerance u at exactDens
  rw [ex',ex,te] at exactDens
  have ratio : log (dens e x p/dens e X p)≤4+B := by
    change log (dens e x p/dens e X p)-(1-beta e X p)*J≤8*TiltedPrefix.tolerance u at exactDens
    linarith only [exactDens,r.tilt,law'.2]
  have reverseDens := bound.1
  change -(8*TiltedPrefix.tolerance u)≤log (density (2^e) (exp (t-J))/density (2^e) (exp t))-
    (1-saddle e t)*J at reverseDens
  rw [ex',ex,te] at reverseDens
  have J0 : 0≤J := log_nonneg ((one_le_div xr).mpr (Nat.cast_le.mpr order))
  have ratio' : -4≤log (dens e x p/dens e X p) := by
    change _≤log (dens e x p/dens e X p)-(1-beta e X p)*J at reverseDens
    linarith only [reverseDens,mul_nonneg (sub_nonneg.mpr bU) J0,law'.2]
  have big : 1≤(X:ℝ)/p := ex ▸ one_le_exp (mul_nonneg up.le yp.le)
  have small : 1≤(x:ℝ)/p := (one_le_div pr).mpr (Nat.cast_le.mpr r.fits)
  have d : 0<FixedContentBand.dens e X p := div_pos (SmoothRatios.positive (y:=2^e) big) (div_pos Xr pr)
  have d' : 0<FixedContentBand.dens e x p := div_pos (SmoothRatios.positive (y:=2^e) small) (div_pos xr pr)
  have flip : log (dens e X p/dens e x p)≤4 := by
    rw [log_div d.ne' d'.ne']
    rw [log_div d'.ne' d.ne'] at ratio'
    linarith only [ratio']
  exact ⟨(div_le_iff₀ d).mp ((log_le_iff_le_exp (div_pos d' d)).mp ratio),
    (div_le_iff₀ d').mp ((log_le_iff_le_exp (div_pos d d')).mp flip)⟩


theorem actual (rh : RiemannHypothesis) {β W Yc dc K : ℝ}
    (lo : 95/100≤β) (hi : β≤24/25) (geom : Window β W Yc)
    (cutDegree : 0<dc) (cap : 0≤K) :
    ∀ᶠ N : ℕ in atTop, ∀ q p y Q r : ℕ,
      let d := degreeRate β
      let M := height d N
      let V := alphabet d W N
      let e := bits dc Yc N
      0<q → 0<p → log (q:ℝ)≤K*H N → Q∈fieldPrimes M → r∈offsets M →
      ∀ s : ZMod q, ∀ v∈AuxiliaryTaggedPoints.points q p y M V Q r s,
      ∀ w∈AuxiliaryTaggedPoints.points q p y M V Q r s,
      let X := fun u => AuxiliaryPointDensity.radius d N q Q r u
      let h := fun u => (FifthSourceUnit.step Q r u).natAbs
      let a := fun u => ref (.ordinary (e:=e)) ⌊X u⌋₊ (h u)
      a v≤exp (68*L N)*a w := by
  obtain ⟨T,compare⟩ := scalar rh
  filter_upwards [RetimedWideOrdinarySiteCm.point rh lo hi geom cutDegree cap,
    RetimedWideRadiusSpreadCm.actual rh lo hi geom cutDegree cap,
    RetimedWideOrdinaryCroppedSizeCm.endpoint,Wave3GMainFloorCalibration.radialFromIndices 1 T zero_le_one,
    saddleScale 20 1 (by norm_num),Ltop.eventually_ge_atTop 1,
    timeTop.eventually_gt_atTop 0,scaleTop.eventually_gt_atTop 0] with
    N sites spread size radial saddle L1 Hpos root0
  intro q p y Q r d M V e qp pp qcap hQ hr s v hv w hw X h a
  let S := AuxiliaryTaggedPoints.points q p y M V Q r s
  let Y := levelY e
  let y0 := ((2^e:ℕ):ℝ)
  have y1 : (1:ℝ)≤y0 := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have yp := zero_lt_one.trans_le y1
  have boundsAt (u : ℕ×ℕ) (hu : u∈S) :=
    sites q p y Q r qp pp qcap hQ hr s u hu
  have ordered (u : ℕ×ℕ) (hu : u∈S) (z : ℕ×ℕ) (hz : z∈S) (uz : X u≤X z) :
      a u≤exp (68*L N)*a z ∧ a z≤exp (68*L N)*a u := by
    obtain ⟨_,_,up,YL,YU,base,_,_,_,_,axis⟩ := boundsAt u hu
    obtain ⟨_,_,zp,_,_,base',_,_,_,_,axis'⟩ := boundsAt z hz
    have high (Z : ℝ) (Zp : 0<Z) (h : 4≤Z/y0^(256:ℝ)) : 2≤Z := by
      have l := h.trans (div_le_self Zp.le (one_le_rpow y1 (by norm_num : (0:ℝ)≤256)))
      linarith only [l]
    have u2 := high (X u) up base
    have z2 := high (X z) zp base'
    obtain ⟨_,u13,_,_,_,_⟩ := size e (h u) (X u) YL u2 axis
    obtain ⟨_,z13,_,indexL,indexU,_⟩ := size e (h z) (X z) YL z2 axis'
    have um : 0<⌊X u⌋₊ := (by decide : 0<13).trans_le u13
    have zm : 0<⌊X z⌋₊ := (by decide : 0<13).trans_le z13
    have o : ⌊X u⌋₊≤⌊X z⌋₊ := Nat.floor_mono uz
    have half : X u/2≤(⌊X u⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one (X u),u2]
    have crop : X z/(2*y0^ (1:ℝ))≤(⌊X u⌋₊:ℝ) := by
      have span := spread q p y Q r qp pp qcap hQ hr s z hz u hu
      change X z/y0≤X u at span
      rw [rpow_one,mul_comm (2:ℝ),←div_div]
      exact (div_le_div_of_nonneg_right span (by norm_num)).trans half
    have ref := radial e ⌊X u⌋₊ 1 (X z) zp um (by decide) um YL YU indexL indexU crop
      ((Nat.floor_le up.le).trans uz)
    let j := FixedContentBand.index e ⌊X z⌋₊ 1
    have jp : 0<j := by
      change rootScale N≤10*j at indexL
      linarith only [indexL,root0]
    have Ypos : 0<Y := (mul_pos (by norm_num : (0:ℝ)<47/50) Hpos).trans_le YL
    have w0 : 0≤workScale N := mul_nonneg root0.le Hpos.le
    obtain ⟨bits,_,_,_,_,betaU,_⟩ := saddle e j
      (by change rootScale N≤20*j; linarith only [indexL,jp])
      (by change j≤20*rootScale N; linarith only [indexU,root0.le])
      (by change H N≤20*Y; linarith only [YL,Ypos])
      (YU.trans (le_mul_of_one_le_left w0 (by norm_num)))
    have rewrite : j*Y=log ((⌊X z⌋₊:ℝ)/((1:ℕ):ℝ)) := div_mul_cancel₀ _ Ypos.ne'
    have beta : FixedContentBand.beta e ⌊X z⌋₊ 1≤1 := by
      change SmoothRatios.saddle e (j*Y)≤1 at betaU
      rw [rewrite] at betaU
      exact betaU
    have area := compare e ⌊X z⌋₊ ⌊X u⌋₊ 1 (32*(1+1)*L N) bits zm um ref beta o
    have payment : exp (4+32*(1+1)*L N)≤exp (68*L N) :=
      exp_le_exp.mpr (by linarith only [L1])
    have fixed : exp 4≤exp (68*L N) := exp_le_exp.mpr (by linarith only [L1])
    have z0 : 0≤FixedContentBand.dens e ⌊X z⌋₊ 1 := refNonneg (.ordinary (e:=e)) _ (h z)
    have u0 : 0≤FixedContentBand.dens e ⌊X u⌋₊ 1 := refNonneg (.ordinary (e:=e)) _ (h u)
    exact ⟨area.1.trans (mul_le_mul_of_nonneg_right payment z0),
      area.2.trans (mul_le_mul_of_nonneg_right fixed u0)⟩
  rcases le_total (X v) (X w) with vw|wv
  · exact (ordered v hv w hw vw).1
  · exact (ordered w hw v hv wv).2

end RetimedWideReferenceSpreadCm

#print axioms RetimedWideReferenceSpreadCm.actual
