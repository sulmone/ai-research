/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideCroppedAxisCm
public import RetimedWideOrdinaryCroppedSizeCm
public import RetimedWidePairAxisCm
public import FifthChildPairAtSearch
import all FifthChildPairAtSearch

@[expose] public section

/-! Deterministic scalar axis data at each tagged retimed wide point. -/
noncomputable section
namespace RetimedWideOrdinarySiteCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open RetimedWideGeometryCm (degreeRate)
open RetimedWideOrdinaryGeometryCm (Window)
open scoped Classical Topology

set_option maxRecDepth 18500
set_option maxHeartbeats 6000000

theorem point (rh : RiemannHypothesis) {B W Yc dc K : ℝ}
    (lo : 95/100≤B) (hi : B≤24/25) (geom : Window B W Yc)
    (cutDegree : 0<dc) (cap : 0≤K) :
    ∀ᶠ N : ℕ in atTop, ∀ q p y Q r : ℕ,
      let δ := degreeRate B
      let M := height δ N
      let V := alphabet δ W N
      let e := bits dc Yc N
      0<q → 0<p → log (q:ℝ)≤K*H N → Q∈fieldPrimes M → r∈offsets M →
      ∀ s : ZMod q, ∀ v∈AuxiliaryTaggedPoints.points q p y M V Q r s,
      let X := AuxiliaryPointDensity.radius δ N q Q r v
      let h := (FifthSourceUnit.step Q r v).natAbs
      0<h ∧ h≤N ∧ 0<X ∧ (47/50:ℝ)*H N≤levelY e ∧ levelY e≤workScale N ∧
      4≤X/(((2^e:ℕ):ℝ)^(256:ℝ)) ∧ (L N)^16≤log X ∧
      exp (-H N)≤PhysicalPointTest.ref (.ordinary (e:=e)) ⌊X⌋₊ h ∧
      (workScale N+rootScale N*levelY e)/10≤15*log X-33*log (h:ℝ) ∧
      workScale N/150≤log X-log (h:ℝ) ∧ Wave3GMainRetimedIdealPair.AxisBounds N 0 e X := by
  filter_upwards [RetimedWideCroppedAxisCm.at_site rh lo hi geom cutDegree cap,
    RetimedWideOrdinaryCroppedSizeCm.endpoint,RetimedWidePairAxisCm.axis lo geom cutDegree (K:=K),
    scaleTop.eventually_ge_atTop 0,timeTop.eventually_ge_atTop 0] with N axis size pay root0 H0
  intro q p y Q r δ M V e qp pp qcap hQ hr s v hv X h
  let Y := levelY e
  have vv : PointData q (max y p) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hv)
  obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip vv
  have bU : v.2≤V := denominatorLe vv.denominator
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive vv).ne'
  have hL := AuxiliaryOriginalPair.stepLower vv
  have hU : (h:ℝ)≤(M:ℝ)*V := by exact_mod_cast stepBound vv
  have tU : (v.1:ℝ)/v.2≤1 := t1.trans (by norm_num)
  obtain ⟨loY,hiY,hN,Xtwo,_,bounds⟩ := axis q h v.2 ((v.1:ℝ)/v.2) qp hp hL hU bL bU t0 tU qcap
  obtain ⟨base,_,length,_,_,density⟩ := size e h X loY Xtwo bounds
  have V1 : (1:ℝ)≤V := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have one : (1:ℝ)≤8*(V:ℝ)^2 := by
    have t := one_le_pow₀ (n:=2) V1
    linarith only [t]
  have pcap : log ((1:ℕ):ℝ)≤K*H N := by rw [Nat.cast_one, log_one]; exact mul_nonneg cap H0
  have spectral := pay q h v.2 1 ((v.1:ℝ)/v.2) 1 qp hp (by decide) zero_lt_one hL hU bL bU t0 tU qcap pcap one
  simp only [Nat.cast_one,mul_one,log_one,mul_zero,sub_zero] at spectral
  change (workScale N+rootScale N*Y)/10≤15*log X-33*log (h:ℝ) at spectral
  have Y0 : 0≤Y := (mul_nonneg (by norm_num) H0).trans loY
  have lh := log_nonneg (Nat.one_le_cast.mpr hp)
  have spread : workScale N/150≤log X-log (h:ℝ) := by
    have reserve := mul_nonneg root0 Y0
    linarith only [spectral,reserve,lh]
  exact ⟨hp,hN,zero_lt_two.trans_le Xtwo,loY,hiY,base,length,density,spectral,spread,bounds⟩

end RetimedWideOrdinarySiteCm

#print axioms RetimedWideOrdinarySiteCm.point
