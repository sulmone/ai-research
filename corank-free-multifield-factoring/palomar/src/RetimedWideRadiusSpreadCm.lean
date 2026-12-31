/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideOrdinarySiteCm

@[expose] public section

/-! On a fixed tagged fibre the common normalization factors cancel
from the logarithmic spread of the two actual scalar radii. -/
noncomputable section
namespace RetimedWideRadiusSpreadCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint ActualFieldDegree OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale scaleTop)
open RetimedWideGeometryCm (degreeRate)
open RetimedWideOrdinaryGeometryCm (Window)
open scoped Topology Classical

set_option maxRecDepth 19000
set_option maxHeartbeats 6900000

private theorem site {d W : ℝ} {N q h b : ℕ} {t : ℝ}
    (np : 0<N) (qp : 0<q) (hp : 0<h)
    (hL : (height d N:ℝ)*(alphabet d W N:ℝ)/8≤h)
    (hU : (h:ℝ)≤(height d N:ℝ)*alphabet d W N)
    (bL : (alphabet d W N:ℝ)/2≤b) (bU : b≤alphabet d W N)
    (t0 : 0≤t) (t1 : t≤1) :
    let M := height d N
    let V := alphabet d W N
    let m := degree d N
    let Z := 8*(N.size:ℝ)^11*(noise N:ℝ)/(q:ℝ)
    let C := log Z+log (M:ℝ)+(m:ℝ)*log (V:ℝ)
    C-(3+(m:ℝ))≤log (outer d N q h b t) ∧ log (outer d N q h b t)≤C+(m:ℝ) := by
  intro M V m Z C
  have hpos : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have Vpos : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have Mpos : 0<(M:ℝ) := by
    have h := hpos.trans_le hU
    exact lt_of_not_ge (fun z => (not_le.mpr h) (mul_nonpos_of_nonpos_of_nonneg z Vpos.le))
  have bpos := (half_pos Vpos).trans_le bL
  have mpos : 0 < m := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  have m1 : (1:ℝ)≤ m := Nat.one_le_cast.mpr mpos
  have Zpos : 0<Z := div_pos (mul_pos (mul_pos (by norm_num)
    (pow_pos (Nat.cast_pos.mpr (Nat.size_pos.mpr np)) _))
    (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))) (Nat.cast_pos.mpr qp)
  let R := ‖EvaluationPlane.row m t‖
  have R1 : 1≤R := FifthHighEndpoint.rowLower mpos t
  have Rpos := zero_lt_one.trans_le R1
  have Rm := FifthHighEndpoint.rowUpper mpos t0 t1
  have lowerR := log_nonneg R1
  have upperR := (log_le_log Rpos Rm).trans (log_le_sub_one_of_pos (zero_lt_one.trans_le m1))
  have lowerH := log_le_log (div_pos (mul_pos Mpos Vpos) (by norm_num : (0:ℝ)<8)) hL
  have upperH := log_le_log hpos hU
  rw [log_div (mul_pos Mpos Vpos).ne' (by norm_num),log_mul Mpos.ne' Vpos.ne'] at lowerH
  rw [log_mul Mpos.ne' Vpos.ne'] at upperH
  have lowerB := log_le_log (half_pos Vpos) bL
  have upperB := log_le_log bpos (Nat.cast_le.mpr bU)
  rw [log_div Vpos.ne' (by norm_num)] at lowerB
  have lowB := mul_le_mul_of_nonneg_left lowerB (sub_nonneg.mpr m1)
  have hiB := mul_le_mul_of_nonneg_left upperB (sub_nonneg.mpr m1)
  have l2 : log 2≤1 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h
  have l8 : log 8≤3 := by
    rw [show (8:ℝ)=2^3 by norm_num,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [l2]
  have paid := mul_le_mul_of_nonneg_left l2 (sub_nonneg.mpr m1)
  have formula : log (outer d N q h b t)=log Z+log (h:ℝ)+((m:ℝ)-1)*log (b:ℝ)+log R := by
    rw [show outer d N q h b t=Z*h*(b:ℝ)^(m-1)*R by unfold outer Z R m; ring]
    rw [log_mul (mul_pos (mul_pos Zpos hpos) (pow_pos bpos _)).ne' Rpos.ne',
      log_mul (mul_pos Zpos hpos).ne' (pow_pos bpos _).ne',log_mul Zpos.ne' hpos.ne',
      log_pow,Nat.cast_sub mpos,Nat.cast_one]
  dsimp only [C]
  rw [formula]
  constructor <;> dsimp only [m,M,V,Z,R] at * <;>
    nlinarith only [lowerH,upperH,lowB,hiB,lowerR,upperR,l8,paid,m1]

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
      let X := AuxiliaryPointDensity.radius d N q Q r v
      let X' := AuxiliaryPointDensity.radius d N q Q r w
      X/(((2^e:ℕ):ℝ))≤X' := by
  let d := degreeRate β
  have dp : 0<d := by unfold d degreeRate; positivity
  have du : d<2 := by unfold d degreeRate; linarith only [hi]
  filter_upwards [RetimedWideOrdinarySiteCm.point rh lo hi geom cutDegree cap,
    (ActualFieldDegree.scale dp).1.eventually (gt_mem_nhds du),
    scaleTop.eventually_ge_atTop 1,lamTop.eventually_ge_atTop 100,
    eventually_gt_atTop (0:ℕ)] with N endpoints degreeBound rootPos lamLarge Npos
  intro q p y Q r d' M V e qp pp qcap hQ hr s v hv w hw X X'
  obtain ⟨_,_,Xp,YL,_,_,_,_,_,_,_⟩ := endpoints q p y Q r qp pp qcap hQ hr s v hv
  obtain ⟨_,_,X'p,_,_,_,_,_,_,_,_⟩ := endpoints q p y Q r qp pp qcap hQ hr s w hw
  have localData (u : ℕ×ℕ) (hu : u ∈ AuxiliaryTaggedPoints.points q p y M V Q r s) :=
    let uu : PointData q (max y p) M V Q r s u := by
      with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hu)
    site (d:=d) (W:=W) Npos qp (Int.natAbs_pos.mpr (stepPositive uu).ne')
      (AuxiliaryOriginalPair.stepLower uu) (by exact_mod_cast stepBound uu)
      (FifthChildPairAtSearch.strip uu).1 (denominatorLe uu.denominator)
      (FifthChildPairAtSearch.strip uu).2.1 ((FifthChildPairAtSearch.strip uu).2.2.trans (by norm_num))
  have high := (localData v hv).2
  have low := (localData w hw).1
  let m := degree d N
  let Z := 8*(N.size:ℝ)^11*(noise N:ℝ)/(q:ℝ)
  let C := log Z+log (M:ℝ)+(m:ℝ)*log (V:ℝ)
  change log X≤C+(m:ℝ) at high
  change C-(3+(m:ℝ))≤log X' at low
  have mBound : (m:ℝ)≤2*rootScale N := ((div_lt_iff₀ (zero_lt_one.trans_le rootPos)).mp degreeBound).le
  have enough : 2*(m:ℝ)+3≤levelY e := by
    have big := mul_le_mul_of_nonneg_left lamLarge (zero_le_one.trans rootPos)
    change (47/50:ℝ)*(rootScale N*lam N)≤levelY e at YL
    linarith only [mBound,big,YL,rootPos]
  have yp : 0<(((2^e:ℕ):ℝ)) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  apply (log_le_log_iff (div_pos Xp yp) X'p).mp
  rw [log_div Xp.ne' yp.ne']
  change log X-levelY e≤log X'
  linarith only [high,low,enough]

end RetimedWideRadiusSpreadCm

#print axioms RetimedWideRadiusSpreadCm.actual
