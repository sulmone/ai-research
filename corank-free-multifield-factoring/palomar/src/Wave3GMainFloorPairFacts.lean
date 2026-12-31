/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedPairAt
public import Wave3GMainFloorPairRoom
public import Wave3GMainRetimedNearPair
public import Wave3GMainRetimedNearTape
public import Wave3GMainRetimedOwnFarPair

@[expose] public section

noncomputable section
namespace Wave3GMainFloorPairFacts

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthWindowCase
open FifthIncoming FifthIncomingPublic FifthChildAlgebra
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open OriginalMainCalibration OriginalUniformSignedScales PhysicalPointTest
open Wave3GMainRetimedPairKernel (MarkedPlane)
open Wave3GPrivateTenMainInputs (base degree width top)
open Wave3GMainRetimedSite (radius siteOf)
open Wave3GMainRetimedIdealPair (AxisBounds)
open MainRoutedSchedule (levelBits)
open Wave3GMainRoute10 (route10)
open scoped Classical Topology

set_option maxRecDepth 18000
set_option maxHeartbeats 9400000

/-- Literal paired axes on the last Main level, at the exact
retimed floor and the fixed physical search width. -/
theorem facts (rh : RiemannHypothesis) {B : ℚ} {w K : ℝ}
    (blo : TenScreenSchedule.A_10≤(B:ℝ)) (bhi : (B:ℝ)≤24/25)
    (wlo : (B:ℝ)+9/1000≤w) (whi : w≤(B:ℝ)+13/1000) (K0 : 0≤K)
    (V : ℕ→ℕ) (vscale : Tendsto (fun N=>log (V N:ℝ)/H N) atTop (𝓝 w)) :
    ∀ᶠ N : ℕ in atTop,∀ {n q y Q r : ℕ},n+2=degree N → 0<q → log (q:ℝ)≤K*H N →
    let M := Wave3GPrivateTenMainInputs.fieldHeight N
    let e := base N B
    let Y₀ := levelY e
    Q∈fieldPrimes M → r∈offsets M →
    ∀ {b : Polynomial (ZMod 2)} (family : BaseFamily N n M b) {s : ZMod q} {v w : ℕ×ℕ}
      (_pv : PointData q y M (V N) Q r s v) (_pw : PointData q y M (V N) Q r s w)
      (P : MarkedPlane N B (q:=q) (Q:=Q) (r:=r) (V N) (family.form Q r) v w),
    let x := X P.geom n P.root P.input (PhysicalPairOmission.zeroTag P.geom n P.root)
    let y := Y P.geom n P.root P.input (PhysicalPairOmission.zeroTag P.geom n P.root)
    let A := 8*(N.size:ℝ)^11*x.width
    let A' := 8*(N.size:ℝ)^11*y.width
    let h := P.input.h.natAbs
    let h' := P.input.h'.natAbs
    let k := P.root.k.natAbs
    let τ := sinAngle P.geom n
    let o : Mode e e 1 zero_lt_one := .ordinary
    let d := ref o.ask ⌊A⌋₊ h
    let d' := ref o.ask ⌊A'⌋₊ h'
    (47/50:ℝ)*H N≤Y₀ ∧ Y₀≤workScale N ∧
    (∀ p : ℕ,0<p → p≤2^e → log (p:ℝ)≤7*Y₀) ∧
    |(P.geom.a:ℝ)/P.geom.b|≤11/12 ∧ |(P.geom.A:ℝ)/P.geom.B|≤11/12 ∧
    |x.center|≤A/2 ∧ |y.center|≤A'/2 ∧
    h≤N ∧ h'≤N ∧ k≤N ∧ log ((k:ℝ)/τ)≤10*Y₀ ∧
    13≤⌊A⌋₊ ∧ 13≤⌊A'⌋₊ ∧ AxisBounds N e e A ∧ AxisBounds N e e A' ∧
    (workScale N+rootScale N*Y₀)/10≤15*log A-33*log (((h*k:ℕ):ℝ)/τ) ∧
    (workScale N+rootScale N*Y₀)/10≤15*log A'-33*log (((h'*k:ℕ):ℝ)/τ) ∧
    exp (-H N)≤d ∧ exp (-H N)≤d' := by
  have bp : (0:ℝ)<B := (by norm_num [TenScreenSchedule.A_10] : 0<TenScreenSchedule.A_10).trans_le blo
  have wcap : w<1 := by linarith only [whi,bhi]
  filter_upwards [Wave3GMainFloorAxes.axes rh blo bhi wlo whi K0 V vscale,
    Wave3GMainFloorPairRoom.room V wcap vscale,Wave3GMainRetimedCenter.centered bp,
    workTop.eventually_ge_atTop 1,timeTop.eventually_gt_atTop 0,geometry]
    with N axis pair center work Hpos geo
  intro n q y Q r deg qp qlog M e Y₀ hQ hr b family s v w pv pw P x z A A' h h' k τ o d d'
  obtain ⟨xc,zc,he,he',xe,ze⟩ := Wave3GMainRetimedCenter.pair (family.form Q r) P
  change x.center=_ at xc
  change z.center=_ at zc
  change A=_ at xe
  change A'=_ at ze
  have hs : h=(siteOf pv).h := he
  have hs' : h'=(siteOf pw).h := he'
  have h01 := (siteOf pv).pos
  have h02 := (siteOf pw).pos
  have hV := (siteOf pv).high
  have hV' := (siteOf pw).high
  have Vp := (Nat.zero_le _).trans_lt (pv.below.trans_le (siteOf pv).right)
  obtain ⟨yL,yU,lo,_,hl,Ap,A13,_,_,ax,dl⟩ := axis n q h v deg qp (hs.symm ▸ h01) Vp qlog
    (hs.symm ▸ (siteOf pv).low) (hs.symm ▸ hV) (siteOf pv).left (siteOf pv).right pv.below.le
  obtain ⟨_,_,lo',_,hl',A'p,A'13,_,_,ax',dl'⟩ := axis n q h' w deg qp (hs'.symm ▸ h02) Vp qlog
    (hs'.symm ▸ (siteOf pw).low) (hs'.symm ▸ hV') (siteOf pw).left (siteOf pw).right pw.below.le
  have XA : radius B N n q h v=A := by rw [hs]; exact xe.symm
  have XB : radius B N n q h' w=A' := by rw [hs']; exact ze.symm
  rw [XA] at lo Ap A13 ax dl
  rw [XB] at lo' A'p A'13 ax' dl'
  have LA : |x.center|≤A/2 := by
    rw [xc,xe]
    exact center deg qp hQ hr family pv
  have LB : |z.center|≤A'/2 := by
    rw [zc,ze]
    exact center deg qp hQ hr family pw
  have av : P.geom.a=(v.1:ℤ) := congrArg Prod.fst P.lv
  have bv : P.geom.b=(v.2:ℤ) := congrArg Prod.snd P.lv
  have aw : P.geom.A=(w.1:ℤ) := congrArg Prod.fst P.rv
  have bw : P.geom.B=(w.2:ℤ) := congrArg Prod.snd P.rv
  have left : |(P.geom.a:ℝ)/P.geom.b|≤11/12 := by
    rw [av,bv,Int.cast_natCast,Int.cast_natCast,abs_of_nonneg (FifthChildPairAtSearch.strip pv).2.1]
    exact (FifthChildPairAtSearch.strip pv).2.2
  have right : |(P.geom.A:ℝ)/P.geom.B|≤11/12 := by
    rw [aw,bw,Int.cast_natCast,Int.cast_natCast,abs_of_nonneg (FifthChildPairAtSearch.strip pw).2.1]
    exact (FifthChildPairAtSearch.strip pw).2.2
  have kp := Int.natAbs_pos.mpr (kNonzero P.geom n P.root)
  obtain ⟨τp,cs⟩ := PhysicalPairOmission.angles P.geom n
  have τ1 : τ≤1 := by change sinAngle P.geom n≤1; nlinarith only [cs,sq_nonneg (corr P.geom n)]
  have pleft := pair h k q τ A Y₀ (hs.symm ▸ h01) kp qp Vp τp τ1 P.periodAngle yL yU lo hl
  have pright := pair h' k q τ A' Y₀ (hs'.symm ▸ h02) kp qp Vp τp τ1 P.periodAngle yL yU lo' hl'
  have y0 : 0≤Y₀ := (mul_nonneg (by norm_num : (0:ℝ)≤47/50) Hpos.le).trans yL
  have plog (p : ℕ) (pp : 0<p) (pE : p≤2^e) : log (p:ℝ)≤7*Y₀ :=
    (log_le_log (Nat.cast_pos.mpr pp) (Nat.cast_le.mpr pE)).trans (by change Y₀≤7*Y₀; linarith only [y0])
  have Hwork : H N≤workScale N := by
    exact le_mul_of_one_le_left Hpos.le (one_le_rpow geo.1 (by norm_num))
  have minD : exp (-H N)≤exp (-(957/1000:ℝ)*H N) := exp_le_exp.mpr (by linarith only [Hpos])
  exact ⟨yL,yU.trans Hwork,plog,left,right,LA,LB,pleft.1,pright.1,pleft.2.1,pleft.2.2.1,
    A13,A'13,ax,ax',pleft.2.2.2,pright.2.2.2,minD.trans dl.1,minD.trans dl'.1⟩

end Wave3GMainFloorPairFacts

#print axioms Wave3GMainFloorPairFacts.facts
