/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedCenter
public import Wave3GMainRetimedNearPair
public import Wave3GMainRetimedNearTape
public import Wave3GMainRetimedOwnFarPair

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedPairAt

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthWindowCase
open FifthIncoming FifthIncomingPublic FifthChildAlgebra
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open OriginalMainCalibration OriginalUniformSignedScales PhysicalPointTest
open Wave3GMainRetimedPairKernel (MarkedPlane)
open Wave3GPrivateTenMainInputs (degree width top)
open Wave3GMainRetimedSite (radius siteOf)
open Wave3GMainRetimedIdealPair (AxisBounds)
open MainRoutedSchedule (levelBits)
open Wave3GMainRoute10 (route10)
open scoped Classical Topology

set_option maxRecDepth 18000
set_option maxHeartbeats 9400000

/-- The prescribed pair chart comes from the same homogeneous form
and linear Main multiplier at both primitive points. -/
def fieldForm {B : ℚ} {N n q Q r V : ℕ} (f : FieldIncidences.Form (n+2)) {v w : ℕ×ℕ}
    (P : MarkedPlane N B (q:=q) (Q:=Q) (r:=r) V f v w) :
    PhysicalCommonContent.FieldForm P.geom n P.root P.input := by
  exact FifthSourceUnit.fixedField P.geom P.root P.input f Q r v w P.lv P.rv
    P.leftEval P.rightEval P.leftStep P.rightStep

theorem dividedUnit {B : ℚ} {N n q Q r V : ℕ} {f : FieldIncidences.Form (n+2)} {v w : ℕ×ℕ}
    (P : MarkedPlane N B (q:=q) (Q:=Q) (r:=r) V f v w)
    (uv : IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v))
    (uw : IsCoprime (FieldIncidences.evaluation f w) (FifthSourceUnit.step Q r w)) :
    P.input.h.natAbs.Coprime P.input.x.natAbs ∧ P.input.h'.natAbs.Coprime P.input.y.natAbs := by
  have a : IsCoprime P.input.F P.input.h := by rwa [P.leftEval,P.leftStep]
  have b : IsCoprime P.input.F' P.input.h' := by rwa [P.rightEval,P.rightStep]
  exact ⟨FifthSourceUnit.dividedUnit P.input.base₁ a,FifthSourceUnit.dividedUnit P.input.base₂ b⟩

private theorem scalarRef {N e e' : ℕ} {X : ℝ} (Xp : 0<X)
    (X13 : 13≤⌊X⌋₊) (a : AxisBounds N e e' X) (H0 : 0≤H N) :
    exp (-H N)≤FixedContentBand.dens e' ⌊X⌋₊ 1 := by
  have X2 : 2≤X := (by norm_num : (2:ℝ)≤13).trans ((Nat.le_floor_iff Xp.le).mp X13)
  let y : ℝ := ((2^e':ℕ):ℝ)
  have y1 : 1≤y := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have yl := one_le_rpow y1 (by norm_num : (0:ℝ)≤256)
  have near : X/(2*y^(256:ℝ))≤(⌊X⌋₊:ℝ) := by
    apply (div_le_div_of_nonneg_left Xp.le (by norm_num : (0:ℝ)<2)
      (show 2≤2*y^(256:ℝ) by linarith only [yl])).trans
    linarith only [X2,Nat.lt_floor_add_one X]
  have h := (a.cropped ⌊X⌋₊ 1 (by decide) (Nat.pow_pos (by decide)) near (Nat.floor_le Xp.le)).2.2.2.2
  exact (exp_le_exp.mpr (by linarith only [H0])).trans h

/-- Routed pair data for the original MarkedPlane with both native
Gaussian axes kept in their physical chart. -/
theorem facts (rh : RiemannHypothesis) {B : ℚ} (bp : (0:ℝ)<B) (bhi : (B:ℝ)<9614997/10000000) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 10) {n q y Q r : ℕ},n+2=degree N → 0<q → q≤2^topBits N →
    let M := Wave3GPrivateTenMainInputs.fieldHeight N
    let e := levelBits N (route10 j)
    let e' := levelBits N (route10 j+1)
    let V := width N B e
    let Y₀ := levelY e'
    Q∈fieldPrimes M → r∈offsets M →
    ∀ {b : Polynomial (ZMod 2)} (family : BaseFamily N n M b) {s : ZMod q} {v w : ℕ×ℕ}
      (_pv : PointData q y M V Q r s v) (_pw : PointData q y M V Q r s w)
      (P : MarkedPlane N B (q:=q) (Q:=Q) (r:=r) V (family.form Q r) v w),
    let x := X P.geom n P.root P.input (PhysicalPairOmission.zeroTag P.geom n P.root)
    let y := Y P.geom n P.root P.input (PhysicalPairOmission.zeroTag P.geom n P.root)
    let A := 8*(N.size:ℝ)^11*x.width
    let A' := 8*(N.size:ℝ)^11*y.width
    let h := P.input.h.natAbs
    let h' := P.input.h'.natAbs
    let k := P.root.k.natAbs
    let τ := sinAngle P.geom n
    let o : Mode e e' 1 zero_lt_one := .ordinary
    let d := ref o.ask ⌊A⌋₊ h
    let d' := ref o.ask ⌊A'⌋₊ h'
    V≤width N B (top N) ∧ (24/25:ℝ)*H N≤Y₀ ∧ Y₀≤workScale N ∧
    (∀ p : ℕ,0<p → p≤2^e → log (p:ℝ)≤7*Y₀) ∧
    |(P.geom.a:ℝ)/P.geom.b|≤11/12 ∧ |(P.geom.A:ℝ)/P.geom.B|≤11/12 ∧
    |x.center|≤A/2 ∧ |y.center|≤A'/2 ∧
    h≤N ∧ h'≤N ∧ k≤N ∧ log ((k:ℝ)/τ)≤10*Y₀ ∧
    13≤⌊A⌋₊ ∧ 13≤⌊A'⌋₊ ∧ AxisBounds N e e' A ∧ AxisBounds N e e' A' ∧
    (workScale N+rootScale N*Y₀)/10≤15*log A-33*log (((h*k:ℕ):ℝ)/τ) ∧
    (workScale N+rootScale N*Y₀)/10≤15*log A'-33*log (((h'*k:ℕ):ℝ)/τ) ∧
    exp (-H N)≤d ∧ exp (-H N)≤d' := by
  filter_upwards [Wave3GMainRetimedSite.routeBounds bp bhi,Wave3GMainRetimedSite.calibrate rh bp bhi,
    Wave3GMainRetimedCenter.centered bp,Wave3GMainRetimedPairSpectrum.bounds,
    Wave3GMainRoute10Scales.retimed_height_bounds,workTop.eventually_ge_atTop 1,timeTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
    with N route calibrate center spectrum height work Hpos np
  intro j n q y Q r deg qp qt M e e' V Y₀ hQ hr b family s v w pv pw P x z A A' h h' k τ o d d'
  obtain ⟨Vtop,Vlo,Vhi,YL,YU,Ytime,yHigh,pLog⟩ := route j
  obtain ⟨xc,zc,he,he',xe,ze⟩ := Wave3GMainRetimedCenter.pair (family.form Q r) P
  change x.center=_ at xc
  change z.center=_ at zc
  change A=_ at xe
  change A'=_ at ze
  have hs : h=(siteOf pv).h := he
  have hs' : h'=(siteOf pw).h := he'
  obtain ⟨hN,A13,_,_,aL,rL,_⟩ := calibrate j deg qp qt pv
  obtain ⟨h'N,A'13,_,_,aR,rR,_⟩ := calibrate j deg qp qt pw
  have h01 := (siteOf pv).pos
  have h02 := (siteOf pw).pos
  have hV := (siteOf pv).high
  have hV' := (siteOf pw).high
  rw [←hs] at hN A13 aL rL
  rw [←hs'] at h'N A'13 aR rR
  have XA : radius B N n q h v=A := by rw [hs]; exact xe.symm
  have XB : radius B N n q h' w=A' := by rw [hs']; exact ze.symm
  rw [XA] at A13 aL rL
  rw [XB] at A'13 aR rR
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
  have Mp := (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have Vp := (Nat.zero_le _).trans_lt (pv.below.trans_le (siteOf pv).right)
  have kp := Int.natAbs_pos.mpr (kNonzero P.geom n P.root)
  obtain ⟨τp,cs⟩ := PhysicalPairOmission.angles P.geom n
  have τ1 : τ≤1 := by change sinAngle P.geom n≤1; nlinarith only [cs,sq_nonneg (corr P.geom n)]
  have p0 : log (1:ℕ)≤workScale N := by simp only [Nat.cast_one,log_one]; linarith only [work]
  have l := spectrum M V q h k 1 τ A Y₀ Mp Vp qp (hs.symm ▸ h01) kp (by decide) τp τ1
    (by exact_mod_cast hs.symm ▸ hV) P.periodAngle height.2 Vlo Vhi YL YU p0 rL
  have r := spectrum M V q h' k 1 τ A' Y₀ Mp Vp qp (hs'.symm ▸ h02) kp (by decide) τp τ1
    (by exact_mod_cast hs'.symm ▸ hV') P.periodAngle height.2 Vlo Vhi YL YU p0 rR
  simp only [Nat.cast_one,log_one,mul_zero,sub_zero] at l r
  have jp : (0:ℝ)<N.size := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have Apos : 0<A := mul_pos (mul_pos (by norm_num) (pow_pos jp 11)) x.wp
  have Bpos : 0<A' := mul_pos (mul_pos (by norm_num) (pow_pos jp 11)) z.wp
  exact ⟨Vtop,Ytime,yHigh,fun _ pp pe=>(pLog _ pp pe).2,left,right,LA,LB,hN,h'N,l.2.1,l.2.2.1,
    A13,A'13,aL,aR,l.2.2.2,r.2.2.2,scalarRef Apos A13 aL Hpos.le,scalarRef Bpos A'13 aR Hpos.le⟩

end Wave3GMainRetimedPairAt

#print axioms Wave3GMainRetimedPairAt.fieldForm
#print axioms Wave3GMainRetimedPairAt.facts
