/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorPairFacts
public import Wave3GMainFloorFarPair
public import Wave3GMainFloorNearPair

@[expose] public section

noncomputable section
namespace Wave3GMainFloorMarkedAt

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthWindowCase
open FifthIncoming FifthIncomingPublic FifthChildAlgebra
open PhysicalPointTest OriginalMainCalibration OriginalUniformSignedScales
open PhysicalCoefficientGrid CoefficientPhaseLattice
open MainRoutedSchedule (levelBits)
open Wave3GMainRoute10 (route10)
open Wave3GPrivateTenMainInputs (base sigma degree width top)
open Wave3GMainRetimedSite (siteOf radius)
open Wave3GMainRetimedFarPair (score)
open OriginalSignedRootTape FifthChildPointCase
open scoped Classical Topology

set_option maxRecDepth 17500
set_option maxHeartbeats 9300000

/-- The last active marked Main pair obeys the coarse positive bound
and the normalized far signed bound on the same finite word. -/
theorem pair (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} {w K : ℝ}
    (blo : TenScreenSchedule.A_10≤(B:ℝ)) (bhi : (B:ℝ)≤24/25)
    (wlo : (B:ℝ)+9/1000≤w) (whi : w≤(B:ℝ)+13/1000) (K0 : 0≤K)
    (V : ℕ→ℕ) (vscale : Tendsto (fun N=>log (V N:ℝ)/H N) atTop (𝓝 w)) :
    ∀ᶠ N : ℕ in atTop,∀ {n q y Q r : ℕ} [Fact q.Prime],
    n+2=degree N → 2<q → q≤2^topBits N → log (q:ℝ)≤K*H N →
    V N≤width N B (top N) →
    let M := Wave3GPrivateTenMainInputs.fieldHeight N
    let e := base N B
    Q∈fieldPrimes M → r∈offsets M →
    ∀ {b : Polynomial (ZMod 2)} (family : BaseFamily N n M b) (s : ZMod q),admissible q Q r s →
    ∀ {v w : ℕ×ℕ} (pv : PointData q y M (V N) Q r s v) (pw : PointData q y M (V N) Q r s w),v≠w →
    let f := family.form Q r
    IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
    IsCoprime (FieldIncidences.evaluation f w) (FifthSourceUnit.step Q r w) →
    let h := (siteOf pv).h
    let h' := (siteOf pw).h
    let A := radius B N n q h v
    let A' := radius B N n q h' w
    let o : Mode e e 1 zero_lt_one := .ordinary
    let d := ref o.ask ⌊A⌋₊ h
    let d' := ref o.ask ⌊A'⌋₊ h'
    let U := (2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1
    let E := finiteMean N.size (sigma N B) (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
    let Y := fun v x => (test o.ask).read (value q Q r f v x)
    let F := fun x => score N n e h A o.ask (value q Q r f v x)
    let G := fun x => score N n e h' A' o.ask (value q Q r f w x)
    |E (fun x => Y v x*Y w x)|≤ (8*(U^2+2)+1)*d*d' ∧
    |E (Y v)|≤(8*(U*(2*(N.size:ℝ)+3)+2)+1)*d ∧
    (1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      |E (fun x => F x*G x)|≤d*d'*(D N)^(-7*IntegerInputScales.B N)) := by
  filter_upwards [Wave3GMainFloorPairFacts.facts rh blo bhi wlo whi K0 V vscale,
    Wave3GMainFloorNearPair.positivePair rh (Link1AcceptedClosure.production_character_grh grh) 1 zero_lt_one,
    Wave3GMainRetimedNearTape.marked,Wave3GMainFloorFarPair.far rh grh 1 zero_lt_one,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,workTop.eventually_ge_atTop 1,
    timeTop.eventually_gt_atTop 0,scaleTop.eventually_gt_atTop 0]
    with N facts near finite far big W Hp rp
  intro n q y Q r fact deg q2 qt qlog cap M e hQ hr b family s adm v w pv pw different f uv uw h h' A A' o d d' U E Y F G
  have qp := (Fact.out : q.Prime).pos
  obtain ⟨P⟩ := Wave3GMainRetimedPairKernel.marked_plane (B:=B) big cap q2 s adm f pv pw different
  obtain ⟨yl,yu,plog,al,ar,cv,cw,L,R,kN,kLog,A13,A'13,aL,aR,spec,spec',dL,d'L⟩ :=
    facts deg qp qlog hQ hr family pv pw P
  obtain ⟨_,_,he,he',xe,xe'⟩ := Wave3GMainRetimedCenter.pair f P
  have hEq : P.input.h.natAbs=h := he
  have hEq' : P.input.h'.natAbs=h' := he'
  have pX : 8*(N.size:ℝ)^11*(X P.geom n P.root P.input
      (PhysicalPairOmission.zeroTag P.geom n P.root)).width=A := xe
  have pX' : 8*(N.size:ℝ)^11*(PhysicalCoefficientGrid.Y P.geom n P.root P.input
      (PhysicalPairOmission.zeroTag P.geom n P.root)).width=A' := xe'
  have fit : P.geom.width≤(width N B (top N):ℝ) := by rw [P.widthEq]; exact Nat.cast_le.mpr cap
  obtain ⟨unit,unit'⟩ := Wave3GMainRetimedPairAt.dividedUnit P uv uw
  have o1 : PhysicalProgressionMargin.parent (test o.ask)=1 := rfl
  have side := aL.outer o.edge o.edgeBounds.1 o.edgeBounds.2
  have side' := aR.outer o.edge o.edgeBounds.1 o.edgeBounds.2
  obtain ⟨a,b⟩ := near B P.geom n e e P.root P.input deg P.sigmaEq fit unit unit' cv cw o o
    yl yu L R kN kLog A13 A'13 side.1 side.2 side'.1 side'.2 plog
    (by simpa only [o1,Nat.cast_one,log_one,mul_zero,sub_zero] using spec)
    (by simpa only [o1,Nat.cast_one,log_one,mul_zero,sub_zero] using spec') dL d'L
  have valid (m : ℕ) : |(test o.ask).read m|≤1 := by
    rw [abs_of_nonneg ((test o.ask).unit m).1]
    exact ((test o.ask).unit m).2
  rw [pX,pX',hEq,hEq'] at a
  rw [pX,hEq] at b dL
  rw [pX',hEq'] at d'L
  obtain ⟨pos,marg⟩ := finite deg q2 qt s adm f pv P (test o.ask).read (test o.ask).read valid valid d d'
    (8*(U^2+2)) (8*(U*(2*(N.size:ℝ)+3)+2)) dL d'L a b
  have marg' : |E (Y v)|≤(8*(U*(2*(N.size:ℝ)+3)+2)+1)*d := by
    simpa only [E,Y,mul_one] using marg
  refine ⟨pos,marg',?_⟩
  intro gap
  have av : P.geom.a=(v.1:ℤ) := congrArg Prod.fst P.lv
  have bv : P.geom.b=(v.2:ℤ) := congrArg Prod.snd P.lv
  have aw : P.geom.A=(w.1:ℤ) := congrArg Prod.fst P.rv
  have bw : P.geom.B=(w.2:ℤ) := congrArg Prod.snd P.rv
  have angle : 1/(ShortDescent.angleBins N:ℝ)≤|(P.geom.A:ℝ)/P.geom.B-(P.geom.a:ℝ)/P.geom.b| := by
    rw [aw,bw,av,bv,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast]
    exact gap
  have kLg : log (P.root.k.natAbs:ℝ)≤10*levelY e := by
    obtain ⟨tp,c⟩ := PhysicalPairOmission.angles P.geom n
    have t1 : sinAngle P.geom n≤1 := by nlinarith only [c,sq_nonneg (corr P.geom n)]
    have kp := Int.natAbs_pos.mpr (kNonzero P.geom n P.root)
    exact (log_le_log (Nat.cast_pos.mpr kp) ((le_div_iff₀ tp).mpr
      (mul_le_of_le_one_right (Nat.cast_nonneg _) t1))).trans kLog
  have r : 0≤workScale N+rootScale N*levelY e := by
    have y0 : 0≤levelY e := (mul_nonneg (by norm_num : (0:ℝ)≤47/50) Hp.le).trans yl
    exact add_nonneg (by linarith only [W]) (mul_nonneg rp.le y0)
  have jpos : (0:ℝ)<N.size := Nat.cast_pos.mpr (by omega)
  have a0 : 0≤A := by
    rw [←pX]
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg jpos.le _)) (X P.geom n P.root P.input _).wp.le
  have b0 : 0≤A' := by
    rw [←pX']
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg jpos.le _)) (PhysicalCoefficientGrid.Y P.geom n P.root P.input _).wp.le
  have Aone : 1≤A := (by norm_num : (1:ℝ)≤13).trans ((Nat.le_floor_iff a0).mp (pX ▸ A13))
  have A'one : 1≤A' := (by norm_num : (1:ℝ)≤13).trans ((Nat.le_floor_iff b0).mp (pX' ▸ A'13))
  have ans := far deg q2 qt cap s adm f pv P (Wave3GMainRetimedPairAt.fieldForm f P) o o yl yu L R kN kLg
    unit unit' al ar angle cv cw (pX.symm ▸ Aone) (pX'.symm ▸ A'one) plog aL aR
    (by simp only [o1,Nat.cast_one,log_one,mul_zero,sub_zero]; linarith only [spec,r])
    (by simp only [o1,Nat.cast_one,log_one,mul_zero,sub_zero]; linarith only [spec',r])
    (by rwa [pX,hEq]) (by rwa [pX',hEq'])
  simpa only [pX,pX',hEq,hEq'] using ans

end Wave3GMainFloorMarkedAt

#print axioms Wave3GMainFloorMarkedAt.pair
