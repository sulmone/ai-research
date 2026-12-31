/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedEarlyPairGeometryCm
public import MainMarkedCroppedAxisCm
public import MainMarkedOctaveReferenceCm
public import Wave3GMainRetimedPairAt
public import Batteries.Tactic.OpenPrivate
import all MainHybridLevelGapCm

@[expose] public section

/-! Positive ordinary pair and marginal estimates on the same
conditioned Main word at a complete reached octave. -/
noncomputable section
namespace MainMarkedEarlyOctavePositiveCm

open Filter Real IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthIncomingPublic (BaseFamily)
open OriginalMainCalibration OriginalUniformSignedScales PhysicalPointTest
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open OriginalSignedRootTape (finiteMean)
open FifthChildPointCase (value)
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop workTop)
open FifthWindowCase (topBits timeBits boxBits)
open FifthHighBoxes (E)
open Wave3GPrivateTenMainInputs (degree width sigma fieldHeight top)
open Wave3GMainRetimedPairKernel (MarkedPlane)
open Wave3GMainRetimedIdealPair (AxisBounds)
open Wave3GMainRetimedSite (siteOf radius)
open MainRetimedMarkedReserveCm (level)
open MainRetimedCutRecurrenceCm (base)
open private time_large from MainHybridLevelGapCm
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 8800000

theorem positivePair (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ} (lowB : (9508/10000:ℝ)≤B) (highB : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ {n q y Q r : ℕ} [Fact q.Prime] (j P₀ : ℕ),
      let e := level N B j
      let e' := level N B (j+1)
      let M := fieldHeight N
      let V := width N B e
      n+2=degree N → 2<q → q≤2^e → j < 6 → base N B≤e → LatePrivateCutoffs.units B N < q →
      ∀ lo : 2^e'≤P₀, ∀ hi : 2*P₀≤2^e,
      Q∈fieldPrimes M → r∈offsets M → ∀ s : ZMod q, admissible q Q r s →
      ∀ {b : Polynomial (ZMod 2)} (family : BaseFamily N n M b) {v w : ℕ×ℕ},
      ∀ (pv : PointData q y M V Q r s v) (pw : PointData q y M V Q r s w),
      let f := family.form Q r
      let o : Mode e e' 1 zero_lt_one := .octave P₀ (fun _=>1) lo hi (fun _ _=>⟨le_rfl,le_rfl⟩)
      let h := (siteOf pv).h
      let h' := (siteOf pw).h
      let A := radius B N n q h v
      let A' := radius B N n q h' w
      let d := ref o.ask ⌊A⌋₊ h
      let d' := ref o.ask ⌊A'⌋₊ h'
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
      IsCoprime (FieldIncidences.evaluation f w) (FifthSourceUnit.step Q r w) →
      v≠w →
      let U := (2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1
      let E := finiteMean N.size (sigma N B) (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
      let Y := fun v x => (test o.ask).read (value q Q r f v x)
      |E (fun x => Y v x*Y w x)| ≤ (8*(U^2+2)+1)*d*d' ∧
        |E (Y v)| ≤ (8*(U*(2*(N.size:ℝ)+3)+2)+1)*d := by
  have bp : 0 < (B:ℝ) := (by norm_num : (0:ℝ)<9508/10000).trans_le lowB
  filter_upwards [Wave3GMainRetimedNearPair.positivePair rh (Link1AcceptedClosure.production_character_grh grh) 1 zero_lt_one,
    Wave3GMainRetimedNearTape.marked,MainMarkedEarlyPairGeometryCm.reached rh lowB highB,MainMarkedEarlyLevelCm.geometry highB,
    Wave3GMainRetimedCenter.centered bp,timeTop.eventually_ge_atTop 1000,
    workTop.eventually_gt_atTop 0,NativeLateMainLimits.top.eventually (Iio_mem_nhds (by norm_num : (250/359:ℝ)<1)),
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,MainMarkedOctaveReferenceCm.lower rh
      (Link1AcceptedClosure.production_character_grh grh)] with N near finite spec levels center time work topLim big reference
  intro n q y Q r prime j P₀ e e' M V deg q2 qcap j6 elo above lo hi hQ hr s adm b family v w pv pw
    f o h h' A A' d d' vu wu different U E₀ Ytest
  let Y₀ := E e'
  obtain ⟨_,_,drop,topo,_,_,Ylow,Yhigh,small,_,_⟩ := levels j j6
  have Ehi : E e≤workScale N := by
    have hi : E (topBits N)≤workScale N := by simpa only [one_mul] using ((div_lt_iff₀ work).mp topLim).le
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr topo) (log_nonneg (by norm_num : (1:ℝ)≤2))).trans hi
  have qp : 0<q := prime.out.pos
  have pp : 0<P₀ := (Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo
  have plim : P₀≤2^e := by omega
  have qTop := qcap.trans (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) topo)
  have Vtop : V≤Wave3GPrivateTenMainInputs.width N B (top N) := by
    unfold V top Wave3GPrivateTenMainInputs.width boxBits
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.div_le_div_right
    have h := Nat.mul_le_mul_left 5001 topo
    omega
  obtain ⟨P⟩ := Wave3GMainRetimedPairKernel.marked_plane big Vtop q2 s adm f pv pw different
  let x := X P.geom n P.root P.input (PhysicalPairOmission.zeroTag P.geom n P.root)
  let z := Y P.geom n P.root P.input (PhysicalPairOmission.zeroTag P.geom n P.root)
  let k := P.root.k.natAbs
  let τ := sinAngle P.geom n
  have kp : 0<k := Int.natAbs_pos.mpr (kNonzero P.geom n P.root)
  obtain ⟨τp,angles⟩ := PhysicalPairOmission.angles P.geom n
  have τ1 : τ≤1 := by change sinAngle P.geom n≤1; nlinarith only [angles,sq_nonneg (corr P.geom n)]
  have Yp : 0<Y₀ := by linarith only [time,Ylow]
  have Hp : 0<H N := by linarith only [time]
  have eLog : E e≤7*Y₀ := small.trans (by linarith only [Yp.le])
  obtain ⟨xc,zc,hEq,h'Eq,aEq,a'Eq⟩ := Wave3GMainRetimedCenter.pair f P
  change P.input.h.natAbs=h at hEq
  change P.input.h'.natAbs=h' at h'Eq
  change 8*(N.size:ℝ)^11*x.width=A at aEq
  change 8*(N.size:ℝ)^11*z.width=A' at a'Eq
  have both {u : ℕ×ℕ} (pu : PointData q y M V Q r s u) :
      let m := (siteOf pu).h
      let U := radius B N n q m u
      m≤N ∧ k≤N ∧ log ((k:ℝ)/τ)≤10*Y₀ ∧ 13≤⌊U⌋₊ ∧ AxisBounds N e e' U ∧
      (workScale N+rootScale N*Y₀)/10≤15*log U-33*log (((m*k:ℕ):ℝ)/τ)-15*log (P₀:ℝ) := by
    intro m U
    let pt := siteOf pu
    have pu0 := (Nat.zero_le _).trans_lt pu.below
    have place := spec j j6 q m k P₀ τ u elo above qcap pp plim kp τp τ1 P.periodAngle
      pt.pos pt.low pt.high pu0 pu.below.le pt.left pt.right
    have axisEq : U = MainRetimedMarkedAxisCm.axis N B (degree N) q m u := by
      unfold U radius MainRetimedMarkedAxisCm.axis
      rw [deg]
    rw [axisEq]
    refine ⟨place.1,place.2.1,place.2.2.1,place.2.2.2.1,place.2.2.2.2.1,?_⟩
    exact place.2.2.2.2.2
  obtain ⟨hN,kN,kLog,a13,axisA,marginA⟩ := both pv
  obtain ⟨h'N,_,_,b13,axisB,marginB⟩ := both pw
  have aCenter : |x.center|≤8*(N.size:ℝ)^11*x.width/2 := by
    change x.center=_ at xc
    change 8*(N.size:ℝ)^11*x.width=A at aEq
    rw [xc,aEq]
    exact center deg qp hQ hr family pv
  have bCenter : |z.center|≤8*(N.size:ℝ)^11*z.width/2 := by
    change z.center=_ at zc
    change 8*(N.size:ℝ)^11*z.width=A' at a'Eq
    rw [zc,a'Eq]
    exact center deg qp hQ hr family pw
  have j0 : (0:ℝ)<N.size := Nat.cast_pos.mpr ((by decide : 0<64).trans_le big)
  have aPos : 0<A := by rw [←aEq]; exact mul_pos (by positivity) x.wp
  have bPos : 0<A' := by rw [←a'Eq]; exact mul_pos (by positivity) z.wp
  obtain ⟨unit,unit'⟩ := Wave3GMainRetimedPairAt.dividedUnit P vu wu
  have yEq : levelY e'=Y₀ := by simp [levelY,Y₀,E,log_pow]
  have YL : (24/25:ℝ)*H N≤Y₀ := (mul_le_mul_of_nonneg_right (by norm_num : (24/25:ℝ)≤968/1000) Hp.le).trans Ylow
  have aFloor : exp (-H N)≤d := reference e e' P₀ h A
    ((by norm_num : (2:ℝ)≤13).trans ((Nat.le_floor_iff aPos.le).mp a13)) (siteOf pv).pos hN (yEq.symm ▸ YL) Ehi axisA lo hi
  have bFloor : exp (-H N)≤d' := reference e e' P₀ h' A'
    ((by norm_num : (2:ℝ)≤13).trans ((Nat.le_floor_iff bPos.le).mp b13)) (siteOf pw).pos h'N (yEq.symm ▸ YL) Ehi axisB lo hi
  have cap : P.geom.width≤(Wave3GPrivateTenMainInputs.width N B (top N):ℝ) := by
    rw [P.widthEq]
    exact Nat.cast_le.mpr Vtop
  have nearAt := near B P.geom n e e' P.root P.input deg P.sigmaEq cap unit unit' aCenter bCenter o o
  dsimp only at nearAt
  rw [hEq,h'Eq,aEq,a'Eq,yEq] at nearAt
  have parent : PhysicalProgressionMargin.parent (test o.ask)=P₀ := rfl
  rw [parent] at nearAt
  obtain ⟨pLeft,pRight⟩ := axisA.outer o.edge o.edgeBounds.1 o.edgeBounds.2
  obtain ⟨pLeft',pRight'⟩ := axisB.outer o.edge o.edgeBounds.1 o.edgeBounds.2
  have qLog (t : ℕ) (tp : 0<t) (cap : t≤2^e) : log (t:ℝ)≤7*Y₀ :=
    (log_le_log (Nat.cast_pos.mpr tp) (Nat.cast_le.mpr cap)).trans
      ((show log ((2^e:ℕ):ℝ)≤E e by simp [E,log_pow]).trans eLog)
  obtain ⟨pair,marginal⟩ := nearAt YL Yhigh hN h'N kN kLog a13 b13 pLeft pRight pLeft' pRight'
    qLog marginA marginB aFloor bFloor
  have valid (m : ℕ) : |(test o.ask).read m|≤1 := by
    rw [abs_of_nonneg ((test o.ask).unit m).1]
    exact ((test o.ask).unit m).2
  obtain ⟨yes,first⟩ := finite deg q2 qTop s adm f pv P (test o.ask).read (test o.ask).read valid valid d d'
    (8*(U^2+2)) (8*(U*(2*(N.size:ℝ)+3)+2)) aFloor bFloor pair marginal
  exact ⟨yes,by simpa only [E₀,Ytest,mul_one] using first⟩

end MainMarkedEarlyOctavePositiveCm

#print axioms MainMarkedEarlyOctavePositiveCm.positivePair
