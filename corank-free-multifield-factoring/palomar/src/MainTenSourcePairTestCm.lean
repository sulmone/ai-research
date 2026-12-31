/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainTenSourcePairGeometryCm
public import MainTenSourcePointBridgeCm
public import MainTenSourcePairTransferCm
public import Wave3GMainRetimedCenter
import all Wave3GMainRetimedPairAt

@[expose] public section

/-! Positive and separated signed pair tests on the actual unmarked
ten-tag Main carrier at the printed source cutoff. -/
noncomputable section
namespace MainTenSourcePairTestCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open FifthOwnRationalPopulation (rootScale workScale timeTop points)
open FifthWindowCase (topBits boxBits)
open FifthHighBoxes (E)
open Wave3GPrivateTenMainInputs (sigma degree fieldHeight width top)
open MainRoutedSchedule (levelBits)
open MainRetimedMarkedReserveCm (level)
open MainRetimedCutRecurrenceCm (base)
open Wave3GMainRoute10 (route10)
open Wave3GMainRetimedSite (radius siteOf)
open Wave3GMainRetimedFarPair (score)
open Wave3GMainRetimedIdealPair (AxisBounds)
open OriginalMainCalibration OriginalUniformSignedScales PhysicalPointTest
open BinaryCoefficientLaw CoefficientCellLaw CoefficientPhaseLattice PhysicalCoefficientGrid
open private scalarRef from Wave3GMainRetimedPairAt
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000

theorem pair (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (bLo : (9508/10000:ℝ) ≤ B) (bHi : B ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ (i : Fin 10) {n y P₀ p Q r : ℕ},
      let j := route10 i
      let e := levelBits N j
      let e' := levelBits N (j+1)
      let M := fieldHeight N
      let V := width N B e
      n+2=degree N → base N B ≤ e → LatePrivateCutoffs.units B N < p → p ≤ 2^e →
      p∈sourcePrimes P₀ → Q∈fieldPrimes M → r∈offsets M →
      ∀ {b : Polynomial (ZMod 2)} (family : BaseFamily N n M b),∀ v w : ℕ×ℕ,
      v∈points y M V p Q r → w∈points y M V p Q r → v≠w →
      let f := family.form Q r
      let o : Mode e e' 1 zero_lt_one := .ordinary
      let h := fun v=>(FifthSourceUnit.step Q r v).natAbs
      let A := fun v=>radius B N n 1 (h v) v
      let d := fun v=>ref o.ask ⌊A v⌋₊ (h v)
      let Y := fun v x=>(test o.ask).read (FifthOwnFieldCount.fieldValue n Q r f v x)
      let R := fun v x=>score N n e' (h v) (A v) o.ask (FifthOwnFieldCount.fieldValue n Q r f v x)
      let E₀ := FifthOwnFieldCount.finiteMean (sigma N B) N.size (n+2)
      let U := (2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
      IsCoprime (FieldIncidences.evaluation f w) (FifthSourceUnit.step Q r w) →
      |E₀ (fun x=>Y v x*Y w x)| ≤ (8*(U^2+2)+1)*d v*d w ∧
      (1/(ShortDescent.angleBins N:ℝ) ≤ |(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
        |E₀ (fun x=>R v x*R w x)| ≤ d v*d w*(D N)^(-7*IntegerInputScales.B N)) := by
  let G := Link1AcceptedClosure.production_character_grh grh
  have bp : 0 < (B:ℝ) := (by norm_num : (0:ℝ)<9508/10000).trans_le bLo
  obtain ⟨C,C0,volume⟩ := Wave3GMainRetimedIdealPair.signed_volume rh grh 1 zero_lt_one
  filter_upwards [volume,Wave3GMainRetimedNearPair.positivePair rh G 1 zero_lt_one,
    MainTenSourcePairTransferCm.price,MainTenSourcePairGeometryCm.reached rh bLo bHi,
    MainMarkedEarlyLevelCm.geometry bHi,Wave3GMainRoutedPoint.level_top,Wave3GMainRetimedCenter.centered bp,
    OriginalMainVolumeBudget.normalize C C0,OriginalMainVolumeBudget.published,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,timeTop.eventually_ge_atTop 1000,geometry]
    with N vol near transfer phys route topLevel center normalize combine big time geo
  intro i n y P₀ p Q r j e e' M V deg elo above pCap hp hQ hr b family v w hv hw different f o h A d Y R E₀ U unit unit'
  have j5 : j ≤ 5 := by fin_cases i <;> decide
  have j6 : j < 6 := by omega
  have cap : V ≤ width N B (top N) := by
    unfold V Wave3GPrivateTenMainInputs.width boxBits
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.div_le_div_right
    have m := Nat.mul_le_mul_left 5001 (topLevel j j5)
    omega
  have pp := (sourcePrimeData hp).1
  let pv := MainTenSourcePointBridgeCm.unmarked pp hQ hr hv
  let pw := MainTenSourcePointBridgeCm.unmarked pp hQ hr hw
  obtain ⟨P⟩ := Wave3GMainRetimedUnmarkedPair.plane big cap f 0 pv pw different
  let x := X P.geom n P.root P.input (PhysicalPairOmission.zeroTag P.geom n P.root)
  let z := PhysicalCoefficientGrid.Y P.geom n P.root P.input (PhysicalPairOmission.zeroTag P.geom n P.root)
  let k := P.root.k.natAbs
  let τ := sinAngle P.geom n
  have kp : 0<k := Int.natAbs_pos.mpr (kNonzero P.geom n P.root)
  obtain ⟨τp,α⟩ := PhysicalPairOmission.angles P.geom n
  have τ1 : τ ≤ 1 := by change sinAngle P.geom n ≤ 1; nlinarith only [α,sq_nonneg (corr P.geom n)]
  have period : (k:ℝ)/τ ≤ 8*(V:ℝ)^2 := by simpa only [Nat.cast_one,div_one] using P.periodAngle
  obtain ⟨_,_,_,_,_,_,yl,yh,ratio,_,_⟩ := route j j6
  have eEq : level N B j=e := (route j j6).1
  have nextEq : level N B (j+1)=e' := (route j j6).2.1
  have Yeq : levelY e'=E e' := by simp [levelY,E,log_pow]
  have H0 : 0 ≤ H N := by linarith only [time]
  have yLow : (24/25:ℝ)*H N ≤ levelY e' := by
    rw [Yeq,←nextEq]
    exact (mul_le_mul_of_nonneg_right (by norm_num) H0).trans yl
  have yHigh : levelY e' ≤ workScale N := by rwa [Yeq,←nextEq]
  have pLog (l : ℕ) (lpos : 0<l) (lim : l ≤ 2^e) : log (l:ℝ) ≤ 7*levelY e' := by
    have bound : log (l:ℝ) ≤ E e :=
      (log_le_log (Nat.cast_pos.mpr lpos) (Nat.cast_le.mpr lim)).trans_eq (by simp [E,log_pow])
    rw [Yeq,←nextEq]
    apply bound.trans
    rw [←eEq]
    exact ratio.trans (by linarith only [yl,time])
  obtain ⟨xc,zc,hEq,h'Eq,aEq,a'Eq⟩ := Wave3GMainRetimedCenter.pair f P
  change P.input.h.natAbs=h v at hEq
  change P.input.h'.natAbs=h w at h'Eq
  change 8*(N.size:ℝ)^11*x.width=A v at aEq
  change 8*(N.size:ℝ)^11*z.width=A w at a'Eq
  have fit : P.geom.width ≤ (width N B (top N):ℝ) := by rw [P.widthEq]; exact Nat.cast_le.mpr cap
  have geometry (u : ℕ×ℕ) (pu : PointData 1 (max p y) M V Q r 0 u) :
      h u ≤ N ∧ k ≤ N ∧ log ((k:ℝ)/τ) ≤ 10*levelY e' ∧ 13 ≤ ⌊A u⌋₊ ∧ AxisBounds N e e' (A u) ∧
        (workScale N+rootScale N*levelY e')/10 ≤ 15*log (A u)-33*log (((h u*k:ℕ):ℝ)/τ) := by
    let pt := siteOf pu
    have den : 0<u.2 := (Nat.zero_le _).trans_lt pu.below
    have hEq : h u=pt.h := rfl
    have eq : A u=MainRetimedMarkedAxisCm.axis N B (degree N) 1 pt.h u := by
      unfold A radius MainRetimedMarkedAxisCm.axis
      rw [hEq,deg]
    have form := phys j j6 p pt.h k τ u (eEq.symm ▸ elo) above (eEq.symm ▸ pCap)
      kp τp τ1 (eEq.symm ▸ period) pt.pos (eEq.symm ▸ pt.low) (eEq.symm ▸ pt.high)
      den pu.below.le (eEq.symm ▸ pt.left) (eEq.symm ▸ pt.right)
    rw [hEq,eq,Yeq,←eEq,←nextEq]
    exact form
  obtain ⟨hN,kN,kLog,a13,aAxis,aMargin⟩ := geometry v pv
  obtain ⟨h'N,_,_,b13,bAxis,bMargin⟩ := geometry w pw
  have aPos : 0<A v := by rw [←aEq]; exact mul_pos (by positivity) x.wp
  have bPos : 0<A w := by rw [←a'Eq]; exact mul_pos (by positivity) z.wp
  have aFloor : exp (-H N) ≤ d v := scalarRef aPos a13 aAxis H0
  have bFloor : exp (-H N) ≤ d w := scalarRef bPos b13 bAxis H0
  have aCenter : |x.center| ≤ 8*(N.size:ℝ)^11*x.width/2 := by
    change x.center=_ at xc
    rw [xc,aEq]
    exact center deg (by decide : 0<1) hQ hr family pv
  have bCenter : |z.center| ≤ 8*(N.size:ℝ)^11*z.width/2 := by
    change z.center=_ at zc
    rw [zc,a'Eq]
    exact center deg (by decide : 0<1) hQ hr family pw
  obtain ⟨left,right⟩ := Wave3GMainRetimedPairAt.dividedUnit P unit unit'
  let read := (test o.ask).read
  have read1 (m : ℕ) : |read m| ≤ 1 := by
    have unit := (test o.ask).unit m
    exact abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans unit.1,unit.2⟩
  let U := (2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1
  have marginA : (workScale N+rootScale N*levelY e')/10 ≤ 
    15*log (A v)-33*log (((h v*k:ℕ):ℝ)/τ)-15*log (PhysicalProgressionMargin.parent (test o.ask):ℝ) := by
    rw [show PhysicalProgressionMargin.parent (test o.ask)=1 from rfl,Nat.cast_one,log_one,mul_zero,sub_zero]
    exact aMargin
  have marginB : (workScale N+rootScale N*levelY e')/10 ≤ 
    15*log (A w)-33*log (((h w*k:ℕ):ℝ)/τ)-15*log (PhysicalProgressionMargin.parent (test o.ask):ℝ) := by
    rw [show PhysicalProgressionMargin.parent (test o.ask)=1 from rfl,Nat.cast_one,log_one,mul_zero,sub_zero]
    exact bMargin
  obtain ⟨l1,u1⟩ := aAxis.outer o.edge o.edgeBounds.1 o.edgeBounds.2
  obtain ⟨l2,u2⟩ := bAxis.outer o.edge o.edgeBounds.1 o.edgeBounds.2
  have nearAt := near B P.geom n e e' P.root P.input deg P.sigmaEq fit left right aCenter bCenter o o
  dsimp only at nearAt
  rw [hEq,h'Eq,aEq,a'Eq] at nearAt
  have nb := (nearAt yLow yHigh hN h'N kN kLog a13 b13 l1 u1 l2 u2 pLog marginA marginB aFloor bFloor).1
  have bound := transfer deg big f P read read read1 read1 (d v) (d w) (8*(U^2+2)*d v*d w) aFloor bFloor nb
  have D0 : 0  ≤  D N := zero_le_one.trans geo.1
  have one : (D N)^(-8*IntegerInputScales.B N) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos geo.1 (by
      have h : 0 ≤ IntegerInputScales.B N := by unfold IntegerInputScales.B; positivity
      linarith only [h])
  constructor
  · have pay := mul_le_mul_of_nonneg_left one (mul_nonneg ((exp_pos _).le.trans aFloor) ((exp_pos _).le.trans bFloor))
    exact bound.trans ((add_le_add_right pay _).trans_eq (by ring))
  · intro apart
    have av : P.geom.a=(v.1:ℤ) := congrArg Prod.fst P.lv
    have bv : P.geom.b=(v.2:ℤ) := congrArg Prod.snd P.lv
    have aw : P.geom.A=(w.1:ℤ) := congrArg Prod.fst P.rv
    have bw : P.geom.B=(w.2:ℤ) := congrArg Prod.snd P.rv
    have angle : 1/(ShortDescent.angleBins N:ℝ) ≤ |(P.geom.A:ℝ)/P.geom.B-(P.geom.a:ℝ)/P.geom.b| := by
      simpa only [av,bv,aw,bw,Int.cast_natCast] using apart
    have aStrip : |(P.geom.a:ℝ)/P.geom.b| ≤ 11/12 := by
      rw [av,bv,Int.cast_natCast,Int.cast_natCast,abs_of_nonneg (FifthChildPairAtSearch.strip pv).2.1]
      exact (FifthChildPairAtSearch.strip pv).2.2
    have bStrip : |(P.geom.A:ℝ)/P.geom.B| ≤ 11/12 := by
      rw [aw,bw,Int.cast_natCast,Int.cast_natCast,abs_of_nonneg (FifthChildPairAtSearch.strip pw).2.1]
      exact (FifthChildPairAtSearch.strip pw).2.2
    have kY := (log_le_log (Nat.cast_pos.mpr kp) ((le_div_iff₀ τp).mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) τ1))).trans kLog
    have A1 := (show (1:ℝ) ≤ ⌊A v⌋₊ by exact_mod_cast (show 1 ≤ ⌊A v⌋₊ by omega)).trans (Nat.floor_le aPos.le)
    have B1 := (show (1:ℝ) ≤ ⌊A w⌋₊ by exact_mod_cast (show 1 ≤ ⌊A w⌋₊ by omega)).trans (Nat.floor_le bPos.le)
    have margin (m : ℝ) (h : (workScale N+rootScale N*levelY e')/10 ≤ m) :
        (workScale N+rootScale N*levelY e')/20 ≤ m := by
      have y0 : 0 ≤ levelY e' := by linarith only [yLow,time]
      have R0 : 0 ≤ rootScale N := rpow_nonneg D0 _
      have work0 : 0 ≤ workScale N := mul_nonneg R0 H0
      linarith only [h,work0,mul_nonneg R0 y0]
    have mA : (workScale N+rootScale N*levelY e')/20 ≤ 
      15*log (A v)-33*log (((h v*k:ℕ):ℝ)/τ)-15*log (PhysicalProgressionMargin.parent (test o.ask):ℝ) :=
        margin _ marginA
    have mB : (workScale N+rootScale N*levelY e')/20 ≤ 
      15*log (A w)-33*log (((h w*k:ℕ):ℝ)/τ)-15*log (PhysicalProgressionMargin.parent (test o.ask):ℝ) :=
        margin _ marginB
    have volume := vol (B:=B) P.geom n e e' P.root P.input (Wave3GMainRetimedPairAt.fieldForm f P) o o deg fit P.sigmaEq
    dsimp only at volume
    rw [hEq,h'Eq,aEq,a'Eq] at volume
    rw [hEq] at left
    rw [h'Eq] at right
    rw [aEq] at aCenter
    rw [a'Eq] at bCenter
    obtain ⟨G,G',gx,gy,gr,gr',gj,gj',unit,estimate⟩ :=
      volume yLow yHigh hN h'N kN kY left right aStrip bStrip angle aCenter bCenter A1 B1 pLog aAxis bAxis mA mB
    have unitL (m : ℕ) : |score N n e' (h v) (A v) o.ask m| ≤ 1 := by
      simpa only [score,gx,gy,gr,gr',gj,gj'] using (unit m).1
    have unitR (m : ℕ) : |score N n e' (h w) (A w) o.ask m| ≤ 1 := by
      simpa only [score,gx,gy,gr,gr',gj,gj'] using (unit m).2
    let F := score N n e' (h v) (A v) o.ask
    let G₀ := score N n e' (h w) (A w) o.ask
    let ideal := FibreWeights.conditioned (CoefficientLaw.raw P.geom.σ) (target (n:=n) P.geom)
      (allowed P.geom n P.root) (tests P.geom n P.root P.input F G₀)
    have signed : |ideal| ≤ 
      74*(SignedPhysicalPlane.bound o.ask N ⌊A v⌋₊ (h v) C (power 2048) (32*257*L N)*
        SignedPhysicalPlane.bound o.ask N ⌊A w⌋₊ (h w) C (power 2048) (32*257*L N))*
        (D N)^(-8*IntegerInputScales.B N)+3*exp (-(100*H N)) := by
      simpa only [ideal,F,G₀,score,gx,gy,gr,gr',gj,gj'] using estimate
    have est := normalize e' e' ⌊A v⌋₊ ⌊A w⌋₊ (h v) (h w) o.ask o.ask ideal hN h'N aFloor bFloor signed
    have est' := transfer deg big f P F G₀ unitL unitR (d v) (d w) _ aFloor bFloor est
    exact est'.trans (by
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_left combine (mul_nonneg ((exp_pos _).le.trans aFloor) ((exp_pos _).le.trans bFloor)))

end MainTenSourcePairTestCm

#print axioms MainTenSourcePairTestCm.pair
