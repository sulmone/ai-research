/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideSignedVolumeCm
public import RetimedWideCroppedAxisCm
public import RetimedWideSeparatedTransferCm
public import RetimedWidePairGeometryCm
public import PhysicalAuxiliaryBaseCenter
import all PhysicalAuxiliaryBaseCenter

@[expose] public section

/-! The retimed wide separated-pair residual uses the actual tagged
rational points, common coefficient projection and finite tape law. -/
noncomputable section
namespace RetimedWideSeparatedResidualCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid
open OriginalUniformSignedScales PhysicalPointTest
open PhysicalGeometricCells PhysicalSignedPartition
open OriginalUniformCellGeometry (radialCount)
open OriginalMainCalibration (Mode)
open CoefficientCellLaw (tests)
open RetimedWideGeometryCm (degreeRate)
open RetimedWideOrdinaryGeometryCm (Window)
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open ActualFieldDegree
open scoped Classical Topology

set_option maxRecDepth 22000
set_option maxHeartbeats 9000000

def residual (d : ℝ) (N e h : ℕ) (X : ℝ) : ℕ → ℝ :=
  let r := exp (-(printedMeshCost N 100 (degree d N)))
  let J := radialCount X r (X/(((2^e:ℕ):ℝ)^(256:ℝ)))
  SinglePointResidual.read (.ordinary (e:=e)) h N J 2 X r

theorem far (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B W Yc dc K : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (geom : Window B W Yc) (cutDegree : 0<dc) (cap : 0≤K) :
    ∀ᶠ N : ℕ in atTop, ∀ n q p y : ℕ,
      let d := degreeRate B
      let M := height d N
      let V := alphabet d W N
      let e := bits dc Yc N
      n+2=degree d N → 0<p → N.Coprime p → (q=1 ∨ q.Prime ∧ 2<q) →
      log (q:ℝ)≤K*H N → (∀ l : ℕ, l.Prime → l≤y → ¬l∣N) →
      ∀ (F : Polynomial (ZMod 2)), F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n M F), ∀ Q∈fieldPrimes M, ∀ r∈offsets M,
      ∀ s : ZMod q, (q=1 ∨ admissible q Q r s) →
      let f := base.form Q r
      let points := AuxiliaryTaggedPoints.points q p y M V Q r s
      ∀ v∈points, ∀ w∈points, v≠w →
      1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      let X := AuxiliaryPointDensity.radius d N q Q r v
      let X' := AuxiliaryPointDensity.radius d N q Q r w
      let h := (FifthSourceUnit.step Q r v).natAbs
      let h' := (FifthSourceUnit.step Q r w).natAbs
      let a := ref (.ordinary (e:=e)) ⌊X⌋₊ h
      let b := ref (.ordinary (e:=e)) ⌊X'⌋₊ h'
      (∀ z, |residual d N e h X z|≤1 ∧ |residual d N e h' X' z|≤1) ∧
      |AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s (fun x =>
        residual d N e h X (FifthChildPointCase.value q Q r f v x) *
        residual d N e h' X' (FifthChildPointCase.value q Q r f w x))|≤
        a*b*((D N)^(-8*IntegerInputScales.B N+800001)+(D N)^(-8*IntegerInputScales.B N)) := by
  let δ := degreeRate B
  have dp : 0<δ := by unfold δ degreeRate; positivity
  have du : δ<2 := by unfold δ degreeRate; linarith only [hi]
  have wp := ((by norm_num : (0:ℝ)<95/100).trans_le lo).trans_le geom.wide
  obtain ⟨C,C0,volume⟩ := RetimedWideSignedVolumeCm.signed_volume rh grh δ W dp du wp 1 (by norm_num)
  filter_upwards [volume,RetimedWideCroppedAxisCm.at_site rh lo hi geom cutDegree cap,
    RetimedWideSeparatedTransferCm.finite_pair C C0 dp.le cap,
    RetimedWidePairGeometryCm.actual lo geom cutDegree (K:=K),
    PhysicalAuxiliaryBaseCenter.center δ dp du, LateAuxiliaryWeightedSieve.space δ δ W dp dp wp,
    timeTop.eventually_gt_atTop 0,scaleTop.eventually_ge_atTop 0] with N volume axis transfer pair center space Hpos rootPos
  intro n q p y d M V e deg pp tag kind qcap rough F mon irr degreeF base Q hQ r hr s admiss
    f points v hv w hw diff apart X X' h h' a b
  obtain ⟨g,root,input,left,right,σ,gw,rq,lv,lw,hv0,hw0,rootBase,pricePos,priceCap,specL,specR⟩ :=
    pair n q p y Q r pp kind qcap hQ hr s admiss f v hv w hw diff
  have qp : 0<q := kind.elim (fun eq=>eq ▸ (by decide)) (fun x=>x.1.pos)
  have vv : PointData q (max y p) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hv)
  have ww : PointData q (max y p) M V Q r s w := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hw)
  have av : g.a = (v.1:ℤ) := congrArg Prod.fst left
  have bv : g.b = (v.2:ℤ) := congrArg Prod.snd left
  have aw : g.A = (w.1:ℤ) := congrArg Prod.fst right
  have bw : g.B = (w.2:ℤ) := congrArg Prod.snd right
  have hv1 : input.h.natAbs=h := congrArg Int.natAbs hv0
  have hw1 : input.h'.natAbs=h' := congrArg Int.natAbs hw0
  have qNat : root.q.natAbs=q := by rw [rq]; rfl
  let shape := FifthSourceUnit.fixedField g root input f Q r v w left right lv lw hv0 hw0
  let j := PhysicalPairOmission.zeroTag g n root
  let x := PhysicalCoefficientGrid.X g n root input j
  let y' := PhysicalCoefficientGrid.Y g n root input j
  have xeq : 8*(N.size:ℝ)^11*x.width=X := by
    have eq := (PhysicalAuxiliaryVolumeCore.leftAxisRadius δ N n g root input j deg σ).1.symm
    simpa only [x,X,AuxiliaryPointDensity.radius,qNat,hv1,bv,av,Int.cast_natCast,Int.natAbs_natCast] using eq
  have yeq : 8*(N.size:ℝ)^11*y'.width=X' := by
    have eq := (PhysicalAuxiliaryVolumeCore.rightAxisRadius δ N n g root input j deg σ).1.symm
    simpa only [y',X',AuxiliaryPointDensity.radius,qNat,hw1,bw,aw,Int.cast_natCast,Int.natAbs_natCast] using eq
  obtain ⟨anchor,digits,bits,eval,poly⟩ := base.valid Q hQ r hr
  change FifthWindowCase.baseForm 2 f=F at poly
  have common {u : ℕ×ℕ} (point : PointData q (max y p) M V Q r s u) (mem : u ∈ points) :
      IsCoprime (FieldIncidences.evaluation f u) (FifthSourceIdealPair.multiplier Q r u) := by
    exact FifthChildPointCase.unitOfCoprimeHeight space.2 hQ s point f
      (AuxiliaryTaggedPoints.coprimeHeight s pp tag rough mem) eval
      (FifthSourceUnit.binaryParity f u point.primitive (by omega) (by rwa [poly]) (by rwa [poly]) (by rwa [poly]))
  have xv := FifthSourceUnit.dividedUnit input.base₁
    (show IsCoprime input.F input.h by rw [lv,hv0]; exact (common vv hv).neg_right)
  have yw := FifthSourceUnit.dividedUnit input.base₂
    (show IsCoprime input.F' input.h' by rw [lw,hw0]; exact (common ww hw).neg_right)
  have pOne : log ((1:ℕ):ℝ) ≤ K*H N := by rw [Nat.cast_one,log_one]; positivity
  have axisAt {u : ℕ×ℕ} (point : PointData q (max y p) M V Q r s u) :=
    axis q (FifthSourceUnit.step Q r u).natAbs u.2 ((u.1:ℝ)/u.2) qp
      (Int.natAbs_pos.mpr (stepPositive point).ne') (AuxiliaryOriginalPair.stepLower point)
      (by exact_mod_cast stepBound point) (FifthChildPairAtSearch.strip point).1
      (by exact_mod_cast denominatorLe point.denominator) (FifthChildPairAtSearch.strip point).2.1
      ((FifthChildPairAtSearch.strip point).2.2.trans (by norm_num)) qcap
  obtain ⟨yL,yU,hN,Xone,kBound,leftAxis⟩ := axisAt vv
  obtain ⟨_,_,h'N,X'one,_,rightAxis⟩ := axisAt ww
  let Y := levelY e
  have Ypos : 0<Y := (mul_pos (by norm_num : (0:ℝ)<47/50) Hpos).trans_le yL
  have det := fullDeterminantSize g n root V gw.le
  have kBound' : (root.k.natAbs:ℝ) ≤ 2*(V:ℝ)^2 := by
    have h := (Nat.le_mul_of_pos_left root.k.natAbs (Int.natAbs_pos.mpr root.qpos.ne')).trans det
    exact_mod_cast h
  obtain ⟨kN,kLog⟩ := kBound (root.k.natAbs) (Int.natAbs_pos.mpr (kNonzero g n root)) kBound'
  have xc : |x.center|≤X/2 := by
    change |(input.F:ℝ)/(root.q:ℝ)|≤_
    rw [rq,lv,Int.cast_natCast]
    change |(FieldIncidences.evaluation (FifthSourcePairCase.fixed n Q r (base.c Q r) (base.e Q r)) v:ℝ)/q|≤_
    rw [FifthSourcePairCase.evaluate,deg]
    exact center q (max y p) V Q r (base.c Q r) (base.e Q r) s v qp hQ hr vv
      (by rwa [←deg]) (by rwa [←deg]) bits
  have yc : |y'.center|≤X'/2 := by
    change |(input.F':ℝ)/(root.q:ℝ)|≤_
    rw [rq,lw,Int.cast_natCast]
    change |(FieldIncidences.evaluation (FifthSourcePairCase.fixed n Q r (base.c Q r) (base.e Q r)) w:ℝ)/q|≤_
    rw [FifthSourcePairCase.evaluate,deg]
    exact center q (max y p) V Q r (base.c Q r) (base.e Q r) s w qp hQ hr ww
      (by rwa [←deg]) (by rwa [←deg]) bits
  have sa : |(g.a:ℝ)/g.b|≤11/12 := by
    rw [av,bv]
    push_cast
    rw [abs_of_nonneg (FifthChildPairAtSearch.strip vv).2.1]
    exact (FifthChildPairAtSearch.strip vv).2.2
  have sb : |(g.A:ℝ)/g.B|≤11/12 := by
    rw [aw,bw]
    push_cast
    rw [abs_of_nonneg (FifthChildPairAtSearch.strip ww).2.1]
    exact (FifthChildPairAtSearch.strip ww).2.2
  have gap : 1/(ShortDescent.angleBins N:ℝ)≤|(g.A:ℝ)/g.B-(g.a:ℝ)/g.b| := by
    rw [av,bv,aw,bw]
    push_cast
    exact apart
  have pLog (p : ℕ) (pp : 0<p) (hi : p≤2^0) : log (p:ℝ)≤7*Y := by
    have upper : p≤1 := by simpa only [pow_zero] using hi
    have one : p=1 := by omega
    rw [one,Nat.cast_one,log_one]
    exact mul_nonneg (by norm_num) Ypos.le
  let mode : Mode 0 e 1 (by norm_num) := .ordinary
  have spectralLeft := specL 1 (by decide) pOne
  have spectralRight := specR 1 (by decide) pOne
  have stateSpace : 0≤workScale N+rootScale N*Y := by
    exact add_nonneg (mul_nonneg rootPos Hpos.le) (mul_nonneg rootPos Ypos.le)
  have strict : (workScale N+rootScale N*Y)/20 ≤
      15*log X-33*log (((input.h.natAbs*root.k.natAbs:ℕ):ℝ)/sinAngle g n)-15*log ((1:ℕ):ℝ) := by
    have half := (div_le_div_of_nonneg_left stateSpace (by norm_num) (by norm_num :
      (10:ℝ)≤20)).trans spectralLeft
    simpa only [MainInternalSpectralPair.price, Nat.cast_mul, Nat.cast_one, mul_div_assoc] using half
  have strict' : (workScale N+rootScale N*Y)/20 ≤
      15*log X'-33*log (((input.h'.natAbs*root.k.natAbs:ℕ):ℝ)/sinAngle g n)-15*log ((1:ℕ):ℝ) := by
    have half := (div_le_div_of_nonneg_left stateSpace (by norm_num) (by norm_num :
      (10:ℝ)≤20)).trans spectralRight
    simpa only [MainInternalSpectralPair.price, Nat.cast_mul, Nat.cast_one, mul_div_assoc] using half
  have printed := volume g n 0 e root input shape mode mode deg gw σ
    yL yU (hv1.symm ▸ hN) (hw1.symm ▸ h'N) kN kLog xv yw sa sb gap
    (xeq.symm ▸ xc) (yeq.symm ▸ yc) (xeq.symm ▸ (by norm_num : (1:ℝ)≤2).trans Xone) (yeq.symm ▸ (by norm_num : (1:ℝ)≤2).trans X'one)
    pLog (xeq.symm ▸ leftAxis) (yeq.symm ▸ rightAxis)
    (xeq.symm ▸ strict) (yeq.symm ▸ strict')
  obtain ⟨G,G',gx,gy,gr,gr',gi,gi',both,volumeBound⟩ := printed
  have rateEq : exp (-(966/1000:ℝ)*H N)≤a ∧ exp (-(966/1000:ℝ)*H N)≤b := by
    have baseAxis (X : ℝ) (Xone : 1≤X) (ax : Wave3GMainRetimedIdealPair.AxisBounds N 0 e X) :
        exp (-(966/1000:ℝ)*H N)≤ref (.ordinary (e:=e)) ⌊X⌋₊ h := by
      have fl : X/2 ≤ (⌊X⌋₊:ℝ) := by
        have t := Nat.lt_floor_add_one X
        by_cases many : 2≤X
        · linarith only [t,many]
        · have z : 1≤⌊X⌋₊ := Nat.le_floor (by simpa using Xone)
          have z' : (1:ℝ)≤(⌊X⌋₊:ℝ) := Nat.one_le_cast.mpr z
          linarith only [z',not_le.mp many]
      have yp : (1:ℝ)≤((2^e:ℕ):ℝ) := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
      have near : X/(2*(((2^e:ℕ):ℝ)^(256:ℝ)))≤(⌊X⌋₊:ℝ) :=
        (div_le_div_of_nonneg_left (zero_le_one.trans Xone) (by norm_num : (0:ℝ)<2)
          (le_mul_of_one_le_right (by norm_num : (0:ℝ)≤2) (one_le_rpow yp (by norm_num : (0:ℝ)≤256)))).trans fl
      exact (ax.cropped ⌊X⌋₊ 1 (by decide) (by decide) near (Nat.floor_le (zero_le_one.trans Xone))).2.2.2.2
    exact ⟨baseAxis X ((by norm_num : (1:ℝ)≤2).trans Xone) leftAxis,baseAxis X' ((by norm_num : (1:ℝ)≤2).trans X'one) rightAxis⟩
  have refL : exp (-H N)≤a :=
    (exp_le_exp.mpr (by linarith only [Hpos.le])).trans rateEq.1
  have refR : exp (-H N)≤b :=
    (exp_le_exp.mpr (by linarith only [Hpos.le])).trans rateEq.2
  have degreeR : (n:ℝ)+2=(degree δ N:ℝ) := by exact_mod_cast deg
  dsimp only [x,y',j] at xeq yeq
  have asBuilt : ∀ z, |residual δ N e h X z|≤1 ∧ |residual δ N e h' X' z|≤1 := by
    intro z
    simpa only [mode,Mode.ask,residual,gx,gy,gr,gr',gi,gi',xeq,yeq,hv1,hw1,degreeR] using both z
  let u := residual δ N e h X
  let t := residual δ N e h' X'
  let Z := fun c => u (FifthChildPointCase.value q Q r f v c) * t (FifthChildPointCase.value q Q r f w c)
  have unit (x : Fin (n+2)→ℤ) : |Z x|≤1 := by
    unfold Z
    rw [abs_mul]
    exact (mul_le_mul (asBuilt _).1 (asBuilt _).2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have same := RetimedWideSeparatedTransferCm.ideal_pair kind admiss f vv g root input av bv aw bw σ rq lv lw hv0 hw0 u t
  have estimated :
      |AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s Z|≤
        74*(SignedPhysicalPlane.bound (.ordinary (e:=e)) N ⌊X⌋₊ h C (power 2048) (32*257*L N)*
          SignedPhysicalPlane.bound (.ordinary (e:=e)) N ⌊X'⌋₊ h' C (power 2048) (32*257*L N))*
          (D N)^(-8*IntegerInputScales.B N)+3*exp (-(100*H N)) := by
    rw [show AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s Z =
      FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root)
        (tests g n root input u t) from same]
    simpa only [mode,Mode.ask,u,t,residual,gx,gy,gr,gr',gi,gi',xeq,yeq,hv1,hw1,degreeR] using volumeBound
  exact ⟨asBuilt, transfer deg qcap kind f s admiss ⌊X⌋₊ ⌊X'⌋₊ h h'
    (.ordinary (e:=e)) (.ordinary (e:=e)) Z unit hN h'N refL refR estimated⟩

end RetimedWideSeparatedResidualCm

#print axioms RetimedWideSeparatedResidualCm.far
