/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideSignedVolumeCm
public import RetimedWideCroppedAxisCm
public import RetimedWideOctaveAxisCm
public import RetimedWideOctaveReferenceCm
public import Wave3GMainRetimedFarPair
public import RetimedWideSeparatedTransferCm
public import RetimedWidePairGeometryCm
public import PhysicalAuxiliaryBaseCenter
import all PhysicalAuxiliaryBaseCenter

@[expose] public section

/-! The separated Gaussian projection on the same finite wide
coefficient tape, with the requested parent-octave test. -/
noncomputable section
namespace RetimedWideOctaveFarCm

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

theorem far (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B W Yc dc K : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (geom : Window B W Yc) (cutDegree : 0<dc) (cap : 0≤K) {η : ℝ} (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ n q p y e₀ P : ℕ,
      let d := degreeRate B
      let M := height d N
      let V := alphabet d W N
      let e := bits dc Yc N
      n+2=degree d N → 0<p → N.Coprime p → (q=1 ∨ q.Prime ∧ 2<q) →
      log (q:ℝ)≤K*H N → (∀ l : ℕ, l.Prime → l≤y → ¬l∣N) →
      (∀ l : ℕ,0<l → l≤2^e₀ → log (l:ℝ)≤K*H N ∧ log (l:ℝ)≤7*levelY e) →
      exp (η*H N)≤(P:ℝ) → ∀ lower : 2^e≤P,∀ upper : 2*P≤2^e₀,
      ∀ (F : Polynomial (ZMod 2)), F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n M F), ∀ Q∈fieldPrimes M, ∀ r∈offsets M,
      ∀ s : ZMod q, (q=1 ∨ admissible q Q r s) →
      let o : Mode e₀ e 1 (by norm_num) := .octave P (fun _=>1) lower upper (fun _ _=>⟨le_rfl,le_rfl⟩)
      let f := base.form Q r
      let points := AuxiliaryTaggedPoints.points q p y M V Q r s
      ∀ v∈points, ∀ w∈points, v≠w →
      1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      let X := AuxiliaryPointDensity.radius d N q Q r v
      let X' := AuxiliaryPointDensity.radius d N q Q r w
      let h := (FifthSourceUnit.step Q r v).natAbs
      let h' := (FifthSourceUnit.step Q r w).natAbs
      let a := ref o.ask ⌊X⌋₊ h
      let b := ref o.ask ⌊X'⌋₊ h'
      (∀ z, |Wave3GMainRetimedFarPair.score N n e h X o.ask z|≤1 ∧ |Wave3GMainRetimedFarPair.score N n e h' X' o.ask z|≤1) ∧
      |AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s (fun x =>
        Wave3GMainRetimedFarPair.score N n e h X o.ask (FifthChildPointCase.value q Q r f v x) *
        Wave3GMainRetimedFarPair.score N n e h' X' o.ask (FifthChildPointCase.value q Q r f w x))|≤
        a*b*((D N)^(-8*IntegerInputScales.B N+800001)+(D N)^(-8*IntegerInputScales.B N)) := by
  let δ := degreeRate B
  have dp : 0<δ := by unfold δ degreeRate; positivity
  have du : δ<2 := by unfold δ degreeRate; linarith only [hi]
  have wp := ((by norm_num : (0:ℝ)<95/100).trans_le lo).trans_le geom.wide
  obtain ⟨C,C0,volume⟩ := RetimedWideSignedVolumeCm.signed_volume rh grh δ W dp du wp 1 (by norm_num)
  filter_upwards [volume,RetimedWideCroppedAxisCm.at_site rh lo hi geom cutDegree cap,
    RetimedWideOctaveAxisCm.at_site rh lo hi geom cutDegree cap,
    RetimedWideOctaveReferenceCm.lower rh (Link1AcceptedClosure.production_character_grh grh) ηp cap,
    RetimedWideSeparatedTransferCm.finite_pair C C0 dp.le cap,
    RetimedWidePairGeometryCm.actual lo geom cutDegree (K:=K),
    PhysicalAuxiliaryBaseCenter.center δ dp du, LateAuxiliaryWeightedSieve.space δ δ W dp dp wp,
    timeTop.eventually_gt_atTop 0,scaleTop.eventually_ge_atTop 0] with N volume axis octave reference transfer pair center space Hpos rootPos
  intro n q p y e₀ P d M V e deg pp tag kind qcap rough parents exponent lower upper F mon irr degreeF base Q hQ r hr s admiss
    o f points v hv w hw diff apart X X' h h' a b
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
  have axisAt {u : ℕ×ℕ} (point : PointData q (max y p) M V Q r s u) :=
    axis q (FifthSourceUnit.step Q r u).natAbs u.2 ((u.1:ℝ)/u.2) qp
      (Int.natAbs_pos.mpr (stepPositive point).ne') (AuxiliaryOriginalPair.stepLower point)
      (by exact_mod_cast stepBound point) (FifthChildPairAtSearch.strip point).1
      (by exact_mod_cast denominatorLe point.denominator) (FifthChildPairAtSearch.strip point).2.1
      ((FifthChildPairAtSearch.strip point).2.2.trans (by norm_num)) qcap
  obtain ⟨yL,yU,hN,Xone,kBound,_leftPlain⟩ := axisAt vv
  obtain ⟨_,_,h'N,X'one,_,_rightPlain⟩ := axisAt ww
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
  have pLog (p : ℕ) (pp : 0<p) (hi : p≤2^e₀) : log (p:ℝ)≤7*Y := (parents p pp hi).2
  have Ppos : 0<P := (Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lower
  have Plim : P≤2^e₀ := (Nat.le_mul_of_pos_left P (by decide : 0<2)).trans upper
  have pBound := (parents P Ppos Plim).1
  have spectralLeft := specL P Ppos pBound
  have spectralRight := specR P Ppos pBound
  have axes {u : ℕ×ℕ} (point : PointData q (max y p) M V Q r s u) :=
    octave q (FifthSourceUnit.step Q r u).natAbs u.2 ((u.1:ℝ)/u.2) e₀ qp
      (Int.natAbs_pos.mpr (stepPositive point).ne') (AuxiliaryOriginalPair.stepLower point)
      (by exact_mod_cast stepBound point) (FifthChildPairAtSearch.strip point).1
      (denominatorLe point.denominator) (FifthChildPairAtSearch.strip point).2.1
      ((FifthChildPairAtSearch.strip point).2.2.trans (by norm_num)) qcap
      (fun P pos lim => (parents P pos lim).1)
  have leftAxis : Wave3GMainRetimedIdealPair.AxisBounds N e₀ e X := axes vv
  have rightAxis : Wave3GMainRetimedIdealPair.AxisBounds N e₀ e X' := axes ww
  have stateSpace : 0≤workScale N+rootScale N*Y := by
    exact add_nonneg (mul_nonneg rootPos Hpos.le) (mul_nonneg rootPos Ypos.le)
  have strict : (workScale N+rootScale N*Y)/20 ≤
      15*log X-33*log (((input.h.natAbs*root.k.natAbs:ℕ):ℝ)/sinAngle g n)-15*log (P:ℝ) := by
    have half := (div_le_div_of_nonneg_left stateSpace (by norm_num) (by norm_num :
      (10:ℝ)≤20)).trans spectralLeft
    simpa only [MainInternalSpectralPair.price, Nat.cast_mul, mul_div_assoc] using half
  have strict' : (workScale N+rootScale N*Y)/20 ≤
      15*log X'-33*log (((input.h'.natAbs*root.k.natAbs:ℕ):ℝ)/sinAngle g n)-15*log (P:ℝ) := by
    have half := (div_le_div_of_nonneg_left stateSpace (by norm_num) (by norm_num :
      (10:ℝ)≤20)).trans spectralRight
    simpa only [MainInternalSpectralPair.price, Nat.cast_mul, mul_div_assoc] using half
  have printed := volume g n e₀ e root input shape o o deg gw σ
    yL yU (hv1.symm ▸ hN) (hw1.symm ▸ h'N) kN kLog xv yw sa sb gap
    (xeq.symm ▸ xc) (yeq.symm ▸ yc) (xeq.symm ▸ (by norm_num : (1:ℝ)≤2).trans Xone) (yeq.symm ▸ (by norm_num : (1:ℝ)≤2).trans X'one)
    pLog (xeq.symm ▸ leftAxis) (yeq.symm ▸ rightAxis)
    (xeq.symm ▸ strict) (yeq.symm ▸ strict')
  obtain ⟨G,G',gx,gy,gr,gr',gi,gi',both,volumeBound⟩ := printed
  have hpos : 0<h := Int.natAbs_pos.mpr (stepPositive vv).ne'
  have h'pos : 0<h' := Int.natAbs_pos.mpr (stepPositive ww).ne'
  have refL : exp (-H N)≤a := reference e₀ e P h X Xone hpos hN exponent pBound leftAxis lower upper
  have refR : exp (-H N)≤b := reference e₀ e P h' X' X'one h'pos h'N exponent pBound rightAxis lower upper
  dsimp only [x,y',j] at xeq yeq
  have asBuilt : ∀ z, |Wave3GMainRetimedFarPair.score N n e h X o.ask z|≤1 ∧
      |Wave3GMainRetimedFarPair.score N n e h' X' o.ask z|≤1 := by
    intro z
    simpa only [Wave3GMainRetimedFarPair.score,gx,gy,gr,gr',gi,gi',xeq,yeq,hv1,hw1] using both z
  let u := Wave3GMainRetimedFarPair.score N n e h X o.ask
  let t := Wave3GMainRetimedFarPair.score N n e h' X' o.ask
  let Z := fun c => u (FifthChildPointCase.value q Q r f v c) * t (FifthChildPointCase.value q Q r f w c)
  have unit (x : Fin (n+2)→ℤ) : |Z x|≤1 := by
    unfold Z
    rw [abs_mul]
    exact (mul_le_mul (asBuilt _).1 (asBuilt _).2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have same := RetimedWideSeparatedTransferCm.ideal_pair kind admiss f vv g root input av bv aw bw σ rq lv lw hv0 hw0 u t
  have estimated :
      |AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s Z|≤
        74*(SignedPhysicalPlane.bound o.ask N ⌊X⌋₊ h C (power 2048) (32*257*L N)*
          SignedPhysicalPlane.bound o.ask N ⌊X'⌋₊ h' C (power 2048) (32*257*L N))*
          (D N)^(-8*IntegerInputScales.B N)+3*exp (-(100*H N)) := by
    rw [show AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s Z =
      FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root)
        (tests g n root input u t) from same]
    simpa only [u,t,Wave3GMainRetimedFarPair.score,gx,gy,gr,gr',gi,gi',xeq,yeq,hv1,hw1] using volumeBound
  exact ⟨asBuilt, transfer deg qcap kind f s admiss ⌊X⌋₊ ⌊X'⌋₊ h h'
    o.ask o.ask Z unit hN h'N refL refR estimated⟩

end RetimedWideOctaveFarCm

#print axioms RetimedWideOctaveFarCm.far
