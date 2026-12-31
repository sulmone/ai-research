/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWidePositivePlaneCm
public import RetimedWideOrdinaryCroppedSizeCm
public import RetimedWideRootTransferCm
public import RetimedWideCroppedAxisCm
public import RetimedWideOctaveAxisCm
public import RetimedWideOctaveReferenceCm
public import RetimedWideSeparatedTransferCm
public import RetimedWidePairGeometryCm
public import PhysicalAuxiliaryBaseCenter
import all PhysicalAuxiliaryBaseCenter

@[expose] public section

/-! Positive two-point and one-point bounds on the actual finite
wide tape, at the requested parent-octave test. -/
noncomputable section
namespace RetimedWideOctavePositiveCm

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

theorem positivePair (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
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
      let X := AuxiliaryPointDensity.radius d N q Q r v
      let X' := AuxiliaryPointDensity.radius d N q Q r w
      let h := (FifthSourceUnit.step Q r v).natAbs
      let h' := (FifthSourceUnit.step Q r w).natAbs
      let a := ref o.ask ⌊X⌋₊ h
      let b := ref o.ask ⌊X'⌋₊ h'
      let U := (2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1
      |AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s (fun x =>
        (test o.ask).read (FifthChildPointCase.value q Q r f v x) *
        (test o.ask).read (FifthChildPointCase.value q Q r f w x))| ≤
        (8*(U^2+2)+1)*a*b ∧
      |AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s (fun x =>
        (test o.ask).read (FifthChildPointCase.value q Q r f v x))|≤
        (8*(U*(2*(N.size:ℝ)+3)+2)+1)*a := by
  let δ := degreeRate B
  have dp : 0<δ := by unfold δ degreeRate; positivity
  have du : δ<2 := by unfold δ degreeRate; linarith only [hi]
  have wp := ((by norm_num : (0:ℝ)<95/100).trans_le lo).trans_le geom.wide
  have yp := ((by norm_num : (0:ℝ)<95/100).trans_le lo).trans_le geom.cutoff
  filter_upwards [RetimedWidePositivePlaneCm.positivePair rh
      (Link1AcceptedClosure.production_character_grh grh) δ W dp du wp 1 (by norm_num),
    RetimedWideCroppedAxisCm.at_site rh lo hi geom cutDegree cap,
    RetimedWideOctaveAxisCm.at_site rh lo hi geom cutDegree cap,
    RetimedWideOctaveReferenceCm.lower rh (Link1AcceptedClosure.production_character_grh grh) ηp cap,
    RetimedWideOrdinaryCroppedSizeCm.endpoint,RetimedWideRootTransferCm.finite dp.le cap,
    RetimedWideRootTransferCm.guards dp.le cap,
    OriginalSignedRootTape.precisionRate 1 (by norm_num),IntegerInputScales.geometry,
    IntegerInputScales.schedule 2,
    RetimedWidePairGeometryCm.actual lo geom cutDegree (K:=K),
    PhysicalAuxiliaryBaseCenter.center δ dp du, LateAuxiliaryWeightedSieve.space δ δ W dp dp wp,
    (alphabetScale δ W dp wp).eventually (gt_mem_nhds (lt_add_of_pos_right W
      (by norm_num : (0:ℝ)<1/1000))),
    (alphabetScale dc Yc cutDegree yp).eventually (lt_mem_nhds (sub_lt_self Yc
      (by norm_num : (0:ℝ)<1/1000))),timeTop.eventually_ge_atTop 1] with
    N volume axis octave reference size transfer guards precision geo sched pair center space Vhi Ylo Hbig
  intro n q p y e₀ P d M V e deg pp tag kind qcap rough parents exponent lower upper F mon irr degreeF base Q hQ r hr s admiss
    o f points v hv w hw diff X X' h h' a b U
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
  obtain ⟨yL,yU,hN,Xone,kBound,leftAxis⟩ := axisAt vv
  obtain ⟨_,_,h'N,X'one,_,rightAxis⟩ := axisAt ww
  let Y := levelY e
  have Hpos : 0<H N := zero_lt_one.trans_le Hbig
  have Ypos : 0<Y := (mul_pos (by norm_num : (0:ℝ)<47/50) Hpos).trans_le yL
  have det := fullDeterminantSize g n root V gw.le
  have kBound' : (root.k.natAbs:ℝ) ≤ 2*(V:ℝ)^2 := by
    have h := (Nat.le_mul_of_pos_left root.k.natAbs (Int.natAbs_pos.mpr root.qpos.ne')).trans det
    exact_mod_cast h
  obtain ⟨kN,_kLog⟩ := kBound (root.k.natAbs) (Int.natAbs_pos.mpr (kNonzero g n root)) kBound'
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
  have Vpos : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have tailPrice : log (MainInternalSpectralPair.price g n root) ≤ 10*Y := by
    have vl : log (V:ℝ)≤(W+1/1000)*H N := ((div_lt_iff₀ Hpos).mp Vhi).le
    have yl : (Yc-1/1000)*H N≤Y := ((lt_div_iff₀ Hpos).mp Ylo).le
    have angle := log_le_log pricePos priceCap
    rw [log_mul (by norm_num) (pow_pos Vpos _).ne',log_pow] at angle
    norm_num only [Nat.cast_ofNat] at angle
    have log8 : log (8:ℝ)≤3 := by
      rw [show (8:ℝ)=2^3 by norm_num,log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have vLarge := (div_le_iff₀ yp).mp geom.upper
    have dLo : (57/40:ℝ)≤δ := by dsimp [δ,degreeRate]; linarith only [lo]
    have wMin := mul_le_mul_of_nonneg_right dLo wp.le
    have wMax : 2*(W+1/1000)+3≤10*(Yc-1/1000) := by
      dsimp only [RetimedWideOrdinaryGeometryCm.numerator] at vLarge
      have yMin := lo.trans geom.cutoff
      linarith only [vLarge,wMin,one_div_nonneg.mpr dp.le,yMin]
    have lift := mul_le_mul_of_nonneg_right wMax Hpos.le
    linarith only [vl,yl,angle,log8,lift,Hbig]
  have pLog (p : ℕ) (pp : 0<p) (hi : p≤2^e₀) : log (p:ℝ)≤7*Y := (parents p pp hi).2
  have Ppos : 0<P := (Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lower
  have Plim : P≤2^e₀ := (Nat.le_mul_of_pos_left P (by decide : 0<2)).trans upper
  have pBound := (parents P Ppos Plim).1
  have spectralLeft := specL P Ppos pBound
  have spectralRight := specR P Ppos pBound
  have strict : (workScale N+rootScale N*Y)/10 ≤
      15*log X-33*log (((input.h.natAbs*root.k.natAbs:ℕ):ℝ)/sinAngle g n)-15*log (P:ℝ) := by
    simpa only [MainInternalSpectralPair.price, Nat.cast_mul, mul_div_assoc] using spectralLeft
  have strict' : (workScale N+rootScale N*Y)/10 ≤
      15*log X'-33*log (((input.h'.natAbs*root.k.natAbs:ℕ):ℝ)/sinAngle g n)-15*log (P:ℝ) := by
    simpa only [MainInternalSpectralPair.price, Nat.cast_mul, mul_div_assoc] using spectralRight
  obtain ⟨_,sizeX,_,_,_,_⟩ := size e h X yL Xone leftAxis
  obtain ⟨_,sizeX',_,_,_,_⟩ := size e h' X' yL X'one rightAxis
  have axes {u : ℕ×ℕ} (point : PointData q (max y p) M V Q r s u) :=
    octave q (FifthSourceUnit.step Q r u).natAbs u.2 ((u.1:ℝ)/u.2) e₀ qp
      (Int.natAbs_pos.mpr (stepPositive point).ne') (AuxiliaryOriginalPair.stepLower point)
      (by exact_mod_cast stepBound point) (FifthChildPairAtSearch.strip point).1
      (denominatorLe point.denominator) (FifthChildPairAtSearch.strip point).2.1
      ((FifthChildPairAtSearch.strip point).2.2.trans (by norm_num)) qcap
      (fun P pos lim => (parents P pos lim).1)
  have leftBand : Wave3GMainRetimedIdealPair.AxisBounds N e₀ e X := axes vv
  have rightBand : Wave3GMainRetimedIdealPair.AxisBounds N e₀ e X' := axes ww
  obtain ⟨il,iu⟩ := leftBand.outer o.edge o.edgeBounds.1 o.edgeBounds.2
  obtain ⟨jl,ju⟩ := rightBand.outer o.edge o.edgeBounds.1 o.edgeBounds.2
  have hpos : 0<h := Int.natAbs_pos.mpr (stepPositive vv).ne'
  have h'pos : 0<h' := Int.natAbs_pos.mpr (stepPositive ww).ne'
  have refL : exp (-H N)≤a := reference e₀ e P h X Xone hpos hN exponent pBound leftBand lower upper
  have refR : exp (-H N)≤b := reference e₀ e P h' X' X'one h'pos h'N exponent pBound rightBand lower upper
  have printed := volume g n e₀ e root input deg σ gw xv yw (xeq.symm ▸ xc) (yeq.symm ▸ yc)
    o o yL yU (hv1.symm ▸ hN) (hw1.symm ▸ h'N) kN tailPrice
    (xeq.symm ▸ sizeX) (yeq.symm ▸ sizeX')
    (xeq.symm ▸ il) (xeq.symm ▸ iu) (yeq.symm ▸ jl) (yeq.symm ▸ ju)
    pLog (xeq.symm ▸ strict) (yeq.symm ▸ strict')
    (xeq.symm ▸ hv1.symm ▸ refL) (yeq.symm ▸ hw1.symm ▸ refR)
  let u := (test o.ask).read
  let Z := fun c => u (FifthChildPointCase.value q Q r f v c) * u (FifthChildPointCase.value q Q r f w c)
  have unit (x : Fin (n+2)→ℤ) : |Z x|≤1 := by
    unfold Z
    rw [abs_mul]
    have lim (z : ℕ) : |u z|≤1 := by
      obtain ⟨lo',hi'⟩ := (test o.ask).unit z
      exact (abs_of_nonneg lo').symm ▸ hi'
    exact (mul_le_mul (lim _) (lim _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have same := RetimedWideSeparatedTransferCm.ideal_pair kind admiss f vv g root input av bv aw bw σ rq lv lw hv0 hw0 u u
  dsimp only [x,y',j] at xeq yeq
  have ideal : |AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s Z|≤8*(U^2+2)*a*b := by
    rw [show AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s Z =
      FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root)
        (tests g n root input u u) from same]
    simpa only [u,a,b,U,xeq,yeq,hv1,hw1] using printed.1
  have tiny := precision q qp (guards q qp qcap).2.2.1 (exp (-H N)) (by simp)
  have small : (D N)^(-8*IntegerInputScales.B N)≤1 := rpow_le_one_of_one_le_of_nonpos geo.1
    (by linarith only [sched.2.2.2.2.1])
  have paid : 16*(q:ℝ)*exp (-(N.size:ℝ)^10)≤(exp (-H N))^2 :=
    tiny.trans ((mul_le_mul_of_nonneg_left small (sq_nonneg (exp (-H N)))).trans_eq (mul_one _))
  have transferBound (G : (Fin (n+2)→ℤ)→ℝ) (unitG : ∀ x, |G x|≤1) :
      |AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s G|≤
        (exp (-H N))^2+|AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s G| := by
    have diff := (transfer n q Q r deg qcap kind f s admiss G unitG).2.2
    have compared := abs_sub_le (AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s G)
      (AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s G) 0
    simp only [sub_zero] at compared
    exact compared.trans (add_le_add (diff.trans paid) le_rfl)
  have refProd : (exp (-H N))^2≤a*b := by
    rw [pow_two]
    exact mul_le_mul refL refR (exp_pos _).le ((exp_pos _).le.trans refL)
  refine ⟨(transferBound Z unit).trans ((add_le_add refProd ideal).trans_eq (by ring)),?_⟩
  let G := fun c => u (FifthChildPointCase.value q Q r f v c)
  have unitG (c : Fin (n+2)→ℤ) : |G c|≤1 := by
    obtain ⟨pos,hi⟩ := (test o.ask).unit (FifthChildPointCase.value q Q r f v c)
    exact (abs_of_nonneg pos).symm ▸ hi
  have same' := RetimedWideSeparatedTransferCm.ideal_pair kind admiss f vv g root input av bv aw bw σ rq lv lw hv0 hw0 u (fun _=>1)
  have idealG : |AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s G|≤
      8*(U*(2*(N.size:ℝ)+3)+2)*a := by
    have literal : AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s G =
        FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root)
          (tests g n root input u (fun _=>1)) := by
      simpa only [G,mul_one] using same'
    rw [literal]
    simpa only [u,a,U,xeq,hv1] using printed.2
  have refSingle : (exp (-H N))^2≤a := by
    rw [pow_two]
    exact (mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.mpr (by linarith only [Hpos]))).trans refL
  exact (transferBound G unitG).trans ((add_le_add refSingle idealG).trans_eq (by ring))

end RetimedWideOctavePositiveCm

#print axioms RetimedWideOctavePositiveCm.positivePair
