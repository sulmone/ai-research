/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPairPlaneTransfer
import all Wave3GAncestorPlaneLaw

@[expose] public section

noncomputable section
namespace Wave3GPhysicalPairLaw

open Real GaussianFibres GaussianMarginals CoefficientFibres EvaluationPlane KernelSmoothing
open Wave3GProjectedGridIntegral Wave3GAncestorPlaneLaw Wave3GPhysicalAxes
open Wave3GAncestorReindex Wave3GAncestorCofactor
open FifthSourceIdealPair (multiplier)
open Wave3GScalarProgression (cofactor)
open PairGeometry (det)
open scoped Classical RealInnerProductSpace
open private represent from Wave3GAncestorPlaneLaw
set_option maxHeartbeats 3900000
set_option maxRecDepth 15000

/-- A two-site model bound transfers to the actual divided score on the
same exact source fibre. Every grid evaluation is the same literal integer
as the algorithm reads after the activated prime and content divisions. -/
theorem actual {n Q r q : ℕ} [Fact q.Prime]
    (f : FieldIncidences.Form (n+3)) (v w z : FieldIncidences.Point)
    (vb : 0<v.2) (wb : 0<w.2) (zb : 0<z.2) (vp : v.1.Coprime v.2) (wp : w.1.Coprime w.2) (zp : z.1.Coprime z.2)
    (vUnit : v.2.Coprime q) (wUnit : w.2.Coprime q) (zUnit : z.2.Coprime q)
    (wSame : FieldIncidences.slope q w=FieldIncidences.slope q v)
    (zSame : FieldIncidences.slope q z=FieldIncidences.slope q v)
    (vStep : multiplier Q r v≠0) (wStep : multiplier Q r w≠0) (zStep : multiplier Q r z≠0)
    (distinct : det w.1 w.2 z.1 z.2≠0)
    (c : Fin (n+3)→ℤ)
    (tag : q∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c).natAbs)
    (gL gR : ℤ) (gL0 : gL≠0) (gR0 : gR≠0)
    (s W M err : ℝ) (s1 : 1≤s) (Wpos : 0<W) (err0 : 0≤err)
    (u u' : ℕ→ℝ) (u1 : ∀i,|u i|≤1) (u1' : ∀i,|u' i|≤1) :
    let P := primitive v vb vp
    let L := primitive w wb wp
    let R := primitive z zb zp
    let dL := multiplier Q r w*(determinant v w/(q:ℤ))
    let dR := multiplier Q r z*(determinant v z/(q:ℤ))
    let aL := Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w c/(q:ℤ)
    let aR := Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f z c/(q:ℤ)
    let Dₗ := (q:ℤ)*gL
    let Dᵣ := (q:ℤ)*gR
    let k := (det w.1 w.2 z.1 z.2).natAbs
    let m := (dL/gL).natAbs*k
    let m' := (dR/gR).natAbs*k
    let C := (PairGeometry.slope L.u L.v z.1 z.2)^(n+1)
    let U := axis (n+1) v
    let V := remove U (axis (n+1) w)
    let R' := remove U (axis (n+1) z)
    let tL := stretch (n+1) Q r w/(Dₗ:ℝ)
    let tR := stretch (n+1) Q r z/(Dᵣ:ℝ)
    let sgL := tL/|tL|
    let sgR := tR/|tR|
    let τ := sine V R'
    let ρ := sgL*sgR*correlation V R'
    let e₁ := thetaError (s/sqrt ((P.a:ℝ)^2+(P.b:ℝ)^2))
    let e₃ := thetaError (s/W)
    let lo := (1-e₃)^n/(1+e₁)^(n+2)
    let hi := (1+e₃)^n/(1-e₁)^(n+2)
    gL∣aL → gR∣aR → gL∣dL → gR∣dR → dL/gL≠0 → dR/gR≠0 →
    Wave3GTripleKernel.separate P L → Wave3GTripleKernel.separate P R →
    Wave3GTripleKernel.separate L R →
    Wave3GTriplePlane.slope P≠Wave3GTriplePlane.slope L →
    Wave3GTriplePlane.slope P≠Wave3GTriplePlane.slope R →
    Wave3GTriplePlane.slope L≠Wave3GTriplePlane.slope R →
    |Wave3GTriplePlane.slope P|≤1 → |Wave3GTriplePlane.slope L|≤1 →
    (∀i,‖Wave3GTripleMass.basis n P L R i‖≤W) → e₃<1 → e₁<1 → hi/lo-1≤err →
    ∀(x : Coordinate k m) (y : Coordinate k m'),
    (∀j,x.origin j=aL/gL+(dL/gL)*j.val) →
    (∀j,y.origin j=aR/gR+(dR/gR)*(C*j.val)) →
    x.center=(FieldIncidences.evaluation f w:ℝ)/Dₗ+tL*(coefficient U (axis (n+1) w)*⟪U,coefficientVector c⟫) →
    y.center=(FieldIncidences.evaluation f z:ℝ)/Dᵣ+tR*(coefficient U (axis (n+1) z)*⟪U,coefficientVector c⟫) →
    x.width=s*|tL| *‖V‖ → y.width=s*|tR| *‖R'‖ →
    thetaError (1*x.width/m)≤1/2 → thetaError (τ*y.width/m')≤1/2 →
    |FibreWeights.mean (fun j : Tag k => joint (x.axis j.1) (y.axis j.1) ρ τ j.2)
      (fun j => u ((x.origin j.1+(m:ℤ)*j.2.1).natAbs)*u' ((y.origin j.1+(m':ℤ)*j.2.2).natAbs))|≤M →
    |FibreWeights.conditioned (CoefficientLaw.raw s) id
      {b | Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v b=Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c}
      (fun b => u ((Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w b/(q:ℤ)/gL).natAbs)*
        u' ((Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f z b/(q:ℤ)/gR).natAbs))|≤M+err := by
  intro P L R dL dR aL aR Dₗ Dᵣ k m m' C U V R' tL tR sgL sgR τ ρ e₁ e₃ lo hi
    aDiv aDiv' dDiv dDiv' d0 d0' pq pr qr spq spr sqr pCap qCap bound small₃ small₁ precision
    x y xOrigin yOrigin xCenter yCenter xWidth yWidth ax ay model
  have sp := zero_lt_one.trans_le s1
  have q0 : (q:ℤ)≠0 := Int.ofNat_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have tL0 : tL≠0 := div_ne_zero
    (mul_ne_zero (Int.cast_ne_zero.mpr wStep) (pow_ne_zero _ (Nat.cast_ne_zero.mpr wb.ne')))
    (Int.cast_ne_zero.mpr (mul_ne_zero q0 gL0))
  have tR0 : tR≠0 := div_ne_zero
    (mul_ne_zero (Int.cast_ne_zero.mpr zStep) (pow_ne_zero _ (Nat.cast_ne_zero.mpr zb.ne')))
    (Int.cast_ne_zero.mpr (mul_ne_zero q0 gR0))
  have v0 : V≠0 := transverse (n+1) spq
  have r0 : R'≠0 := transverse (n+1) spr
  obtain ⟨e,coords⟩ := Wave3GPairProgression.chart f v w z vb wb zb vp wp zp vUnit wUnit zUnit
    wSame zSame vStep wStep zStep distinct c tag gL gR gL0 gR0 aDiv aDiv' dDiv dDiv' d0 d0'
  let coL := cofactor (Q:=Q) (r:=r) f w Dₗ
  let coR := cofactor (Q:=Q) (r:=r) f z Dᵣ
  let score (i : ℚ×ℚ) := u ((⌊coL i.1⌋:ℤ).natAbs)*u' ((⌊coR i.2⌋:ℤ).natAbs)
  have unit (i : ℚ×ℚ) : |score i|≤1 := by
    unfold score
    rw [abs_mul]
    exact (mul_le_mul (u1 _) (u1' _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let locL (j : Tag k) := x.origin j.1+(m:ℤ)*j.2.1
  let locR (j : Tag k) := y.origin j.1+(m':ℤ)*j.2.2
  have eql (j : Tag k) : coL (e j).val.1=(locL j:ℚ) := by
    have eq := congrArg Prod.fst (coords j)
    change coL (e j).val.1=((point (aL/gL) (aR/gR) (dL/gL) (dR/gR) C j).1:ℚ) at eq
    rw [eq]
    congr 1
    simp only [locL,xOrigin,point,m,Nat.cast_mul]
  have eqr (j : Tag k) : coR (e j).val.2=(locR j:ℚ) := by
    have eq := congrArg Prod.snd (coords j)
    change coR (e j).val.2=((point (aL/gL) (aR/gR) (dL/gL) (dR/gR) C j).2:ℚ) at eq
    rw [eq]
    congr 1
    simp only [locR,yOrigin,point,m',Nat.cast_mul]
  have left (j : Tag k) :
      coord (x.axis j.1) j.2.1=sgL*(normalized V (coefficientVector (representative (e j)).val)/s) := by
    let rep := representative (e j)
    have v := Wave3GPairPlaneTransfer.rational_projected f v w vb wb vp wp vStep c rep Dₗ
    have value : read L rep.val=(e j).val.1 := congrArg Prod.fst (represent (e j))
    change (coL (read L rep.val):ℝ)=_ at v
    rw [value,eql,Rat.cast_intCast,←xCenter] at v
    have h := Wave3GPairPlaneTransfer.oriented_coordinate V (coefficientVector rep.val) v0
      s tL x.center (locL j:ℝ) sp tL0 v
    simpa only [coord,Coordinate.axis,GaussianSlice.pos,locL,Int.cast_add,Int.cast_mul,Int.cast_natCast,xWidth] using h
  have right (j : Tag k) :
      coord (y.axis j.1) j.2.2=sgR*(normalized R' (coefficientVector (representative (e j)).val)/s) := by
    let rep := representative (e j)
    have v := Wave3GPairPlaneTransfer.rational_projected f v z vb zb vp zp vStep c rep Dᵣ
    have value : read R rep.val=(e j).val.2 := congrArg Prod.snd (represent (e j))
    change (coR (read R rep.val):ℝ)=_ at v
    rw [value,eqr,Rat.cast_intCast,←yCenter] at v
    have h := Wave3GPairPlaneTransfer.oriented_coordinate R' (coefficientVector rep.val) r0
      s tR y.center (locR j:ℝ) sp tR0 v
    simpa only [coord,Coordinate.axis,GaussianSlice.pos,locR,Int.cast_add,Int.cast_mul,Int.cast_natCast,yWidth] using h
  have fGrid (j : Tag k) : u (locL j).natAbs*u' (locR j).natAbs=score (e j).val := by
    unfold score
    rw [eql,eqr,Int.floor_intCast,Int.floor_intCast]
  have paired := Wave3GPairPlaneTransfer.transport (Int.natAbs_pos.mpr distinct) P L R pq pr qr spq spr sqr
    pCap qCap c s1 Wpos bound small₃ small₁ x y e sgL sgR
    (Wave3GPairPlaneTransfer.orientation_unit tL tL0) (Wave3GPairPlaneTransfer.orientation_unit tR tR0)
    score unit (fun j => u (locL j).natAbs*u' (locR j).natAbs) M err err0
    ax ay left right fGrid model precision
  let E := {b : Fin (n+3)→ℤ | read P b=read P c}
  have source : E={b | Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v b=Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c} := by
    ext b
    exact (Wave3GAncestorLaw.evaluation_fibre f v vb vStep b c).symm
  rw [←source]
  have changeScore :
      FibreWeights.conditioned (CoefficientLaw.raw s) id E
        (fun b => u ((Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w b/(q:ℤ)/gL).natAbs)*
          u' ((Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f z b/(q:ℤ)/gR).natAbs)) =
      FibreWeights.conditioned (CoefficientLaw.raw s) id E (fun b => score (pair L R b)) := by
    unfold FibreWeights.conditioned
    simp only [id_eq]
    congr 1
    apply tsum_congr
    intro b
    by_cases hit : b∈E
    · rw [Set.indicator_of_mem hit,Set.indicator_of_mem hit]
      let A : Fibre P c := ⟨b,hit⟩
      have xEq := Wave3GPairProgression.fibre_cofactor f v w vb wb vp wp vUnit wUnit wSame vStep c tag
        gL aDiv dDiv A
      have yEq := Wave3GPairProgression.fibre_cofactor f v z vb zb vp zp vUnit zUnit zSame vStep c tag
        gR aDiv' dDiv' A
      change _ = _ * (u ((⌊coL (read L b)⌋:ℤ).natAbs)*u' ((⌊coR (read R b)⌋:ℤ).natAbs))
      change coL (read L b) = _ at xEq
      change coR (read R b) = _ at yEq
      rw [xEq,yEq,Int.floor_intCast,Int.floor_intCast]
    · simp [hit]
  rw [changeScore]
  exact paired

end Wave3GPhysicalPairLaw

#print axioms Wave3GPhysicalPairLaw.actual
