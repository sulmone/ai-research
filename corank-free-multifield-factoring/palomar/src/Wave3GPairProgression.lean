/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GScalarProgression
public import Wave3GAncestorReindex
public import Wave3GProjectedSignedScore

@[expose] public section

noncomputable section
namespace Wave3GPairProgression

open Wave3GPhysicalAxes Wave3GAncestorPlaneLaw
open Wave3GScalarProgression (cofactor)
open Wave3GAncestorCofactor Wave3GAncestorReindex Wave3GProjectedGridIntegral
open FifthSourceIdealPair (multiplier)
open FieldIncidences LinearCoefficientFibre EvaluationKernel
open PairGeometry (det)
open scoped Classical
set_option maxHeartbeats 3100000
set_option maxRecDepth 14000

def castPair (p : ℤ×ℤ) : ℚ×ℚ := (p.1,p.2)

theorem castPair_inj : Function.Injective castPair := by
  intro x y e
  exact Prod.ext (Int.cast_injective (congrArg Prod.fst e)) (Int.cast_injective (congrArg Prod.snd e))

private theorem cofactor_inj {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (w : Point)
    (wb : 0<w.2) (wm : multiplier Q r w≠0) (D : ℤ) (D0 : D≠0) :
    Function.Injective (cofactor (Q:=Q) (r:=r) f w D) := by
  intro x y h
  have Dn : (D:ℚ)≠0 := Int.cast_ne_zero.mpr D0
  have scale : ((multiplier Q r w:ℚ)*(w.2:ℚ)^(n+1))≠0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr wm) (pow_ne_zero _ (Nat.cast_ne_zero.mpr wb.ne'))
  apply mul_left_cancel₀ scale
  apply add_left_cancel (a:=(FieldIncidences.evaluation f w:ℚ))
  exact (div_left_inj₀ Dn).mp h

/-- The physical cofactor read of a chart member is its literal integer
after both exact divisions. -/
private theorem chart_cofactor {n Q r q : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+3))
    (v w : Point) (vb : 0<v.2) (wb : 0<w.2) (vp : v.1.Coprime v.2) (wp : w.1.Coprime w.2)
    (vUnit : v.2.Coprime q) (wUnit : w.2.Coprime q) (same : FieldIncidences.slope q w=FieldIncidences.slope q v)
    (f0 : multiplier Q r v≠0) (c : Fin (n+3)→ℤ)
    (tag : q∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c).natAbs)
    (g : ℤ) (divA : g∣Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w c/(q:ℤ))
    (divD : g∣multiplier Q r w*(determinant v w/(q:ℤ))) (z : Fin (n+2)→ℤ) :
    let Z := param (EvaluationKernel.line v.1 v.2) c z
    cofactor (Q:=Q) (r:=r) f w ((q:ℤ)*g) (read (primitive w wb wp) Z)=
      ((Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w Z/(q:ℤ)/g:ℤ):ℚ) := by
  intro Z
  let V := primitive v vb vp
  let P := parametrizes V.a V.b V.u V.v V.nonzero V.bezout c
  have prop : read V Z=read V c := (P z).property
  have vProp := (Wave3GAncestorLaw.evaluation_fibre f v vb f0 Z c).mpr prop
  let fZ := FifthIncoming.sampledForm Q r f (VectorCoefficientLaw.listed Z)
  have m : q∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w Z).natAbs :=
    Wave3GAncestorMark.fixedAncestorDivides (field:=fun _ : Unit => fZ) v w
      (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c) vUnit wUnit same tag (x:=Unit.unit) vProp
  have type : (q:ℤ)∣Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w Z :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr m)
  have gf : g∣Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w Z/(q:ℤ) := by
    change g∣Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w (param (EvaluationKernel.line v.1 v.2) c z)/(q:ℤ)
    rw [dividedAffine f v w vb wb vUnit wUnit same c z tag]
    exact dvd_add divA (dvd_mul_of_dvd_left divD _)
  unfold cofactor
  rw [Int.cast_div_charZero gf,Int.cast_div_charZero type,Int.cast_mul,rational_value f w wb wp,div_div]

/-- On every member of the exact ancestor fibre, the rational test
reads the same twice-divided integer as the algorithm. -/
theorem fibre_cofactor {n Q r q : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+3))
    (v w : Point) (vb : 0<v.2) (wb : 0<w.2) (vp : v.1.Coprime v.2) (wp : w.1.Coprime w.2)
    (vUnit : v.2.Coprime q) (wUnit : w.2.Coprime q) (same : FieldIncidences.slope q w=FieldIncidences.slope q v)
    (f0 : multiplier Q r v≠0) (c : Fin (n+3)→ℤ)
    (tag : q∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c).natAbs)
    (g : ℤ) (divA : g∣Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w c/(q:ℤ))
    (divD : g∣multiplier Q r w*(determinant v w/(q:ℤ)))
    (z : Fibre (primitive v vb vp) c) :
    cofactor (Q:=Q) (r:=r) f w ((q:ℤ)*g) (read (primitive w wb wp) z.val)=
      ((Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w z.val/(q:ℤ)/g:ℤ):ℚ) := by
  let V := primitive v vb vp
  let P := parametrizes V.a V.b V.u V.v V.nonzero V.bezout c
  obtain ⟨j,h⟩ := P.surjective z
  rw [←h]
  exact chart_cofactor f v w vb wb vp wp vUnit wUnit same f0 c tag g divA divD j

/-- The integer cofactor grid is an actual equivalence with reachable
pair values on the exact ancestor fibre. -/
theorem chart {n Q r q : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+3)) (v w x : Point)
    (vb : 0<v.2) (wb : 0<w.2) (xb : 0<x.2) (vp : v.1.Coprime v.2) (wp : w.1.Coprime w.2) (xp : x.1.Coprime x.2)
    (vUnit : v.2.Coprime q) (wUnit : w.2.Coprime q) (xUnit : x.2.Coprime q)
    (wSame : FieldIncidences.slope q w=FieldIncidences.slope q v)
    (xSame : FieldIncidences.slope q x=FieldIncidences.slope q v)
    (vStep : multiplier Q r v≠0) (wStep : multiplier Q r w≠0) (xStep : multiplier Q r x≠0)
    (distinct : det w.1 w.2 x.1 x.2≠0)
    (c : Fin (n+3)→ℤ)
    (tag : q∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c).natAbs)
    (gL gR : ℤ) (gL0 : gL≠0) (gR0 : gR≠0) :
    let V := primitive v vb vp
    let L := primitive w wb wp
    let R := primitive x xb xp
    let dL := multiplier Q r w*(determinant v w/(q:ℤ))
    let dR := multiplier Q r x*(determinant v x/(q:ℤ))
    let aL := Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w c/(q:ℤ)
    let aR := Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f x c/(q:ℤ)
    let k := (det w.1 w.2 x.1 x.2).natAbs
    let C := (PairGeometry.slope L.u L.v x.1 x.2)^(n+1)
    let F := fun z : ℚ×ℚ => (cofactor (Q:=Q) (r:=r) f w ((q:ℤ)*gL) z.1,
      cofactor (Q:=Q) (r:=r) f x ((q:ℤ)*gR) z.2)
    let G := point (k:=k) (aL/gL) (aR/gR) (dL/gL) (dR/gR) C
    gL∣aL → gR∣aR → gL∣dL → gR∣dR → dL/gL≠0 → dR/gR≠0 →
    ∃e : Tag k ≃ Image V L R c,∀j,F (e j).val=castPair (G j) := by
  intro V L R dL dR aL aR k C F G da db dl dr leftNonzero rightNonzero
  let P := parametrizes V.a V.b V.u V.v V.nonzero V.bezout c
  let Z (z : Fin (n+2)→ℤ) := param (EvaluationKernel.line v.1 v.2) c z
  let T (z : Fin (n+3)→ℤ) :=
    (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w z/(q:ℤ)/gL,
      Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f x z/(q:ℤ)/gR)
  have actual (z : Fin (n+2)→ℤ) : F (pair L R (Z z))=castPair (T (Z z)) :=
    Prod.ext (chart_cofactor f v w vb wb vp wp vUnit wUnit wSame vStep c tag gL da dl z)
      (chart_cofactor f v x vb xb vp xp vUnit xUnit xSame vStep c tag gR db dr z)
  have grid := Wave3GAncestorGrid.cofactorGrid f v w x vb wb xb vUnit wUnit xUnit wSame xSame
    L.u L.v R.u R.v L.bezout R.bezout distinct c tag gL gR gL0 gR0 da db dl dr
  have physicalRange : Set.range (T ∘ Z)=Set.range G :=
    grid.trans (sameRange _ _ _ _ _ leftNonzero rightNonzero).symm
  let M (i : Image V L R c) := F i.val
  let K := castPair ∘ G
  have img : Set.range M=Set.range K := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      obtain ⟨c',hc'⟩ := j.property
      obtain ⟨b,hb⟩ := P.surjective c'
      have first : pair L R (Z b)=j.val := by rw [←hc',←hb];rfl
      have tb : T (Z b)∈Set.range G := by rw [←physicalRange];exact ⟨b,rfl⟩
      obtain ⟨t,ht⟩ := tb
      refine ⟨t,?_⟩
      change castPair (G t)=F j.val
      rw [ht,←actual,first]
    · rintro ⟨j,rfl⟩
      have tb : G j∈Set.range (T ∘ Z) := by rw [physicalRange];exact ⟨j,rfl⟩
      obtain ⟨t,ht⟩ := tb
      let z := locate L R (P t)
      exact ⟨z,(actual t).trans (congrArg castPair ht)⟩
  have qn : (q:ℤ)≠0 := Int.ofNat_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have injM : Function.Injective M := by
    intro a b same
    apply Subtype.ext
    exact Prod.ext
      (cofactor_inj f w wb wStep _ (mul_ne_zero qn gL0) (congrArg Prod.fst same))
      (cofactor_inj f x xb xStep _ (mul_ne_zero qn gR0) (congrArg Prod.snd same))
  have injK : Function.Injective K :=
    castPair_inj.comp (Wave3GAncestorReindex.injective (Int.natAbs_pos.mpr distinct) _ _ _ _ _ leftNonzero rightNonzero)
  let re : Set.range K ≃ Set.range M := Equiv.subtypeEquivRight (fun z => by rw [img])
  let e := (Equiv.ofInjective K injK).trans (re.trans (Equiv.ofInjective M injM).symm)
  refine ⟨e,fun j => ?_⟩
  change M (e j)=K j
  have e' : Equiv.ofInjective M injM (e j)=re ⟨K j,⟨j,rfl⟩⟩ := by
    dsimp only [e,Equiv.trans_apply]
    rw [Equiv.apply_symm_apply]
    rfl
  exact congrArg Subtype.val e'

end Wave3GPairProgression

#print axioms Wave3GPairProgression.chart
#print axioms Wave3GPairProgression.fibre_cofactor
