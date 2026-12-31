/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorCofactor

@[expose] public section

noncomputable section
namespace Wave3GAncestorGrid

open FieldIncidences PairGeometry LinearCoefficientFibre
open CoefficientFibres CoefficientRectangles EvaluationKernel
open Wave3GAncestorCofactor (determinant dividedAffine)
open Link23BezoutGaussianGlue (coefficientEval)
open scoped Classical Polynomial
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

private theorem associated (n : ℕ) (a b : ℤ) (bn : b≠0) (z : Fin (n+2)→ℤ) :
    coefficientEval (n+1) a b z=value (CoefficientPhaseLattice.form (n+1) z) a b := by
  have h := CoefficientPhaseLattice.associated n a b bn z
  change (∑ i : Fin (n+2), z i*(a^(i:ℕ)*b^(n+1-(i:ℕ))))=_
  simpa only [ScalarCoefficientPlane.target,EvaluationPlane.homogeneous,mul_assoc] using h

private theorem imageExact (n : ℕ) (a b A B s t S T : ℤ)
    (bn : b≠0) (Bn : B≠0) (prim : s*a+t*b=1) (prim' : S*A+T*B=1) (x y : ℤ) :
    (∃z : Fin (n+2)→ℤ,coefficientEval (n+1) a b z=x ∧ coefficientEval (n+1) A B z=y) ↔
      Rel (det a b A B) y ((slope s t A B)^(n+1)*x) := by
  rw [←PairGeometry.image _ _ _ _ _ _ _ _ prim prim' n]
  constructor
  · rintro ⟨z,h,h'⟩
    exact ⟨CoefficientPhaseLattice.form _ z,
      (associated n a b bn z).symm.trans h,(associated n A B Bn z).symm.trans h'⟩
  · rintro ⟨f,h,h'⟩
    let z (i : Fin (n+2)) := (polynomial f).coeff i
    have fit : (polynomial f).degree < (n+2:ℕ) :=
      (Polynomial.degree_le_of_natDegree_le (degreePolynomial f)).trans_lt (by exact_mod_cast Nat.lt_succ_self (n+1))
    have one : pack z=polynomial f := packPolynomial _ _ fit
    have fz : polynomial (CoefficientPhaseLattice.form _ z)=polynomial f :=
      (CoefficientPhaseLattice.formPacked _ z).trans one
    have actual (u v : ℤ) (vn : v≠0) :
        value (CoefficientPhaseLattice.form (n+1) z) u v=value f u v := by
      have a := homogeneousEvaluation (CoefficientPhaseLattice.form _ z) u v vn
      rw [fz,←homogeneousEvaluation _ _ _ vn] at a
      exact_mod_cast a
    exact ⟨z,((associated n a b bn z).trans (actual a b bn)).trans h,
      ((associated n A B Bn z).trans (actual A B Bn)).trans h'⟩

private theorem rectangularImage (n : ℕ) (a b A B s t S T : ℤ)
    (bn : b≠0) (Bn : B≠0) (prim : s*a+t*b=1) (prim' : S*A+T*B=1)
    (kn : det a b A B≠0) :
    let k := det a b A B
    let m := (slope s t A B)^(n+1)
    Set.range (fun z : Fin (n+2)→ℤ =>
      (coefficientEval (n+1) a b z,coefficientEval (n+1) A B z)) =
      Set.range (fun P : Fin k.natAbs × (ℤ×ℤ) =>
        ((P.1.val:ℤ)-k.natAbs*P.2.1,m*(P.1.val:ℤ)-k.natAbs*P.2.2)) := by
  intro k m
  have rotate := (CoefficientRectangles.orient k kn).2
  have form (P : Fin k.natAbs × (ℤ×ℤ)) :
      m*(CoefficientRectangles.index m k P).1+
          k*(CoefficientRectangles.index m k P).2 =
        m*(P.1.val:ℤ)-k.natAbs*P.2.2 := by
    change m*(↑P.1.val-↑k.natAbs*P.2.1)+k*(orientation k*(m*P.2.1-P.2.2))=_
    rw [←mul_assoc k,rotate]
    ring
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    let u := coefficientEval (n+1) a b z
    let v := coefficientEval (n+1) A B z
    obtain ⟨j,hj⟩ := (imageExact n a b A B s t S T bn Bn prim prim' u v).mp ⟨z,rfl,rfl⟩
    obtain ⟨P,eqP⟩ := (indexBijective m k kn).2 (u,j)
    have fst : (index m k P).1=u := congrArg Prod.fst eqP
    have snd : (index m k P).2=j := congrArg Prod.snd eqP
    refine ⟨P,Prod.ext fst ?_⟩
    change m*(P.1.val:ℤ)-k.natAbs*P.2.2 = v
    rw [←form,fst,snd]
    exact hj.symm
  · rintro ⟨P,rfl⟩
    let aL := (P.1.val:ℤ)-k.natAbs*P.2.1
    let aR := m*(P.1.val:ℤ)-k.natAbs*P.2.2
    have mpr : Rel k aR (m*aL) := ⟨(index m k P).2,(form P).symm⟩
    obtain ⟨z,one,two⟩ := (imageExact n a b A B s t S T bn Bn prim prim' aL aR).mpr mpr
    exact ⟨z,Prod.ext one two⟩

theorem dividedLinear {head step c : ℤ} (c0 : c≠0)
    (h : c∣head) (g : c∣step) (i : ℤ) :
    (head+step*i)/c=head/c+(step/c)*i := by
  have e : head+step*i=c*(head/c+(step/c)*i) := by
    have h' := Int.ediv_mul_cancel h
    have g' := Int.ediv_mul_cancel g
    linear_combination -h'-i*g'
  rw [e,Int.mul_ediv_cancel_left _ c0]

/-- The bulk cofactors after stripping mandatory content fill exactly
the tagged Cartesian lattice under the ideal integer ancestor chart.
The Gaussian widths and centers attach to these actual axes. -/
theorem cofactorGrid {n Q r q : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+3)) (v w x : Point)
    (vb : 0<v.2) (wb : 0<w.2) (xb : 0<x.2)
    (vUnit : v.2.Coprime q) (wUnit : w.2.Coprime q) (xUnit : x.2.Coprime q)
    (wSame : FieldIncidences.slope q w=FieldIncidences.slope q v)
    (xSame : FieldIncidences.slope q x=FieldIncidences.slope q v)
    (s t S T : ℤ) (wPrim : s*(w.1:ℤ)+t*w.2=1) (xPrim : S*(x.1:ℤ)+T*x.2=1)
    (distinct : det w.1 w.2 x.1 x.2≠0)
    (c : Fin (n+3)→ℤ)
    (ancestorMark : q∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c).natAbs)
    (gL gR : ℤ) (gL0 : gL≠0) (gR0 : gR≠0) :
    let dL := FifthSourceIdealPair.multiplier Q r w*(determinant v w/(q:ℤ))
    let dR := FifthSourceIdealPair.multiplier Q r x*(determinant v x/(q:ℤ))
    let aL := Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w c/(q:ℤ)
    let aR := Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f x c/(q:ℤ)
    let k := det w.1 w.2 x.1 x.2
    let C := (PairGeometry.slope s t x.1 x.2)^(n+1)
    gL∣aL → gR∣aR → gL∣dL → gR∣dR →
    Set.range (fun z : Fin (n+2)→ℤ =>
      (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w (param (EvaluationKernel.line v.1 v.2) c z)/(q:ℤ)/gL,
        Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f x (param (EvaluationKernel.line v.1 v.2) c z)/(q:ℤ)/gR)) =
    Set.range (fun P : Fin k.natAbs × (ℤ×ℤ) =>
      (aL/gL+(dL/gL)*((P.1.val:ℤ)-k.natAbs*P.2.1),
        aR/gR+(dR/gR)*(C*(P.1.val:ℤ)-k.natAbs*P.2.2))) := by
  intro dL dR aL aR k C rL rR stepL stepR
  let map (u : ℤ×ℤ) : ℤ×ℤ := (aL/gL+(dL/gL)*u.1,aR/gR+(dR/gR)*u.2)
  have eq (z : Fin (n+2)→ℤ) :
      (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w (param (EvaluationKernel.line v.1 v.2) c z)/(q:ℤ)/gL,
        Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f x (param (EvaluationKernel.line v.1 v.2) c z)/(q:ℤ)/gR) =
        map (coefficientEval (n+1) w.1 w.2 z,coefficientEval (n+1) x.1 x.2 z) := by
    rw [dividedAffine f v w vb wb vUnit wUnit wSame c z ancestorMark,
      dividedAffine f v x vb xb vUnit xUnit xSame c z ancestorMark]
    change ((aL+dL*coefficientEval _ _ _ z)/gL,(aR+dR*coefficientEval _ _ _ z)/gR)=_
    rw [dividedLinear gL0 rL stepL,dividedLinear gR0 rR stepR]
  simp only [eq]
  change Set.range (map ∘ (fun z : Fin (n+2)→ℤ =>
      (coefficientEval (n+1) w.1 w.2 z,coefficientEval (n+1) x.1 x.2 z))) =
    Set.range (map ∘ (fun P : Fin k.natAbs × (ℤ×ℤ) =>
      ((P.1.val:ℤ)-k.natAbs*P.2.1,C*(P.1.val:ℤ)-k.natAbs*P.2.2)))
  rw [Set.range_comp, Set.range_comp]
  congr 1
  exact rectangularImage n w.1 w.2 x.1 x.2 s t S T
    (Int.ofNat_ne_zero.mpr wb.ne') (Int.ofNat_ne_zero.mpr xb.ne') wPrim xPrim distinct

end Wave3GAncestorGrid

#print axioms Wave3GAncestorGrid.dividedLinear
#print axioms Wave3GAncestorGrid.cofactorGrid
