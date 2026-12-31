/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorGridLaw
public import Wave3GAncestorGrid

@[expose] public section

noncomputable section
namespace Wave3GAncestorReindex

open Real CoefficientFibres KernelSmoothing EvaluationPlane GaussianFibres
open Wave3GAncestorPairDensity CoefficientRectangles
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

/-- Reorient the two cofactor steps independently. The covariance
changes sign only when exactly one of the steps is reversed. -/
theorem gaussian {d : ℕ} (l r x : Space d) {s : ℝ} (spos : 0<s)
    (l0 : l≠0) (r0 : r≠0) (transverse : remove l r≠0)
    (a b : GaussianMarginals.Axis) (k : ℤ×ℤ) (sgL sgR : ℝ)
    (sgL1 : sgL^2=1) (sgR1 : sgR^2=1)
    (first : GaussianMarginals.coord a k.1=sgL*(normalized l x/s))
    (second : GaussianMarginals.coord b k.2=sgR*(normalized r x/s)) :
    GaussianFibres.gaussian s ‖lift l r x‖ =
      GaussianMarginals.joint a b (sgL*sgR*correlation l r) (sine l r) k := by
  have nz : sine l r≠0 := div_ne_zero (norm_ne_zero_iff.mpr transverse) (norm_ne_zero_iff.mpr r0)
  unfold GaussianFibres.gaussian GaussianMarginals.joint GaussianCells.weight GaussianCells.Q
  rw [div_pow,liftNorm _ _ _ l0 transverse,normalizedPerp _ _ _ l0 r0 transverse,first,second]
  congr 1
  have sc : sgR*(normalized r x/s)-(sgL*sgR*correlation l r)*(sgL*(normalized l x/s))=
      sgR*(normalized r x/s-correlation l r*(normalized l x/s)) := by
    linear_combination -(sgR*correlation l r*(normalized l x/s))*sgL1
  rw [sc,mul_pow,mul_pow,sgL1,sgR1,one_mul,one_mul]
  field_simp [spos.ne',nz]

/-- The exact stripped cofactor grid with each progression step
oriented to its positive absolute value. -/
def point {k : ℕ} (a b d e C : ℤ) (p : Fin k×(ℤ×ℤ)) : ℤ×ℤ :=
  (a+d*p.1.val+(d.natAbs:ℤ)*k*p.2.1,b+e*(C*p.1.val)+(e.natAbs:ℤ)*k*p.2.2)

theorem injective {k : ℕ} (kp : 0<k) (a b d e C : ℤ) (dn : d≠0) (en : e≠0) :
    Function.Injective (point (k:=k) a b d e C) := by
  let _ : NeZero k := ⟨kp.ne'⟩
  let E := Int.divModEquiv k
  have scl : orientation d≠0 := by
    intro z
    have u := (orient d dn).1
    rw [z,zero_mul] at u
    contradiction
  have layout (t : Fin k) (i : ℤ) :
      E ((t.val:ℤ)+(k:ℤ)*(orientation d*i))=(orientation d*i,t) := by
    rw [←E.apply_symm_apply (orientation d*i,t)]
    congr 1
    change (t.val:ℤ)+(k:ℤ)*(orientation d*i)=orientation d*i*(k:ℤ)+t.val
    ring
  rintro ⟨t,i,j⟩ ⟨t',i',j'⟩ h
  obtain ⟨left,right⟩ := Prod.ext_iff.mp h
  change a+d*t.val+(d.natAbs:ℤ)*k*i=a+d*t'.val+(d.natAbs:ℤ)*k*i' at left
  have flatten (u : Fin k) (m : ℤ) :
      a+d*u.val+(d.natAbs:ℤ)*k*m=a+d*((u.val:ℤ)+(k:ℤ)*(orientation d*m)) := by
    rw [←(orient d dn).2]
    ring
  rw [flatten,flatten] at left
  have same := congrArg E ((mul_right_inj' dn).mp (add_left_cancel left))
  rw [layout,layout] at same
  have tt : t=t' := congrArg Prod.snd same
  have ii := (mul_right_inj' scl).mp (congrArg Prod.fst same)
  subst t'
  subst i'
  change b+e*(C*t.val)+(e.natAbs:ℤ)*k*j=b+e*(C*t.val)+(e.natAbs:ℤ)*k*j' at right
  have jp := (mul_right_inj' (mul_ne_zero
    (show (e.natAbs:ℤ)≠0 by exact_mod_cast (Int.natAbs_pos.mpr en).ne')
    (show (k:ℤ)≠0 by exact_mod_cast kp.ne'))).mp (add_left_cancel right)
  subst j'
  rfl

theorem sameRange {k : ℕ} (a b d e C : ℤ) (dn : d≠0) (en : e≠0) :
    Set.range (point (k:=k) a b d e C)=
      Set.range (fun p : Fin k×(ℤ×ℤ) =>
        (a+d*((p.1.val:ℤ)-(k:ℤ)*p.2.1),b+e*(C*(p.1.val:ℤ)-(k:ℤ)*p.2.2))) := by
  have form (p : Fin k×(ℤ×ℤ)) :
      point a b d e C p=
        (a+d*((p.1.val:ℤ)-(k:ℤ)*(-(orientation d)*p.2.1)),
          b+e*(C*(p.1.val:ℤ)-(k:ℤ)*(-(orientation e)*p.2.2))) := by
    unfold point
    rw [←(orient d dn).2,←(orient e en).2]
    apply Prod.ext <;> dsimp only <;> ring
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨(p.1,-(orientation d)*p.2.1,-(orientation e)*p.2.2),(form p).symm⟩
  · rintro ⟨p,rfl⟩
    let P : Fin k×(ℤ×ℤ) := (p.1,-(orientation d)*p.2.1,-(orientation e)*p.2.2)
    refine ⟨P,?_⟩
    rw [form P]
    have fd : -(orientation d)*(-(orientation d)*p.2.1)=p.2.1 := by
      rw [←mul_assoc,neg_mul_neg,(orient d dn).1,one_mul]
    have fe : -(orientation e)*(-(orientation e)*p.2.2)=p.2.2 := by
      rw [←mul_assoc,neg_mul_neg,(orient e en).1,one_mul]
    simp only [P,fd,fe]

end Wave3GAncestorReindex

#print axioms Wave3GAncestorReindex.gaussian
#print axioms Wave3GAncestorReindex.injective
#print axioms Wave3GAncestorReindex.sameRange
