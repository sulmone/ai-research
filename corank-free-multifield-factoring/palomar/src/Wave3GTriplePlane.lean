/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GTripleMass
public import Wave3GProjectedRows
import all Wave3GTripleMass

@[expose] public section

noncomputable section
namespace Wave3GTriplePlane

open Polynomial EvaluationPlane CoefficientFibres KernelSmoothing
open Wave3GTripleKernel (PrimitivePoint)
open scoped Polynomial RealInnerProductSpace Classical
set_option maxHeartbeats 2500000

def slope (p : PrimitivePoint) : ℝ := (p.a:ℝ)/p.b

private theorem linear (p : PrimitivePoint) :
    (EvaluationKernel.line p.a p.b).map (Int.castRingHom ℝ) = C (p.b:ℝ) * (X-C (slope p)) := by
  have nonzero : (p.b:ℝ) ≠ 0 := Int.cast_ne_zero.mpr p.nonzero
  simp only [EvaluationKernel.line, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X,
    Int.coe_castRingHom, mul_sub, ←C_mul]
  congr 2
  unfold slope
  field_simp [nonzero]

private theorem split (p q r : PrimitivePoint) :
    (Wave3GTripleKernel.lines p q r).map (Int.castRingHom ℝ) =
      C ((p.b:ℝ)*q.b*r.b)*(((X-C (slope p))*(X-C (slope q)))*(X-C (slope r))) := by
  simp only [Wave3GTripleKernel.lines, Polynomial.map_mul, linear, map_mul]
  ring

open private columns_sum from Wave3GTripleMass

/-- The cubic coefficient lattice spans the real kernel of the three
evaluation rows. -/
theorem kernel_span (n : ℕ) (p q r : PrimitivePoint)
    (pq : slope p ≠ slope q) (pr : slope p ≠ slope r) (qr : slope q ≠ slope r)
    (x : Space (n+3))
    (atP : ⟪row (n+3) (slope p),x⟫ = 0)
    (atQ : ⟪row (n+3) (slope q),x⟫ = 0)
    (atR : ⟪row (n+3) (slope r),x⟫ = 0) :
    ∃ z : Fin n → ℝ, x = ∑ i, z i • Wave3GTripleMass.basis n p q r i := by
  let F := pack (fun i : Fin (n+3) => x i)
  let cubic := (Wave3GTripleKernel.lines p q r).map (Int.castRingHom ℝ)
  obtain ⟨g,hg⟩ := roots (slope p) (slope q) pq F
    ((evaluate _ x).symm.trans atP) ((evaluate _ x).symm.trans atQ)
  have third : g.eval (slope r) = 0 := by
    have z : F.eval (slope r) = 0 := (evaluate _ x).symm.trans atR
    rw [hg, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C] at z
    exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (sub_ne_zero.mpr pr.symm) (sub_ne_zero.mpr qr.symm))
  obtain ⟨w,hw⟩ := dvd_iff_isRoot.mpr third
  let K : ℝ := (p.b:ℝ)*q.b*r.b
  have K0 : K ≠ 0 := mul_ne_zero
    (mul_ne_zero (Int.cast_ne_zero.mpr p.nonzero) (Int.cast_ne_zero.mpr q.nonzero))
    (Int.cast_ne_zero.mpr r.nonzero)
  let D : ℝ[X] := C K⁻¹*w
  have exactProduct : F = cubic*D := by
    rw [hg, hw]
    dsimp only [cubic, D]
    rw [split]
    have key : C ((p.b:ℝ)*q.b*r.b)*C K⁻¹ = (1:ℝ[X]) := by
      rw [←map_mul, show (p.b:ℝ)*q.b*r.b * K⁻¹ = 1 from mul_inv_cancel₀ K0, map_one]
    linear_combination
      -(((X-C (slope p))*(X-C (slope q)))*(X-C (slope r))*w)*key
  have cubicDegree : cubic.natDegree = 3 := by
    dsimp only [cubic]
    rw [split, natDegree_C_mul K0, natDegree_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
      (X_sub_C_ne_zero _), natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
      natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
  have small : D.degree < n := by
    by_cases z : D = 0
    · simp [z]
    have cubicNz : cubic ≠ 0 := by
      intro z
      simp [z] at cubicDegree
    have h := packDegree (fun i : Fin (n+3) => x i)
    change F.degree < (n+3:ℕ) at h
    rw [exactProduct, degree_eq_natDegree (mul_ne_zero cubicNz z), natDegree_mul cubicNz z,
      cubicDegree, Nat.cast_lt] at h
    rw [degree_eq_natDegree z, Nat.cast_lt]
    omega
  let z : Fin n → ℝ := fun i => D.coeff i
  have packed : pack z = D := packPolynomial _ _ small
  refine ⟨z,?_⟩
  change x = ∑ i, z i • Wave3GTripleMass.columns n cubic i
  rw [columns_sum n cubic z, packed, ←exactProduct]
  exact (recover x).symm

private theorem basis_eval (n : ℕ) (p q r : PrimitivePoint) (i : Fin n) (t : ℝ)
    (h : t=slope p ∨ t=slope q ∨ t=slope r) :
    ⟪row (n+3) t,Wave3GTripleMass.basis n p q r i⟫ = 0 := by
  let cubic := (Wave3GTripleKernel.lines p q r).map (Int.castRingHom ℝ)
  have cubicDegree : cubic.natDegree ≤ 3 := by
    dsimp only [cubic]
    rw [split]
    refine natDegree_mul_le.trans ?_
    simp only [natDegree_C, zero_add]
    have pp : (X-C (slope p)) ≠ 0 := X_sub_C_ne_zero _
    have qq : (X-C (slope q)) ≠ 0 := X_sub_C_ne_zero _
    have rr : (X-C (slope r)) ≠ 0 := X_sub_C_ne_zero _
    rw [natDegree_mul (mul_ne_zero pp qq) rr, natDegree_mul pp qq,
      natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
  have fit : (cubic*X^(i:ℕ)).degree < ((n+3:ℕ):WithBot ℕ) := by
    apply (degree_mul_le _ _).trans_lt
    rw [degree_X_pow]
    have cap : cubic.degree ≤ (3:WithBot ℕ) := degree_le_of_natDegree_le cubicDegree
    apply (add_le_add cap le_rfl).trans_lt
    exact_mod_cast (show 3+i.val < n+3 by omega)
  rw [evaluate]
  change (pack (fun j : Fin (n+3) => (cubic*X^(i:ℕ)).coeff j)).eval t = 0
  rw [packPolynomial _ _ fit, eval_mul, show cubic =
    C ((p.b:ℝ)*q.b*r.b)*(((X-C (slope p))*(X-C (slope q)))*(X-C (slope r))) from split _ _ _]
  rcases h with rfl|rfl|rfl <;> simp

private theorem projection_on_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (B : Fin n → E) (x y : E)
    (orth : ∀ i, ⟪B i,y⟫ = 0) (decomp : ∃ a : Fin n → ℝ, x-y = ∑ i, a i • B i) :
    residual B x = y := by
  obtain ⟨a,ha⟩ := decomp
  obtain ⟨b,hb⟩ := residual_in_span B x
  have h : residual B x-y = ∑ i, (a i-b i) • B i := by
    simp only [sub_smul, Finset.sum_sub_distrib, ←ha]
    have hx := congrArg (fun z : E => z-y-∑ i, b i • B i) hb
    abel_nf at hx ⊢
    exact hx.symm
  have orth' (i : Fin n) : ⟪B i,residual B x-y⟫ = 0 := by
    rw [inner_sub_right, residual_orthogonal, orth i, sub_zero]
  have eq : ⟪residual B x-y,residual B x-y⟫ = 0 := by
    calc
      _ = ⟪∑ i, (a i-b i) • B i, residual B x-y⟫ :=
        congrArg (fun z => ⟪z,residual B x-y⟫) h
      _ = _ := by simp only [sum_inner, real_inner_smul_left, orth', mul_zero, Finset.sum_const_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp eq)

/-- The triple-fibre exponent decomposes into the fixed ancestor
component and the two-dimensional lift in its orthogonal space. -/
theorem residual_three (n : ℕ) (p q r : PrimitivePoint)
    (pq : slope p ≠ slope q) (pr : slope p ≠ slope r) (qr : slope q ≠ slope r)
    (pCap : |slope p| ≤ 1) (qCap : |slope q| ≤ 1) (x : Space (n+3)) :
    let u := row (n+3) (slope p)
    let v := row (n+3) (slope q)
    let w := row (n+3) (slope r)
    residual (Wave3GTripleMass.basis n p q r) x =
      coefficient u x • u + lift (remove u v) (remove u w) x := by
  intro u v w
  let b := remove u v
  let c := remove u w
  let g := lift b c x
  let y := coefficient u x • u+g
  have u0 : u ≠ 0 := rowNonzero (n+1) _
  have b0 : b ≠ 0 := transverse (n+1) pq
  have c0 : remove b c ≠ 0 := by
    intro h
    have sep := Wave3GProjectedRows.conditional_separation n (slope p) (slope q) (slope r) pCap qCap
    change |(slope r-slope p)*(slope r-slope q)| ≤ 4*‖remove b c‖ at sep
    rw [h,norm_zero,mul_zero] at sep
    exact not_le_of_gt (abs_pos.mpr (mul_ne_zero (sub_ne_zero.mpr pr.symm) (sub_ne_zero.mpr qr.symm))) sep
  have gVals := liftValues b c x b0 c0
  change (⟪b,g⟫=⟪b,x⟫ ∧ ⟪c,g⟫=⟪c,x⟫) at gVals
  have ub : ⟪u,b⟫=0 := remove_orthogonal _ _
  have uc : ⟪u,c⟫=0 := remove_orthogonal _ _
  have ug : ⟪u,g⟫=0 := by
    simp [g, lift, remove_eq b c, inner_add_right, inner_sub_right, real_inner_smul_right, ub, uc]
  have uv : v=b+coefficient u v • u := by dsimp only [b]; rw [remove_eq,sub_add_cancel]
  have uw : w=c+coefficient u w • u := by dsimp only [c]; rw [remove_eq,sub_add_cancel]
  have atP : ⟪u,x-y⟫=0 := by
    rw [inner_sub_right]
    change ⟪u,x⟫ - ⟪u, coefficient u x • u+g⟫ = 0
    rw [inner_add_right, real_inner_smul_right, ug, add_zero, component _ _ u0, sub_self]
  have atB : ⟪b,x-y⟫=0 := by
    have bu := (real_inner_comm u b).trans ub
    simp [y, inner_sub_right, inner_add_right, real_inner_smul_right, bu, gVals.1]
  have atC : ⟪c,x-y⟫=0 := by
    have cu := (real_inner_comm u c).trans uc
    simp [y, inner_sub_right, inner_add_right, real_inner_smul_right, cu, gVals.2]
  have atQ : ⟪v,x-y⟫=0 := by
    rw [uv, inner_add_left, real_inner_smul_left, atP, atB, mul_zero, add_zero]
  have atR : ⟪w,x-y⟫=0 := by
    rw [uw, inner_add_left, real_inner_smul_left, atP, atC, mul_zero, add_zero]
  apply projection_on_span
  · intro i
    let z := Wave3GTripleMass.basis n p q r i
    have Pu : ⟪z,u⟫=0 := (real_inner_comm _ _).trans (basis_eval n p q r i _ (Or.inl rfl))
    have Pv : ⟪z,v⟫=0 := (real_inner_comm _ _).trans (basis_eval n p q r i _ (Or.inr (Or.inl rfl)))
    have Pw : ⟪z,w⟫=0 := (real_inner_comm _ _).trans (basis_eval n p q r i _ (Or.inr (Or.inr rfl)))
    change ⟪z,y⟫=0
    simp [y, g, lift, b, c, remove_eq, inner_sub_right, inner_add_right,
      real_inner_smul_right, Pu, Pv, Pw]
  · exact kernel_span n p q r pq pr qr (x-y) atP atQ atR

end Wave3GTriplePlane

#print axioms Wave3GTriplePlane.kernel_span
#print axioms Wave3GTriplePlane.residual_three
