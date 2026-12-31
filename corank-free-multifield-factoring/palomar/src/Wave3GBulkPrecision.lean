/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GExactTilt
public import Wave3GPhysicalPairLaw
public import OriginalMainProxyRadial
import all OriginalMainProxyRadial

@[expose] public section

noncomputable section
namespace Wave3GBulkPrecision

open Polynomial Real Filter GaussianFibres CoefficientFibres IntegerInputScales AuxiliaryPrintedScales
open Wave3GTripleKernel (PrimitivePoint lines)
open Wave3GTripleMass (basis columns)
open EvaluationKernel (line)
open FifthOwnRationalPopulation (timeTop)
open scoped Classical Polynomial Topology
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000

/-- The exact three-value lattice has polynomial-sized columns.
This uses the actual product of three integral linear factors. -/
theorem basis_bound (n : ℕ) (p q r : PrimitivePoint) (A : ℝ) (A0 : 0≤A)
    (pa : |(p.a:ℝ)|≤A) (pb : |(p.b:ℝ)|≤A)
    (qa : |(q.a:ℝ)|≤A) (qb : |(q.b:ℝ)|≤A)
    (ra : |(r.a:ℝ)|≤A) (rb : |(r.b:ℝ)|≤A) (i : Fin n) :
    ‖basis n p q r i‖≤(n+3:ℕ)*8*A^3 := by
  let F : ℝ[X] := (lines p q r).map (Int.castRingHom ℝ)
  let a := (p.a:ℝ)
  let b := (p.b:ℝ)
  let c := (q.a:ℝ)
  let d := (q.b:ℝ)
  let e := (r.a:ℝ)
  let g := (r.b:ℝ)
  let H := 8*A^3
  have E : F=C (b*d*g)*X^3-C (a*d*g+b*c*g+b*d*e)*X^2+
      C (a*c*g+a*d*e+b*c*e)*X-C (a*c*e) := by
    simp only [F,lines,line,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,
      Int.coe_castRingHom,a,b,c,d,e,g]
    simp only [map_mul,map_add]
    ring
  have Ccap (x y z : ℝ) (hx : |x|≤A) (hy : |y|≤A) (hz : |z|≤A) : |x*y*z|≤A^3 := by
    rw [abs_mul,abs_mul,pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul hx hy (abs_nonneg _) A0) hz (abs_nonneg _) (mul_nonneg A0 A0)
  have AB (x y z : ℝ) (hx : |x|≤A^3) (hy : |y|≤A^3) (hz : |z|≤A^3) : |x+y+z|≤3*A^3 := by
    have h := (abs_add_le (x+y) z).trans (add_le_add (abs_add_le x y) le_rfl)
    linarith only [h,hx,hy,hz]
  have h1 := Ccap b d g pb qb rb
  have h2 := AB _ _ _ (Ccap a d g pa qb rb) (Ccap b c g pb qa rb) (Ccap b d e pb qb ra)
  have h3 := AB _ _ _ (Ccap a c g pa qa rb) (Ccap a d e pa qb ra) (Ccap b c e pb qa ra)
  have h4 := Ccap a c e pa qa ra
  have cut (P : Prop) [Decidable P] (x B : ℝ) (B0 : 0≤B) (h : |x|≤B) :
      |if P then x else 0|≤B := by
    split
    · exact h
    · simpa only [abs_zero] using B0
  have coeff (j : ℕ) : |F.coeff j|≤H := by
    rw [E]
    simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,mul_ite,mul_one,mul_zero]
    let u := if j=3 then b*d*g else 0
    let v := if j=2 then a*d*g+b*c*g+b*d*e else 0
    let s := if 1=j then a*c*g+a*d*e+b*c*e else 0
    let t := if j=0 then a*c*e else 0
    change |(u-v)+s-t|≤H
    have x := cut (j=3) _ _ (pow_nonneg A0 3) h1
    have y := cut (j=2) _ _ (mul_nonneg (by norm_num) (pow_nonneg A0 3)) h2
    have z := cut (1=j) _ _ (mul_nonneg (by norm_num) (pow_nonneg A0 3)) h3
    have w := cut (j=0) _ _ (pow_nonneg A0 3) h4
    change |u|≤A^3 at x
    change |v|≤3*A^3 at y
    change |s|≤3*A^3 at z
    change |t|≤A^3 at w
    dsimp only [H]
    linarith only [abs_sub ((u-v)+s) t,abs_add_le (u-v) s,abs_sub u v,x,y,z,w]
  have H0 : 0≤H := by dsimp only [H]; positivity
  have coeff' (j : Fin (n+3)) : |basis n p q r i j|≤H := by
    change |(F*X^(i:ℕ)).coeff j|≤H
    rw [coeff_mul_X_pow']
    split_ifs
    · exact coeff _
    · simpa only [abs_zero] using H0
  rw [EuclideanSpace.norm_eq]
  have sums : (∑j : Fin (n+3),‖basis n p q r i j‖^2)≤(n+3:ℕ)*H^2 := by
    simpa only [Real.norm_eq_abs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin (n+3) => H^2)
        (fun j _ => pow_le_pow_left₀ (abs_nonneg _) (coeff' j) 2))
  change √(∑j : Fin (n+3),‖basis n p q r i j‖^2)≤_
  apply (sqrt_le_sqrt sums).trans
  apply sqrt_le_iff.mpr
  have h : (1:ℝ)≤(n+3:ℕ) := Nat.one_le_cast.mpr (by omega)
  have d : (n+3:ℕ)*(H^2)≤((n+3:ℕ)*H)^2 := by
    calc
      _ ≤ ((n+3:ℕ):ℝ)^2*H^2 := mul_le_mul_of_nonneg_right
        (le_self_pow₀ h (by decide : (2:ℕ)≠0)) (sq_nonneg H)
      _ = _ := (mul_pow _ _ _).symm
  have eq : ((n+3:ℕ)*8*A^3:ℝ)=(n+3:ℕ)*H := by dsimp only [H];ring
  rw [eq]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) H0,d⟩

theorem pair_tilt (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ) (p q r : PrimitivePoint),n+3≤N.size →
      let M := exp (C*H N)
      |(p.a:ℝ)|≤M → |(p.b:ℝ)|≤M → |(q.a:ℝ)|≤M → |(q.b:ℝ)|≤M →
      |(r.a:ℝ)|≤M → |(r.b:ℝ)|≤M →
      let W := exp ((3*C+3)*H N)
      let e₁ := thetaError ((noise N:ℝ)/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2))
      let e₃ := thetaError ((noise N:ℝ)/W)
      (∀i,‖basis n p q r i‖≤W) ∧ e₁<1 ∧ e₃<1 ∧
      ((1+e₃)^n/(1-e₁)^(n+2))/((1-e₃)^n/(1+e₁)^(n+2))-1≤exp (-(102*H N))/4 := by
  have HC : 0≤3*C+3 := by positivity
  filter_upwards [Wave3GExactTilt.ratio (3*C+3) 102 HC (by norm_num),
    OriginalMainProxyRadial.sizePrice,IntegerInputScales.schedule 2,timeTop.eventually_ge_atTop 1]
    with N tilt sizes sched H1
  intro n p q r d M pa pb qa qb ra rb W e₁ e₃
  have H0 := zero_le_one.trans H1
  have M0 : 0<M := exp_pos _
  have W0 : 0<W := exp_pos _
  let F := sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2)
  have Fp : 0<F := sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr p.nonzero)))
  have Fs : F≤2*M := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have a := pow_le_pow_left₀ (abs_nonneg _) pa 2
    have b := pow_le_pow_left₀ (abs_nonneg _) pb 2
    rw [sq_abs] at a b
    nlinarith only [a,b,sq_nonneg M]
  have Wwide : 2*M≤W := by
    rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_add]
    apply exp_le_exp.mpr
    nlinarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),H1,mul_nonneg C0 H0]
  obtain ⟨t1,t3,ratio⟩ := tilt (n+2) n F W (by omega) (by omega) Fp W0 (Fs.trans Wwide) le_rfl
  refine ⟨fun i => ?_,t1,t3,ratio⟩
  have dim : ((n+3:ℕ):ℝ)≤exp (3*L N) := (Nat.cast_le.mpr d).trans sizes
  have L16 := sched.2.1
  have LL : (L N)^2≤(L N)^16 := pow_le_pow_right₀ (by linarith only [L16]) (by decide)
  have pay := sched.2.2.2.2.2.2.1
  have lg : log 8+3*L N≤3*H N := by
    nlinarith only [L16,LL,pay,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),
      mul_nonneg (sub_nonneg.mpr L16) (show 0≤L N by linarith only [L16])]
  calc
    _ ≤ (n+3:ℕ)*8*M^3 := basis_bound n p q r M M0.le pa pb qa qb ra rb i
    _ ≤ exp (3*L N)*8*M^3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right dim (by norm_num)) (pow_nonneg M0.le _)
    _ = exp (3*L N+log 8+3*(C*H N)) := by
      have eq : exp (3*(C*H N))=(exp (C*H N))^3 := by
        simpa only [Nat.cast_ofNat] using exp_nat_mul (C*H N) 3
      rw [exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<8),eq]
    _ ≤ W := exp_le_exp.mpr (by nlinarith only [lg])

end Wave3GBulkPrecision

#print axioms Wave3GBulkPrecision.basis_bound
#print axioms Wave3GBulkPrecision.pair_tilt
