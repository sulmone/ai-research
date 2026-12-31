/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPairProgression
public import Wave3GOrientedGrid
import all Wave3GAncestorPairDensity

@[expose] public section

noncomputable section
namespace Wave3GPairPlaneTransfer

open Real GaussianFibres GaussianMarginals CoefficientFibres EvaluationPlane KernelSmoothing
open Wave3GAncestorPlaneLaw Wave3GAncestorPairDensity Wave3GProjectedGridIntegral
open Wave3GTripleKernel (PrimitivePoint)
open Wave3GTriplePlane (slope)
open scoped Classical RealInnerProductSpace
open private ref_positive source_basis_independent from Wave3GAncestorPairDensity
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000

/-- Convert the literal physical coordinate into the oriented
standardized coordinate of the ancestor-projected Gaussian. -/
theorem oriented_coordinate {d : ℕ} (v x : Space d) (v0 : v≠0)
    (s t c y : ℝ) (sp : 0<s) (t0 : t≠0) (h : y=c+t*⟪v,x⟫) :
    (y-c)/(s*|t| *‖v‖)=(t/|t|)*(normalized v x/s) := by
  unfold normalized
  rw [h]
  field_simp [sp.ne',abs_ne_zero.mpr t0,norm_ne_zero_iff.mpr v0]
  ring

theorem orientation_unit (t : ℝ) (t0 : t≠0) : (t/|t|)^2=1 := by
  rw [div_pow,sq_abs,div_self (pow_ne_zero _ t0)]

open Wave3GPhysicalAxes
open Wave3GScalarProgression (cofactor)

/-- The rational pair read has the same physical center and stretch
as the exact integer on the ancestor fibre. -/
theorem rational_projected {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v w : ℕ×ℕ)
    (vb : 0<v.2) (wb : 0<w.2) (vp : v.1.Coprime v.2) (wp : w.1.Coprime w.2)
    (vm : FifthSourceIdealPair.multiplier Q r v≠0)
    (c₀ : Fin (n+2)→ℤ) (c : Fibre (primitive v vb vp) c₀) (D : ℤ) :
    let U := axis n v
    let V := axis n w
    let T := stretch n Q r w/(D:ℝ)
    let C := (FieldIncidences.evaluation f w:ℝ)/D+
      T*(coefficient U V*⟪U,coefficientVector c₀⟫)
    (cofactor (Q:=Q) (r:=r) f w D (read (primitive w wb wp) c.val):ℝ)=
      C+T*⟪remove U V,coefficientVector c.val⟫ := by
  intro U V T C
  have e := (Wave3GAncestorLaw.evaluation_fibre f v vb vm c.val c₀).mpr c.property
  have p := fixed_projection f v vb vm c₀ c.val e
  change ⟪U,coefficientVector c.val⟫=⟪U,coefficientVector c₀⟫ at p
  have q := congrArg (fun z : ℚ => (z:ℝ)) (rational_value (Q:=Q) (r:=r) f w wb wp c.val)
  push_cast at q
  have phys : (cofactor (Q:=Q) (r:=r) f w D (read (primitive w wb wp) c.val):ℝ)=
      (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w c.val:ℝ)/D := by
    unfold cofactor
    push_cast
    rw [q]
  rw [phys,linear_value f w wb]
  dsimp only [C,T]
  rw [remove_eq,inner_sub_left,real_inner_smul_left,p]
  ring

private theorem prefactor_positive {n : ℕ} (p q r : PrimitivePoint)
    (pq : Wave3GTripleKernel.separate p q) (pr : Wave3GTripleKernel.separate p r)
    (qr : Wave3GTripleKernel.separate q r) (c : Fin (n+3)→ℤ) {s W : ℝ}
    (s1 : 1≤s) (Wpos : 0<W) (bound : ∀i,‖Wave3GTripleMass.basis n p q r i‖≤W)
    (small : thetaError (s/W)<1) :
    0<scaleProduct s (Wave3GTripleMass.basis n p q r)/
      scaleProduct s (LinearCoefficientFibre.columns (n+2) (LinearCoefficientFibre.realLine p.a p.b)) := by
  have sp := zero_lt_one.trans_le s1
  let A := {z // Wave3GTripleKernel.sameValues p q r c z}
  have raw : 0<∑' z : A,CoefficientLaw.raw s z.val :=
    FibreWeights.positive ((CoefficientLaw.summable s1).subtype _) (fun _ => (exp_pos _).le)
      (j:=⟨c,rfl,rfl,rfl⟩) (exp_pos _)
  have ⟨_,upper⟩ := Wave3GTripleMass.gaussian_fibre p q r pq pr qr c sp Wpos bound small
  have base := ref_positive sp _ (source_basis_independent (n+2) p) (coefficientVector c)
  have z0 := thetaErrorNonneg (div_pos sp Wpos)
  have pos := pos_of_mul_pos_right (raw.trans_le upper) (pow_nonneg (by linarith only [z0]) n)
  rw [reference_eq] at base pos
  exact div_pos (pos_of_mul_pos_left pos (exp_pos _).le) (pos_of_mul_pos_left base (exp_pos _).le)

private theorem weight_sum {k m m' : ℕ} (x : Coordinate k m) (y : Coordinate k m')
    (ρ τ : ℝ) (tp : 0<τ) (ax : thetaError (1*x.width/m)≤1/2)
    (ay : thetaError (τ*y.width/m')≤1/2) :
    Summable (fun z : Tag k => joint (x.axis z.1) (y.axis z.1) ρ τ z.2) := by
  apply (summable_prod_of_nonneg (fun _ => (exp_pos _).le)).mpr
  refine ⟨?_,Summable.of_finite⟩
  intro j
  change Summable (fun z : ℤ×ℤ => joint (x.axis j) (y.axis j) ρ τ z)
  simp_rw [factor (x.axis j) (y.axis j) tp
    (show thetaError (1*(x.axis j).width/(x.axis j).step)≤1/2 from ax)
    (show thetaError (τ*(y.axis j).width/(y.axis j).step)≤1/2 from ay)]
  exact GaussianPair.gridSummable _ _ _ _

/-- Transfer the actual signed projected grid bound to the exact
ancestor-conditioned coefficient law. The score is read on its
reachable pair image through the positive-step grid equivalence. -/
theorem transport {n k m m' : ℕ} (kp : 0<k) (p q r : PrimitivePoint)
    (pq : Wave3GTripleKernel.separate p q) (pr : Wave3GTripleKernel.separate p r)
    (qr : Wave3GTripleKernel.separate q r)
    (spq : slope p≠slope q) (spr : slope p≠slope r) (sqr : slope q≠slope r)
    (pCap : |slope p|≤1) (qCap : |slope q|≤1) (c₀ : Fin (n+3)→ℤ) {s W : ℝ}
    (s1 : 1≤s) (Wpos : 0<W) (bound : ∀i,‖Wave3GTripleMass.basis n p q r i‖≤W)
    (small₃ : thetaError (s/W)<1)
    (small₁ : thetaError (s/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2))<1)
    (x : Coordinate k m) (y : Coordinate k m')
    (e : Tag k ≃ Image p q r c₀) (sgL sgR : ℝ) (sgL1 : sgL^2=1) (sgR1 : sgR^2=1)
    (test : ℚ×ℚ→ℝ) (testUnit : ∀i,|test i|≤1) (G : Tag k→ℝ) (M err : ℝ) (err0 : 0≤err) :
    let U := row (n+3) (slope p)
    let V := remove U (row (n+3) (slope q))
    let R := remove U (row (n+3) (slope r))
    let τ := sine V R
    let ρ := sgL*sgR*correlation V R
    let w := fun z : Tag k => joint (x.axis z.1) (y.axis z.1) ρ τ z.2
    let E := {c : Fin (n+3)→ℤ | read p c=read p c₀}
    let e₁ := thetaError (s/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2))
    let e₃ := thetaError (s/W)
    let lo := (1-e₃)^n/(1+e₁)^(n+2)
    let hi := (1+e₃)^n/(1-e₁)^(n+2)
    thetaError (1*x.width/m)≤1/2 → thetaError (τ*y.width/m')≤1/2 →
    (∀j,coord (x.axis j.1) j.2.1 = sgL*(normalized V (coefficientVector (representative (e j)).val)/s)) →
    (∀j,coord (y.axis j.1) j.2.2 = sgR*(normalized R (coefficientVector (representative (e j)).val)/s)) →
    (∀j,G j=test (e j).val) → |FibreWeights.mean w G|≤M → hi/lo-1≤err →
    |FibreWeights.conditioned (CoefficientLaw.raw s) id E (fun c => test (pair q r c))|≤M+err := by
  intro U V R τ ρ w E e₁ e₃ lo hi ax ay first second score budget precise
  have V0 : V≠0 := transverse (n+1) spq
  have R0 : R≠0 := transverse (n+1) spr
  have t0 : remove V R≠0 := by
    intro zero
    have gap := Wave3GProjectedRows.conditional_separation n (slope p) (slope q) (slope r) pCap qCap
    change |(slope r-slope p)*(slope r-slope q)|≤4*‖remove V R‖ at gap
    rw [zero,norm_zero,mul_zero] at gap
    exact (not_le_of_gt (abs_pos.mpr (mul_ne_zero (sub_ne_zero.mpr spr.symm) (sub_ne_zero.mpr sqr.symm)))) gap
  have tp : 0<τ := div_pos (norm_pos_iff.mpr t0) (norm_pos_iff.mpr R0)
  let K := scaleProduct s (Wave3GTripleMass.basis n p q r)/
    scaleProduct s (LinearCoefficientFibre.columns (n+2) (LinearCoefficientFibre.realLine p.a p.b))
  have Kp := prefactor_positive p q r pq pr qr c₀ s1 Wpos bound small₃
  have weight (i : Image p q r c₀) : referenceWeight s i=K*w (e.symm i) := by
    let j := e.symm i
    have h : e j=i := e.apply_symm_apply i
    have eq := Wave3GAncestorReindex.gaussian V R (coefficientVector (representative i).val)
      (zero_lt_one.trans_le s1) V0 R0 t0 (x.axis j.1) (y.axis j.1) j.2 sgL sgR sgL1 sgR1
      (by simpa only [h] using first j) (by simpa only [h] using second j)
    exact congrArg (fun z => K*z) eq
  have sw : Summable w := weight_sum x y ρ τ tp ax ay
  let j0 : Tag k := (⟨0,kp⟩,0,0)
  have w0 (j : Tag k) : 0≤w j := (exp_pos _).le
  have wpos := FibreWeights.positive sw w0 (j:=j0) (exp_pos _)
  have obs := signed_transport p q r pq pr qr spq spr sqr pCap qCap c₀ s1 Wpos bound small₃ small₁ test testUnit
  change |FibreWeights.conditioned (CoefficientLaw.raw s) id E (fun c => test (pair q r c))|≤
    |FibreWeights.mean (referenceWeight s) (fun i : Image p q r c₀ => test i.val)|+
       (hi/lo-1)*FibreWeights.mean (referenceWeight s) (fun i : Image p q r c₀ => |test i.val|) at obs
  rw [Wave3GAncestorGridLaw.reindex_mean e.symm _ _ _ K Kp weight,
    Wave3GAncestorGridLaw.reindex_mean e.symm _ _ _ K Kp weight] at obs
  simp only [Equiv.symm_symm,←score] at obs
  have weightUnit := GaussianCellAssembly.boundedMean w G sw w0 wpos (fun j => by rw [score];exact testUnit _)
  have mean0 : 0≤FibreWeights.mean w (fun j => |G j|) :=
    div_nonneg (tsum_nonneg (fun j => mul_nonneg (w0 j) (abs_nonneg _))) wpos.le
  have comp := (mul_le_mul_of_nonneg_right precise mean0).trans (mul_le_of_le_one_right err0 weightUnit)
  exact obs.trans (add_le_add budget comp)

end Wave3GPairPlaneTransfer

#print axioms Wave3GPairPlaneTransfer.transport
