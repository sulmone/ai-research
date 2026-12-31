/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPhysicalBadSite
public import Wave3GProjectedSingleLaw
import all Wave3GAncestorBadBudget

@[expose] public section

noncomputable section
namespace Wave3GPhysicalSingleLaw

open Real CoefficientFibres GaussianFibres GaussianContent
open Wave3GPhysicalAxes Wave3GAncestorPlaneLaw Wave3GScalarReference
open Wave3GScalarProgression (cofactor)
open FifthSourceIdealPair (multiplier)
open scoped Classical
open private weight_nonneg from Wave3GAncestorBadBudget
set_option maxHeartbeats 2300000
set_option maxRecDepth 13000

/-- The ordinary score on the exact Gaussian ancestor fibre. -/
theorem ideal {n Q r : ℕ} (f : FieldIncidences.Form (n+3)) (v w : ℕ×ℕ)
    (vb : 0<v.2) (wb : 0<w.2) (vp : v.1.Coprime v.2) (wp : w.1.Coprime w.2)
    (vstep : multiplier Q r v≠0) (wstep : multiplier Q r w≠0)
    (distinct : Wave3GTripleKernel.separate (primitive v vb vp) (primitive w wb wp))
    (different : (v.1:ℝ)/v.2≠(w.1:ℝ)/w.2)
    (c₀ : Fin (n+3)→ℤ) (D : ℤ) (D0 : D≠0)
    (σ : ℕ) (σpos : 0<σ)
    (a : ℤ) (h : ℕ) (h0 : 0<h) (M A : ℝ)
    (M0 : 0<M) (F : ℕ→ℝ) (F1 : ∀i,0≤F i ∧ F i≤1) :
    let p := primitive v vb vp
    let q := primitive w wb wp
    let E := {c : Fin (n+3)→ℤ | read p c=read p c₀}
    let G := cofactor (Q:=Q) (r:=r) f w D
    let T := width (n+1) Q r v w D σ
    let C := center (Q:=Q) (r:=r) f v w D c₀
    let e₁ := thetaError ((σ:ℝ)/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2))
    let e₂ := thetaError ((σ:ℝ)/(sqrt 6*M^2))
    |(p.a:ℝ)|≤M → |(p.b:ℝ)|≤M → |(q.a:ℝ)|≤M → |(q.b:ℝ)|≤M →
    e₁<1 → e₂<1 → ((1+e₂)^(n+1)/(1-e₁)^(n+2))/((1-e₂)^(n+1)/(1+e₁)^(n+2))-1≤1 →
    (∀ c : Fibre p c₀, D∣Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w c.val) →
    Set.range (fun i : Image p q q c₀ => G i.val.1)=Set.range (fun i : ℤ => (value a h i:ℚ)) →
    FibreWeights.mean (GaussianContent.w a h T C) (fun i => F (value a h i).natAbs)≤A →
    |FibreWeights.conditioned (CoefficientLaw.raw σ) id E
      (fun c => F (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w c/D).natAbs)|≤2*A := by
  intro p q E G T C e₁ e₂ pA pB qA qB e1 e2 tilt divides images upper
  let u (z : ℤ) := F z.natAbs
  let score (z : ℚ) := u ⌊G z⌋
  have score0 (z : ℚ) : 0≤score z := (F1 _).1
  have unit (z : ℚ) : |score z|≤1 := by rw [abs_of_nonneg (score0 z)];exact (F1 _).2
  have obs : E.indicator (fun c => u (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w c/D))=
      E.indicator (fun c => score (read q c)) := by
    funext c
    by_cases hc : c∈E
    · rw [Set.indicator_of_mem hc,Set.indicator_of_mem hc]
      exact (Wave3GScalarProgression.physical_score f w wb wp D c (divides ⟨c,hc⟩) u).symm
    · rw [Set.indicator_of_notMem hc,Set.indicator_of_notMem hc]
  have rawEq :
      FibreWeights.conditioned (CoefficientLaw.raw σ) id E
        (fun c => u (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w c/D))=
      FibreWeights.conditioned (CoefficientLaw.raw σ) id E (fun c => score (read q c)) := by
    unfold FibreWeights.conditioned
    simp only [id_eq,obs]
  change |FibreWeights.conditioned (CoefficientLaw.raw σ) id E
    (fun c => u (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w c/D))|≤_
  rw [rawEq]
  have image := Wave3GScalarProgression.progression_mean (p:=p) (q:=q) (c₀:=c₀)
    σ T C G (Wave3GPhysicalBadSite.cofactor_injective f w wb wstep D D0) a h h0 u images
    (exact_weight f v w vb wb vp wp vstep wstep different c₀ D D0 σ (Nat.cast_pos.mpr σpos) divides)
  have sl : Wave3GTriplePlane.slope p≠Wave3GTriplePlane.slope q := by
    simpa only [p,q,Wave3GTriplePlane.slope,primitive,Int.cast_natCast] using different
  have compare := Wave3GScalarPlaneLaw.marginal_transport p q distinct sl c₀
    (s:=σ) (W:=M) (Nat.one_le_cast.mpr σpos) M0 pA pB qA qB e2 e1 score unit
  let wgt := Wave3GScalarPlaneLaw.referenceWeight (p:=p) (q:=q) (c₀:=c₀) σ
  let B := FibreWeights.mean wgt (fun i => score i.val.1)
  let e := ((1+e₂)^(n+1)/(1-e₁)^(n+2))/((1-e₂)^(n+1)/(1+e₁)^(n+2))-1
  have w0 (i : Image p q q c₀) : 0≤wgt i := weight_nonneg (Nat.cast_pos.mpr σpos) i
  have B0 : 0≤B := div_nonneg (tsum_nonneg (fun i => mul_nonneg (w0 i) (score0 _))) (tsum_nonneg w0)
  have Bcap : B≤A := image.trans_le upper
  change |FibreWeights.conditioned (CoefficientLaw.raw σ) id E (fun c => score (read q c))|≤
    |B|+e*FibreWeights.mean wgt (fun i => |score i.val.1|) at compare
  simp only [abs_of_nonneg B0,abs_of_nonneg (score0 _)] at compare
  have c := (mul_le_mul_of_nonneg_right tilt B0).trans_eq (one_mul B)
  change e*B≤B at c
  exact compare.trans (show B+e*B≤2*A by linarith only [Bcap,c])

/-- The positive ordinary diagonal on the same exact ancestor tape
reads the actual divided scalar. The Gaussian upper price is charged
once along with the exact finite-tape error. -/
theorem actual {n Q r : ℕ} (f : FieldIncidences.Form (n+3)) (v w : ℕ×ℕ)
    (vb : 0<v.2) (wb : 0<w.2) (vp : v.1.Coprime v.2) (wp : w.1.Coprime w.2)
    (vstep : multiplier Q r v≠0) (wstep : multiplier Q r w≠0)
    (distinct : Wave3GTripleKernel.separate (primitive v vb vp) (primitive w wb wp))
    (different : (v.1:ℝ)/v.2≠(w.1:ℝ)/w.2)
    (c₀ : Fin (n+3)→ℤ) (D : ℤ) (D0 : D≠0)
    (j σ : ℕ) (σpos : 0<σ) (large : 64≤j) (degree : n+3≤j)
    (a : ℤ) (h : ℕ) (h0 : 0<h) (M floor A err : ℝ)
    (M0 : 0<M) (floor0 : 0<floor) (F : ℕ→ℝ) (F1 : ∀i,0≤F i ∧ F i≤1) :
    let p := primitive v vb vp
    let q := primitive w wb wp
    let E := {c : Fin (n+3)→ℤ | read p c=read p c₀}
    let G := cofactor (Q:=Q) (r:=r) f w D
    let T := width (n+1) Q r v w D σ
    let C := center (Q:=Q) (r:=r) f v w D c₀
    let e₁ := thetaError ((σ:ℝ)/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2))
    let e₂ := thetaError ((σ:ℝ)/(sqrt 6*M^2))
    |(p.a:ℝ)|≤M → |(p.b:ℝ)|≤M → |(q.a:ℝ)|≤M → |(q.b:ℝ)|≤M →
    e₁<1 → e₂<1 → ((1+e₂)^(n+1)/(1-e₁)^(n+2))/((1-e₂)^(n+1)/(1+e₁)^(n+2))-1≤1 →
    floor≤OriginalSignedRootTape.mass σ E → 4*exp (-(j:ℝ)^10)≤floor →
    8*exp (-(j:ℝ)^10)/floor≤err →
    (∀ c : Fibre p c₀, D∣Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w c.val) →
    Set.range (fun i : Image p q q c₀ => G i.val.1)=Set.range (fun i : ℤ => (value a h i:ℚ)) →
    FibreWeights.mean (GaussianContent.w a h T C) (fun i => F (value a h i).natAbs)≤A →
    |OriginalSignedRootTape.finiteMean j σ E
      (fun c => F (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w c/D).natAbs)|≤2*A+err := by
  intro p q E G T C e₁ e₂ pA pB qA qB e1 e2 tilt mass small fine divides images upper
  let test (z : Fin (n+3)→ℤ) := F (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w z/D).natAbs
  have unit (z : Fin (n+3)→ℤ) : |test z|≤1 := by
    rw [abs_of_nonneg (F1 _).1]
    exact (F1 _).2
  have idl := ideal f v w vb wb vp wp vstep wstep distinct different c₀ D D0 σ σpos a h h0 M A M0 F F1
    pA pB qA qB e1 e2 tilt divides images upper
  have raw := (OriginalSignedRootTape.compare j σ large σpos degree E test unit floor0 mass small).2.2
  have d := abs_sub_le (OriginalSignedRootTape.finiteMean j σ E test)
    (FibreWeights.conditioned (CoefficientLaw.raw σ) id E test) 0
  rw [sub_zero,sub_zero] at d
  exact d.trans ((add_le_add (raw.trans fine) idl).trans_eq (add_comm _ _))

end Wave3GPhysicalSingleLaw

#print axioms Wave3GPhysicalSingleLaw.actual
#print axioms Wave3GPhysicalSingleLaw.ideal
