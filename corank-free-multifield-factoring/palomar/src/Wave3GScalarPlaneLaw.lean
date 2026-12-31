/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorMarginal
public import Wave3GAncestorPlaneLaw
import all Wave3GAncestorPlaneLaw

@[expose] public section

noncomputable section
namespace Wave3GScalarPlaneLaw

open Wave3GTripleKernel (PrimitivePoint)
open Wave3GTriplePlane (slope)
open Wave3GAncestorPlaneLaw
open CoefficientFibres EvaluationPlane KernelSmoothing GaussianFibres Real
open scoped Classical

open private mass_eq raw_positive pullback_mean represent from Wave3GAncestorPlaneLaw

def referenceWeight {n : ℕ} {p q : PrimitivePoint} {c₀ : Fin (n+3)→ℤ}
    (s : ℝ) (i : Image p q q c₀) : ℝ :=
  let B₁ := LinearCoefficientFibre.columns (n+2) (LinearCoefficientFibre.realLine p.a p.b)
  let B₂ := column (n+1) ((pairPolynomial p.a p.b q.a q.b).map realMap)
  let l := remove (row (n+3) (slope p)) (row (n+3) (slope q))
  (scaleProduct s B₂ / scaleProduct s B₁)*gaussian s (normalized l (coefficientVector (representative i).val))

private theorem repeated_indicator {n : ℕ} (p q : PrimitivePoint) (u : Fin (n+3)→ℤ) (s : ℝ) :
    let E := {z | read p z = read p u}
    let S := {z | read q z = read q u}
    let D := {z | Wave3GTripleKernel.sameValues p q q u z}
    FibreWeights.conditioned (CoefficientLaw.raw s) id E (S.indicator (fun _ => 1)) =
      FibreWeights.conditioned (CoefficientLaw.raw s) id E (D.indicator (fun _ => 1)) := by
  intro E S D
  have eq : E.indicator (S.indicator (fun _ => (1:ℝ))) =
      E.indicator (D.indicator (fun _ => (1:ℝ))) := by
    funext z
    by_cases he : z ∈ E
    · have pz : read p z = read p u := he
      by_cases hs : z ∈ S
      · have qz : read q z = read q u := hs
        have hz : z ∈ D := ⟨pz,qz,qz⟩
        simp [he,hs,hz]
      · have hz : z ∉ D := fun d => hs d.2.1
        simp [he,hs,hz]
    · simp [he]
  unfold FibreWeights.conditioned
  simp only [id_eq, eq]

/-- Compare single-site scores on the exact-source dyadic model with
their projected Gaussian marginal on the reachable scalar image. -/
theorem marginal_transport {n : ℕ} (p q : PrimitivePoint)
    (distinct : Wave3GTripleKernel.separate p q) (different : slope p ≠ slope q)
    (c₀ : Fin (n+3)→ℤ) {s W : ℝ} (s1 : 1 ≤ s) (Wpos : 0 < W)
    (pA : |(p.a:ℝ)|≤W) (pB : |(p.b:ℝ)|≤W) (qA : |(q.a:ℝ)|≤W) (qB : |(q.b:ℝ)|≤W)
    (small₂ : thetaError (s/(sqrt 6*W^2)) < 1)
    (small₁ : thetaError (s/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2)) < 1)
    (test : ℚ→ℝ) (bounded : ∀ x, |test x|≤1) :
    let E := {c : Fin (n+3)→ℤ | read p c = read p c₀}
    let e₁ := thetaError (s/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2))
    let e₂ := thetaError (s/(sqrt 6*W^2))
    let low := (1-e₂)^(n+1)/(1+e₁)^(n+2)
    let high := (1+e₂)^(n+1)/(1-e₁)^(n+2)
    let b := referenceWeight (p:=p) (q:=q) (c₀:=c₀) s
    |FibreWeights.conditioned (CoefficientLaw.raw s) id E (fun c => test (read q c))| ≤
      |FibreWeights.mean b (fun i => test i.val.1)| +
        (high/low-1)*FibreWeights.mean b (fun i => |test i.val.1|) := by
  intro E e₁ e₂ low high b
  let a := fun c : Fibre p c₀ => CoefficientLaw.raw s c.val
  let T := ∑' c,a c
  let A := fun i : Image p q q c₀ => CoefficientLaw.mass a (locate q q) i / T
  have spos := zero_lt_one.trans_le s1
  have e10 : 0 ≤ e₁ := thetaErrorNonneg (div_pos spos (sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr p.nonzero)))))
  have e20 : 0 ≤ e₂ := thetaErrorNonneg (div_pos spos
    (mul_pos (sqrt_pos.mpr (by norm_num : (0:ℝ)<6)) (sq_pos_of_pos Wpos)))
  have lpos : 0 < low := div_pos (pow_pos (sub_pos.mpr small₂) _) (pow_pos (by linarith only [e10]) _)
  have upos : 0 < high := div_pos (pow_pos (by linarith only [e20]) _) (pow_pos (sub_pos.mpr small₁) _)
  have rawSum : Summable a := (CoefficientLaw.summable s1).subtype _
  have raw0 (c : Fibre p c₀) : 0 ≤ a c := (exp_pos _).le
  have Tpos : 0 < T := raw_positive p c₀ s s1
  have ASum : Summable A := (CoefficientLaw.massSummable (locate q q) a rawSum raw0).div_const _
  have Apos (i : Image p q q c₀) : 0 < A i := by
    apply div_pos _ Tpos
    have hit : locate q q (representative i) = i := Subtype.ext (represent i)
    exact FibreWeights.positive (rawSum.subtype _) (fun c => raw0 c.val)
      (j:=⟨representative i,hit⟩) (exp_pos _)
  have sand (i : Image p q q c₀) : low*b i ≤ A i ∧ A i ≤ high*b i := by
    let u := representative i
    have range := Wave3GAncestorMarginal.ellipse_bounds (n:=n+1) p q distinct different u.val
      spos Wpos pA pB qA qB small₂ small₁
    let E' := {z : Fin (n+3) → ℤ | read p z = read p u.val}
    let S := {z : Fin (n+3) → ℤ | read q z = read q u.val}
    let D := {z : Fin (n+3) → ℤ | Wave3GTripleKernel.sameValues p q q u.val z}
    have equality : FibreWeights.conditioned (CoefficientLaw.raw s) id E'
        (S.indicator (fun _ => 1)) = A i := by
      have substScore := repeated_indicator p q u.val s
      change FibreWeights.conditioned (CoefficientLaw.raw s) id E' (S.indicator (fun _ => 1)) =
        FibreWeights.conditioned (CoefficientLaw.raw s) id E' (D.indicator (fun _ => 1)) at substScore
      have probability := Wave3GAncestorPairDensity.conditional_pair_probability p q q u.val s
      change FibreWeights.conditioned (CoefficientLaw.raw s) id E' (D.indicator (fun _ => 1)) =
        (∑' z : D, CoefficientLaw.raw s z.val) / (∑' z : E', CoefficientLaw.raw s z.val) at probability
      have same : E'=E := by unfold E'; rw [u.property]
      rw [substScore, probability, same]
      change (∑' z : D, CoefficientLaw.raw s z.val)/T =
        CoefficientLaw.mass a (locate q q) i / T
      rw [mass_eq]
      rfl
    change low*b i ≤ FibreWeights.conditioned (CoefficientLaw.raw s) id E' (S.indicator (fun _ => 1)) ∧
      FibreWeights.conditioned (CoefficientLaw.raw s) id E' (S.indicator (fun _ => 1)) ≤ high*b i at range
    rwa [equality] at range
  have bp (i : Image p q q c₀) : 0 < b i :=
    pos_of_mul_pos_right ((Apos i).trans_le (sand i).2) upos.le
  have bs : Summable b := Summable.of_nonneg_of_le (fun _ => (bp _).le)
    (fun i => (le_div_iff₀ lpos).mpr (by simpa only [mul_comm] using (sand i).1))
    (ASum.div_const _)
  let k := locate q q (⟨c₀,rfl⟩ : Fibre p c₀)
  have totalPos : 0 < ∑' i,b i := FibreWeights.positive bs (fun i => (bp i).le) (bp k)
  have order : low ≤ high := le_of_mul_le_mul_right ((sand k).1.trans (sand k).2) (bp k)
  have eq := pullback_mean p q q c₀ s s1 (fun z => test z.1) (fun z => bounded z.1)
  change FibreWeights.conditioned (CoefficientLaw.raw s) id E (fun c => test (read q c)) =
    FibreWeights.mean A (fun i : Image p q q c₀ => test i.val.1) at eq
  rw [eq]
  exact FibreWeights.tilted lpos order ASum bs (fun i => (bp i).le) totalPos
    (fun i => (sand i).1) (fun i => (sand i).2) (fun i => test i.val.1) (fun i => bounded i.val.1)

end Wave3GScalarPlaneLaw

#print axioms Wave3GScalarPlaneLaw.marginal_transport
