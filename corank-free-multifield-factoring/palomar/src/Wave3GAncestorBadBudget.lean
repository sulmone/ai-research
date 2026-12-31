/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GScalarPlaneLaw
import all Wave3GAncestorPairDensity

@[expose] public section

noncomputable section
namespace Wave3GAncestorBadBudget

open Real Wave3GAncestorPlaneLaw
open Wave3GTripleKernel (PrimitivePoint)
open GaussianFibres KernelSmoothing CoefficientFibres
open scoped Classical
open private ref_positive source_basis_independent from Wave3GAncestorPairDensity

private theorem weight_nonneg {n : ℕ} {p q : PrimitivePoint} {c₀ : Fin (n+3)→ℤ}
    {s : ℝ} (spos : 0 < s) (i : Image p q q c₀) :
    0 ≤ Wave3GScalarPlaneLaw.referenceWeight s i := by
  let B₁ := LinearCoefficientFibre.columns (n+2) (LinearCoefficientFibre.realLine p.a p.b)
  let B₂ := column (n+1) ((pairPolynomial p.a p.b q.a q.b).map realMap)
  have nz : pairPolynomial p.a p.b q.a q.b ≠ 0 :=
    mul_ne_zero (EvaluationKernel.lineNonzero _ _ p.nonzero) (EvaluationKernel.lineNonzero _ _ q.nonzero)
  have mapped : (pairPolynomial p.a p.b q.a q.b).map realMap ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f:=realMap) Int.cast_injective).mpr nz
  have dg : ((pairPolynomial p.a p.b q.a q.b).map realMap).natDegree ≤ 2 :=
    (Polynomial.natDegree_map_le (f:=realMap)).trans (degreePair _ _ _ _ p.nonzero q.nonzero).le
  have s₁ := ref_positive spos B₁ (source_basis_independent (n+2) p) 0
  have s₂ := ref_positive spos B₂ (columnIndependent _ _ mapped dg) 0
  rw [reference_eq] at s₁ s₂
  have p₁ := pos_of_mul_pos_left s₁ (exp_pos _).le
  have p₂ := pos_of_mul_pos_left s₂ (exp_pos _).le
  exact mul_nonneg (div_nonneg p₂.le p₁.le) (exp_pos _).le

/-- A 26-unit Gaussian exceptional-mass debit becomes a 53-unit debit
on the actual finite tape conditioned on the exact ancestor. -/
theorem bad_budget {n : ℕ} (p q : PrimitivePoint)
    (distinct : Wave3GTripleKernel.separate p q) (different : Wave3GTriplePlane.slope p ≠ Wave3GTriplePlane.slope q)
    (c₀ : Fin (n+3)→ℤ) (j σ : ℕ) (large : 64 ≤ j) (degrees : n+3 ≤ j) (σpos : 0 < σ)
    {W : ℝ} (Wpos : 0 < W)
    (pA : |(p.a:ℝ)| ≤ W) (pB : |(p.b:ℝ)| ≤ W) (qA : |(q.a:ℝ)| ≤ W) (qB : |(q.b:ℝ)| ≤ W)
    (L d : ℝ) (Lpos : 0 < L)
    (test : ℚ → ℝ) (testBounds : ∀ z, 0 ≤ test z ∧ test z ≤ 1) :
    let E := {c : Fin (n+3)→ℤ | read p c = read p c₀}
    let e₁ := thetaError ((σ:ℝ)/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2))
    let e₂ := thetaError ((σ:ℝ)/(sqrt 6*W^2))
    let low := (1-e₂)^(n+1)/(1+e₁)^(n+2)
    let high := (1+e₂)^(n+1)/(1-e₁)^(n+2)
    let b := Wave3GScalarPlaneLaw.referenceWeight (p:=p) (q:=q) (c₀:=c₀) σ
    e₁ < 1 → e₂ < 1 → high/low-1 ≤ 1 →
    L ≤ OriginalSignedRootTape.mass σ E → 4*exp (-(j:ℝ)^10) ≤ L →
    8*exp (-(j:ℝ)^10)/L ≤ d →
    FibreWeights.mean b (fun i => test i.val.1) ≤ 26*d →
    OriginalSignedRootTape.finiteMean j σ E (fun c => test (read q c)) ≤ 53*d := by
  intro E e₁ e₂ low high b e1 e2 error floor small fine model
  have bounded (c : Fin (n+3) → ℤ) : |test (read q c)| ≤ 1 := by
    rw [abs_of_nonneg (testBounds _).1]
    exact (testBounds _).2
  have transport := Wave3GScalarPlaneLaw.marginal_transport p q distinct different c₀ (s := (σ:ℝ)) (W := W)
    (Nat.one_le_cast.mpr σpos) Wpos pA pB qA qB e2 e1 test
    (fun z => (abs_of_nonneg (testBounds z).1).symm ▸ (testBounds z).2)
  have b0 (i : Image p q q c₀) : 0 ≤ b i := weight_nonneg (Nat.cast_pos.mpr σpos) i
  have model0 : 0 ≤ FibreWeights.mean b (fun i => test i.val.1) :=
    div_nonneg (tsum_nonneg (fun i => mul_nonneg (b0 i) (testBounds _).1)) (tsum_nonneg b0)
  change |FibreWeights.conditioned (CoefficientLaw.raw σ) id E (fun c => test (read q c))| ≤
    |FibreWeights.mean b (fun i : Image p q q c₀ => test i.val.1)| +
      (high/low-1)*FibreWeights.mean b (fun i : Image p q q c₀ => |test i.val.1|) at transport
  simp only [abs_of_nonneg model0, abs_of_nonneg (testBounds _).1] at transport
  have cost := mul_le_of_le_one_left model0 error
  have ideal : FibreWeights.conditioned (CoefficientLaw.raw σ) id E (fun c => test (read q c)) ≤
      52*d := (le_abs_self _).trans (transport.trans (by linarith only [model,cost]))
  have tape := (OriginalSignedRootTape.compare j σ large σpos degrees E _ bounded Lpos floor small).2.2
  have time := (abs_le.mp tape).2.trans fine
  linarith only [ideal,time]

end Wave3GAncestorBadBudget

#print axioms Wave3GAncestorBadBudget.bad_budget
