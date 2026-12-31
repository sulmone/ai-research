/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorPlaneLaw
public import PhysicalPairOmission
public import GaussianCellAssembly
import all PhysicalPairOmission
import all GaussianCellAssembly

@[expose] public section

noncomputable section
namespace Wave3GAncestorGridLaw

open Real CoefficientFibres KernelSmoothing EvaluationPlane GaussianFibres
open Wave3GAncestorPlaneLaw Wave3GAncestorPairDensity
open Wave3GTripleKernel (PrimitivePoint)
open Wave3GTriplePlane (slope)
open Finset
open scoped Classical

/-- The weight from the projected rows is Brown's generic bivariate
Gaussian on axes with the same coordinates. -/
theorem gaussian_joint {d : ℕ} (l r x : Space d) {s : ℝ} (spos : 0 < s)
    (l0 : l ≠ 0) (r0 : r ≠ 0) (transverse : remove l r ≠ 0)
    (a b : GaussianMarginals.Axis) (k : ℤ×ℤ) (sign : ℝ) (hsign : sign^2 = 1)
    (first : GaussianMarginals.coord a k.1 = sign*(normalized l x/s))
    (second : GaussianMarginals.coord b k.2 = sign*(normalized r x/s)) :
    gaussian s ‖lift l r x‖ = GaussianMarginals.joint a b (correlation l r) (sine l r) k := by
  have nz : sine l r ≠ 0 :=
    div_ne_zero (norm_ne_zero_iff.mpr transverse) (norm_ne_zero_iff.mpr r0)
  unfold gaussian GaussianMarginals.joint GaussianCells.weight GaussianCells.Q
  rw [div_pow, liftNorm _ _ _ l0 transverse, normalizedPerp _ _ _ l0 r0 transverse,
    first, second]
  congr 1
  field_simp [spos.ne', nz]
  ring_nf
  rw [hsign]
  ring

/-- Sum arithmetic rectangle bounds over a finite cover of a
coordinate grid and charge the omitted Gaussian mass once. -/
theorem grid_sum {A I : Type*} [DecidableEq A] (tiles : Finset I) (tile : I → Finset A)
    (dis : (tiles : Set I).PairwiseDisjoint tile) (w f : A → ℝ)
    (ws : Summable w) (w0 : ∀ i, 0 ≤ w i) (wp : 0 < ∑' i,w i) (test : ∀ i, |f i| ≤ 1)
    (outside : Set A) (cover : ∀ i, i ∉ tiles.biUnion tile → i ∈ outside)
    {localDebit tailDebit : ℝ} (l0 : 0 ≤ localDebit)
    (localPrice : ∀ t ∈ tiles, |∑ i ∈ tile t, w i*f i| ≤ localDebit*∑ i ∈ tile t, w i)
    (tailPrice : PhysicalGaussianTails.odds w outside ≤ tailDebit) :
    |FibreWeights.mean w f| ≤ localDebit + tailDebit :=
  GaussianCellAssembly.collect tiles tile dis w f ws w0 wp test l0 localPrice
    (PhysicalPairOmission.complement w w0 ws wp (tiles.biUnion tile) outside cover tailPrice)

/-- Reindex a Gaussian mean by an exact grid equivalence and cancel a
common positive scale. -/
theorem reindex_mean {A B : Type*} (e : A ≃ B) (w : A → ℝ) (v : B → ℝ)
    (f : A → ℝ) (K : ℝ) (Kpos : 0 < K)
    (sameWeight : ∀ a, w a = K*v (e a)) :
    FibreWeights.mean w f = FibreWeights.mean v (fun b => f (e.symm b)) := by
  unfold FibreWeights.mean
  rw [←e.symm.tsum_eq (fun a => w a*f a), ←e.symm.tsum_eq w]
  simp_rw [sameWeight, Equiv.apply_symm_apply, mul_assoc, tsum_mul_left]
  rw [mul_div_mul_left _ _ Kpos.ne']

/-- Transfer the signed cell sum on the actual rectangular grid to
the coefficient law conditioned on the same ancestor value. -/
theorem conditional_collect {n : ℕ} (p q r : PrimitivePoint)
    (pq : Wave3GTripleKernel.separate p q) (pr : Wave3GTripleKernel.separate p r)
    (qr : Wave3GTripleKernel.separate q r)
    (spq : slope p ≠ slope q) (spr : slope p ≠ slope r) (sqr : slope q ≠ slope r)
    (pCap : |slope p| ≤ 1) (qCap : |slope q| ≤ 1) (c₀ : Fin (n+3)→ℤ) {s W : ℝ}
    (s1 : 1 ≤ s) (Wpos : 0 < W)
    (bound : ∀ i, ‖Wave3GTripleMass.basis n p q r i‖ ≤ W)
    (small₃ : thetaError (s/W) < 1)
    (small₁ : thetaError (s/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2)) < 1)
    (test : ℚ×ℚ → ℝ) (bounded : ∀ x, |test x| ≤ 1)
    {A I : Type*} [DecidableEq A] (e : Image p q r c₀ ≃ A)
    (w : A→ℝ) (wSum : Summable w) (w0 : ∀ x, 0 ≤ w x) (wPos : 0 < ∑' x,w x)
    (scale : ℝ) (scalePos : 0 < scale) (exactGrid : ∀ i, referenceWeight s i = scale*w (e i))
    (tiles : Finset I) (tile : I→Finset A) (dis : (tiles : Set I).PairwiseDisjoint tile)
    (outside : Set A) (cover : ∀ i, i ∉ tiles.biUnion tile → i ∈ outside)
    {cellDebit tailDebit precision : ℝ}
    (cellPos : 0 ≤ cellDebit) (precPos : 0 ≤ precision)
    (cellPrice : ∀ t ∈ tiles,
      |∑ i ∈ tile t, w i*test (e.symm i).val| ≤ cellDebit*∑ i ∈ tile t, w i)
    (tailPrice : PhysicalGaussianTails.odds w outside ≤ tailDebit) :
    let E := {c : Fin (n+3)→ℤ | read p c = read p c₀}
    let e₁ := thetaError (s/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2))
    let e₃ := thetaError (s/W)
    let lo := (1-e₃)^n/(1+e₁)^(n+2)
    let hi := (1+e₃)^n/(1-e₁)^(n+2)
    hi/lo-1 ≤ precision →
    |FibreWeights.conditioned (CoefficientLaw.raw s) id E (fun c => test (pair q r c))| ≤
      cellDebit+tailDebit+precision := by
  intro E e₁ e₃ lo hi price
  have transfer := signed_transport p q r pq pr qr spq spr sqr pCap qCap c₀ s1 Wpos
    bound small₃ small₁ test bounded
  let score (i : A) := test (e.symm i).val
  have scoreBound (i : A) : |score i|≤1 := bounded _
  change |FibreWeights.conditioned (CoefficientLaw.raw s) id E (fun c => test (pair q r c))| ≤
    |FibreWeights.mean (referenceWeight s) (fun i : Image p q r c₀ => test i.val)| +
      (hi/lo-1)*FibreWeights.mean (referenceWeight s) (fun i : Image p q r c₀ => |test i.val|) at transfer
  rw [reindex_mean e (referenceWeight s) w (fun i => test i.val) scale scalePos exactGrid,
    reindex_mean e (referenceWeight s) w (fun i => |test i.val|) scale scalePos exactGrid] at transfer
  have onGrid := grid_sum tiles tile dis w score wSum w0 wPos scoreBound outside cover cellPos
    cellPrice tailPrice
  have pay := GaussianCellAssembly.boundedMean w score wSum w0 wPos scoreBound
  have pay0 : 0 ≤ FibreWeights.mean w (fun i => |score i|) :=
    div_nonneg (tsum_nonneg (fun i => mul_nonneg (w0 i) (abs_nonneg _))) wPos.le
  have cost := (mul_le_mul_of_nonneg_right price pay0).trans (mul_le_of_le_one_right precPos pay)
  exact transfer.trans (add_le_add onGrid cost)

end Wave3GAncestorGridLaw

#print axioms Wave3GAncestorGridLaw.gaussian_joint
#print axioms Wave3GAncestorGridLaw.grid_sum
#print axioms Wave3GAncestorGridLaw.reindex_mean
#print axioms Wave3GAncestorGridLaw.conditional_collect
