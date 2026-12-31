/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorLaw
public import AuxiliaryPrintedScales
import all AuxiliaryPrintedScales

@[expose] public section

noncomputable section
namespace Wave3GAncestorMass

open Filter Real Finset GaussianFibres CoefficientFibres
open FifthOwnRationalPopulation IntegerInputScales AuxiliaryPrintedScales
open scoped Classical Topology
set_option maxHeartbeats 1500000

theorem total_product {s : ℝ} (h : 1 ≤ s) (d : ℕ) :
    (∑' z : Fin d → ℤ, CoefficientLaw.raw s z) = (RootLikelihood.total s)^d := by
  induction d with
  | zero => simp [CoefficientLaw.factor]
  | succ d ih =>
    let equiv := Fin.consEquiv (fun _ : Fin (d+1) => ℤ)
    let f := fun p : ℤ × (Fin d → ℤ) => gaussian s p.1 * CoefficientLaw.raw s p.2
    have split (p : ℤ × (Fin d → ℤ)) : CoefficientLaw.raw s (equiv p) = f p := by
      simp only [f, CoefficientLaw.factor, Fin.prod_univ_succ,
        equiv, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    have paired : Summable f := by
      have original := CoefficientLaw.summable (k:=d+1) h
      have composed : Summable (CoefficientLaw.raw s ∘ equiv) := equiv.summable_iff.mpr original
      have eq : CoefficientLaw.raw s ∘ equiv = f := funext split
      rwa [eq] at composed
    have inner (z : ℤ) : Summable (fun c : Fin d → ℤ => f (z,c)) :=
      (CoefficientLaw.summable (k:=d) h).mul_left (gaussian s z)
    calc
      _ = ∑' p, f p := by
        rw [←equiv.tsum_eq (CoefficientLaw.raw s)]
        simp only [split]
      _ = _ := by
        rw [paired.tsum_prod' inner]
        simp only [f, tsum_mul_left, ih]
        rw [tsum_mul_right, pow_succ, RootLikelihood.total]
        exact mul_comm _ _

/-- A representative in the central box supplies an explicit
lower bound on the exact-source fibre. -/
theorem central_fibre_mass {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (c : Fin (n+2) → ℤ) (j σ : ℕ) (jbig : 64 ≤ j) (sp : 0 < σ)
    (degree : n+2 ≤ j) (width : log (2*(σ:ℝ)) ≤ (j:ℝ)^2)
    (central : ‖coefficientVector c‖ ≤ (σ:ℝ)*(j:ℝ)^2) :
    let fibre := {z | Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v z =
      Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c}
    exp (-(5*(j:ℝ)^4)) ≤ OriginalSignedRootTape.mass σ fibre := by
  intro fibre
  let J := (j:ℝ)
  let s := (σ:ℝ)
  let S := ∑' z : Fin (n+2) → ℤ, CoefficientLaw.raw s z
  have spR : 0 < s := Nat.cast_pos.mpr sp
  have sj : 1 ≤ s := Nat.one_le_cast.mpr sp
  have j1 : 1 ≤ J := Nat.one_le_cast.mpr ((by decide : 1 ≤ 64).trans jbig)
  have j0 : 0 ≤ J := zero_le_one.trans j1
  have dJ : ((n+2:ℕ):ℝ) ≤ J := Nat.cast_le.mpr degree
  have Spos : 0 < S := FibreWeights.positive (CoefficientLaw.summable sj)
    (fun _ => (exp_pos _).le) (j:=fun _ => 0) (exp_pos _)
  have Smax : S ≤ exp (J^3) := by
    change (∑' z : Fin (n+2) → ℤ, CoefficientLaw.raw s z) ≤ _
    rw [total_product sj]
    have low := (div_nonneg spR.le (by norm_num : (0:ℝ)≤3)).trans (BoundedGaussian.coarseTotal sj).1
    apply (pow_le_pow_left₀ low (BoundedGaussian.coarseTotal sj).2 (n+2)).trans
    rw [←exp_log (mul_pos (by norm_num : (0:ℝ)<2) spR), ←exp_nat_mul]
    apply exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left width (Nat.cast_nonneg (n+2) : (0:ℝ)≤(n+2:ℕ))
    have h₂ := mul_le_mul_of_nonneg_right dJ (sq_nonneg J)
    nlinarith only [h₁, h₂]
  have numerator : exp (-(4*J^4)) ≤ CoefficientLaw.raw s c := by
    unfold CoefficientLaw.raw GaussianFibres.gaussian
    apply exp_le_exp.mpr
    have bound : ‖coefficientVector c‖ ≤ J^2*s := (mul_comm s (J^2)) ▸ central
    have h := (div_le_iff₀ spR).mpr bound
    have t := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) spR.le) h 2
    have upper := mul_le_mul_of_nonneg_left t Real.pi_pos.le
    have pi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (pow_nonneg (sq_nonneg J) 2)
    nlinarith only [upper, pi]
  have hJ : J^3 ≤ J^4 := by
    simpa only [←pow_succ, mul_one] using mul_le_mul_of_nonneg_left j1 (pow_nonneg j0 3)
  apply le_trans _ (Wave3GAncestorLaw.mass_at_representative (Q:=Q) (r:=r) f v c σ sp)
  change _ ≤ CoefficientLaw.raw s c / S
  calc
    _ ≤ exp (-(4*J^4)-J^3) := exp_le_exp.mpr (by linarith only [hJ])
    _ = exp (-(4*J^4)) / exp (J^3) := exp_sub _ _
    _ ≤ _ := div_le_div₀ (exp_pos _).le numerator Spos Smax

/-- A central representative makes the exact-fibre transfer error
smaller than exp(-j^9). This is uniform over bounded scalar tests. -/
theorem central_fibre_comparison {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (denom : 0 < v.2) (step : FifthSourceIdealPair.multiplier Q r v ≠ 0)
    (primitive : v.1.Coprime v.2) (c : Fin (n+2) → ℤ)
    (j σ : ℕ) (jbig : 64 ≤ j) (sp : 0 < σ) (degree : n+2 ≤ j)
    (width : log (2*(σ:ℝ)) ≤ (j:ℝ)^2)
    (central : ‖coefficientVector c‖ ≤ (σ:ℝ)*(j:ℝ)^2)
    (score : (Fin (n+2) → ℤ) → ℝ) (bounded : ∀ z, |score z| ≤ 1) :
    let R := {z | Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v z =
      Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c}
    let line := EvaluationKernel.line v.1 v.2
    let lattice := LinearCoefficientFibre.columns (n+1) (LinearCoefficientFibre.realLine v.1 v.2)
    |OriginalSignedRootTape.finiteMean j σ R score -
      FibreWeights.mean (KernelSmoothing.mass σ lattice (coefficientVector c))
        (fun t => score (LinearCoefficientFibre.param line c (tupleEquiv (n+1) t)))| ≤
      exp (-(j:ℝ)^9) := by
  intro R line lattice
  let J := (j:ℝ)
  let L := exp (-(5*J^4))
  have j64 : 64 ≤ J := Nat.cast_le.mpr jbig
  have j1 : 1 ≤ J := by linarith only [j64]
  have j0 : 0 ≤ J := zero_le_one.trans j1
  have log8 : log 8 ≤ J^4 := by
    have bound := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
    linarith only [bound, j64, le_self_pow₀ j1 (by decide : (4:ℕ) ≠ 0)]
  have nine : 6*J^4 ≤ J^9 := by
    rw [show (9:ℕ) = 5+4 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [j64, le_self_pow₀ j1 (by decide : (5:ℕ) ≠ 0)])
      (pow_nonneg j0 _)
  have ten : 2*J^9 ≤ J^10 := by
    rw [show (10:ℕ) = 1+9 by decide, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith only [j64]) (pow_nonneg j0 _)
  have smaller : 4*exp (-(j:ℝ)^10) ≤ L := by
    dsimp only [L]
    rw [←exp_log (by norm_num : (0:ℝ)<4), ←exp_add]
    have h : log (4:ℝ) ≤ log 8 := log_le_log (by norm_num) (by norm_num)
    exact exp_le_exp.mpr (by linarith only [h, log8, nine, ten, pow_nonneg j0 4])
  have low := central_fibre_mass (Q:=Q) (r:=r) f v c j σ jbig sp degree width central
  have compare := (Wave3GAncestorLaw.finite_conditioned_mean (Q:=Q) (r:=r)
    f v denom step primitive c j σ jbig sp degree score bounded L (exp_pos _) low smaller).2
  apply compare.trans
  dsimp only [L]
  rw [←exp_log (by norm_num : (0:ℝ)<8), ←exp_add, ←exp_sub]
  exact exp_le_exp.mpr (by linarith only [log8,nine,ten])

end Wave3GAncestorMass

#print axioms Wave3GAncestorMass.total_product
#print axioms Wave3GAncestorMass.central_fibre_mass
#print axioms Wave3GAncestorMass.central_fibre_comparison
