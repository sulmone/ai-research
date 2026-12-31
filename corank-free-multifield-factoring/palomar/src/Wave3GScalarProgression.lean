/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPhysicalAxes
public import Wave3GAncestorBadBudget
public import GaussianContent
import all GaussianContent

public section

noncomputable section
namespace Wave3GScalarProgression

open Wave3GTripleKernel (PrimitivePoint)
open Wave3GAncestorPlaneLaw
open Wave3GPhysicalAxes
open Wave3GAncestorLaw (evaluation)
open FifthSourceIdealPair (multiplier)
open CoefficientFibres EvaluationPlane KernelSmoothing GaussianFibres
open scoped RealInnerProductSpace

private theorem reindex_mean {A B : Type*} (e : B ≃ A) (a : A → ℝ) (b : B → ℝ)
    (t : A → ℝ) (g : B → ℝ) (K : ℝ) (K0 : K ≠ 0)
    (weight : ∀ j, a (e j) = K*b j) (score : ∀ j, t (e j) = g j) :
    FibreWeights.mean a t = FibreWeights.mean b g := by
  unfold FibreWeights.mean
  rw [←e.tsum_eq (fun i => a i*t i), ←e.tsum_eq a]
  simp_rw [weight,score,mul_assoc]
  rw [tsum_mul_left,tsum_mul_left,mul_div_mul_left _ _ K0]

@[expose] def cofactor {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (w : ℕ×ℕ) (D : ℤ) (z : ℚ) : ℚ :=
  ((FieldIncidences.evaluation f w:ℚ) +
    ((multiplier Q r w:ℚ)*(w.2:ℚ)^(n+1))*z) / D

/-- The finite score reads the exact physical integer cofactor. The
same rational read is also defined away from the reachable image. -/
theorem physical_score {n Q r : ℕ} (f : FieldIncidences.Form (n+2))
    (w : ℕ×ℕ) (wb : 0<w.2) (wp : w.1.Coprime w.2) (D : ℤ) (z : Fin (n+2)→ℤ)
    (dv : D ∣ evaluation (Q:=Q) (r:=r) f w z) (test : ℤ→ℝ) :
    test ⌊cofactor (Q:=Q) (r:=r) f w D (read (primitive w wb wp) z)⌋ =
      test (evaluation (Q:=Q) (r:=r) f w z / D) := by
  rw [show cofactor (Q:=Q) (r:=r) f w D (read (primitive w wb wp) z) =
      ((evaluation (Q:=Q) (r:=r) f w z / D : ℤ):ℚ) from
    (rational_divided_value f w wb wp z D dv).symm, Int.floor_intCast]

private theorem pair_second_eq {d : ℕ} {p q : PrimitivePoint} {c₀ : Fin d→ℤ}
    (i : Image p q q c₀) : i.val.1 = i.val.2 := by
  obtain ⟨z, eq⟩ := i.property
  rw [←eq]
  rfl

private def changeRange {s t : Set ℚ} (eq : s = t) : s ≃ t :=
  Equiv.subtypeEquivRight (fun x => by rw [eq])

/-- The scalar image is exactly the integer progression when its
cofactor locations cover that progression and its affine scale is nonzero. -/
def indices {d : ℕ} {p q : PrimitivePoint} {c₀ : Fin d→ℤ}
    (F : ℚ→ℚ) (F_inj : Function.Injective F) (a : ℤ) (h : ℕ) (h0 : 0<h)
    (images : Set.range (fun i : Image p q q c₀ => F i.val.1) =
      Set.range (fun j : ℤ => (GaussianContent.value a h j:ℚ))) :
    ℤ ≃ Image p q q c₀ := by
  let M := fun i : Image p q q c₀ => F i.val.1
  let L := fun j : ℤ => (GaussianContent.value a h j:ℚ)
  have injM : Function.Injective M := by
    intro x y hxy
    have first : x.val.1 = y.val.1 := F_inj hxy
    exact Subtype.ext (Prod.ext first ((pair_second_eq x).symm.trans (first.trans (pair_second_eq y))))
  have injL : Function.Injective L := by
    intro i j eq
    have he : GaussianContent.value a h i = GaussianContent.value a h j := Int.cast_injective eq
    exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr h0.ne') (add_left_cancel he)
  exact (Equiv.ofInjective L injL).trans
    ((changeRange images.symm).trans (Equiv.ofInjective M injM).symm)

theorem index_value {d : ℕ} {p q : PrimitivePoint} {c₀ : Fin d→ℤ}
    (F : ℚ→ℚ) (F_inj : Function.Injective F) (a : ℤ) (h : ℕ) (h0 : 0<h)
    (images : Set.range (fun i : Image p q q c₀ => F i.val.1) =
      Set.range (fun j : ℤ => (GaussianContent.value a h j:ℚ))) (j : ℤ) :
    F (indices F F_inj a h h0 images j).val.1 = (GaussianContent.value a h j:ℚ) := by
  let M := fun i : Image p q q c₀ => F i.val.1
  let L := fun j : ℤ => (GaussianContent.value a h j:ℚ)
  let e := indices F F_inj a h h0 images
  change M (e j) = L j
  have same : Equiv.ofInjective M (fun x y hxy => by
      have first : x.val.1 = y.val.1 := F_inj hxy
      exact Subtype.ext (Prod.ext first ((pair_second_eq x).symm.trans (first.trans (pair_second_eq y)))))
      (e j) = (changeRange images.symm) ⟨L j,⟨j,rfl⟩⟩ := by
    dsimp only [e, indices, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply]
    rfl
  exact congrArg Subtype.val same

/-- The reference Gaussian mean on the image is the ordinary
Gaussian progression mean, including its normalizing sum. -/
theorem progression_mean {n : ℕ} {p q : PrimitivePoint} {c₀ : Fin (n+3)→ℤ}
    (s W C : ℝ) (F : ℚ→ℚ) (F_inj : Function.Injective F)
    (a : ℤ) (h : ℕ) (h0 : 0<h) (test : ℤ→ℝ)
    (images : Set.range (fun i : Image p q q c₀ => F i.val.1) =
      Set.range (fun j : ℤ => (GaussianContent.value a h j:ℚ))) :
    let b := Wave3GScalarPlaneLaw.referenceWeight (p:=p) (q:=q) (c₀:=c₀) s
    (∃ K : ℝ, K ≠ 0 ∧ ∀ i : Image p q q c₀, b i = K*gaussian W (((F i.val.1:ℚ):ℝ) - C)) →
    FibreWeights.mean b (fun i => test ⌊F i.val.1⌋) =
      FibreWeights.mean (GaussianContent.w a h W C)
        (fun j => test (GaussianContent.value a h j)) := by
  intro b data
  obtain ⟨K,K0,eq⟩ := data
  let e := indices F F_inj a h h0 images
  apply reindex_mean e _ _ _ _ K K0
  · intro j
    rw [eq,index_value F F_inj a h h0 images]
    simp [GaussianContent.w, GaussianContent.value, GaussianSlice.weight, GaussianSlice.pos]
  · intro j
    rw [index_value F F_inj a h h0 images,Int.floor_intCast]

end Wave3GScalarProgression

#print axioms Wave3GScalarProgression.physical_score
#print axioms Wave3GScalarProgression.progression_mean
