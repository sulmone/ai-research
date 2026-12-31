/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorPairDensity

@[expose] public section

noncomputable section
namespace Wave3GAncestorPlaneLaw

open Wave3GTripleKernel (PrimitivePoint)
open Wave3GTriplePlane Wave3GAncestorPairDensity
open CoefficientFibres KernelSmoothing GaussianFibres Real
open scoped Classical

def read {d : ℕ} (p : PrimitivePoint) (c : Fin d → ℤ) : ℚ :=
  EvaluationKernel.atPoint p.a p.b (pack c)

abbrev Fibre {d : ℕ} (p : PrimitivePoint) (c₀ : Fin d → ℤ) :=
  {c : Fin d → ℤ // read p c = read p c₀}

def pair {d : ℕ} (q r : PrimitivePoint) (c : Fin d → ℤ) : ℚ × ℚ :=
  (read q c, read r c)

abbrev Image {d : ℕ} (p q r : PrimitivePoint) (c₀ : Fin d → ℤ) :=
  Set.range (fun c : Fibre p c₀ => pair q r c.val)

def locate {d : ℕ} {p : PrimitivePoint} {c₀ : Fin d → ℤ}
    (q r : PrimitivePoint) (c : Fibre p c₀) : Image p q r c₀ :=
  ⟨pair q r c.val, ⟨c,rfl⟩⟩

def representative {d : ℕ} {p q r : PrimitivePoint} {c₀ : Fin d → ℤ}
    (i : Image p q r c₀) : Fibre p c₀ :=
  Classical.choose i.property

private theorem represent {d : ℕ} {p q r : PrimitivePoint} {c₀ : Fin d → ℤ}
    (i : Image p q r c₀) : pair q r (representative i).val = i.val :=
  Classical.choose_spec i.property

private theorem mass_eq {n : ℕ} (p q r : PrimitivePoint) (c₀ : Fin (n+3)→ℤ)
    (i : Image p q r c₀) (s : ℝ) :
    CoefficientLaw.mass (fun c : Fibre p c₀ => CoefficientLaw.raw s c.val) (locate q r) i =
      ∑' c : {z // Wave3GTripleKernel.sameValues p q r (representative i).val z}, CoefficientLaw.raw s c.val := by
  let u := representative i
  let f : {c : Fibre p c₀ // locate q r c = i} ≃
      {z // Wave3GTripleKernel.sameValues p q r u.val z} :=
    { toFun := fun c => ⟨c.val.val, by
        have pairEq : pair q r c.val.val = pair q r u.val :=
          (congrArg Subtype.val c.property).trans (represent i).symm
        exact ⟨c.val.property.trans u.property.symm,
          congrArg Prod.fst pairEq, congrArg Prod.snd pairEq⟩⟩
      invFun := fun c => ⟨⟨c.val,c.property.1.trans u.property⟩, by
        apply Subtype.ext
        change pair q r c.val = i.val
        exact (Prod.ext c.property.2.1 c.property.2.2).trans (represent i)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (f.tsum_eq (fun c => CoefficientLaw.raw s c.val))

/-- The Gaussian reference is defined on the reachable pair image,
with a fixed ancestor and no fictitious mass at unreachable sites. -/
def referenceWeight {n : ℕ} {p q r : PrimitivePoint} {c₀ : Fin (n+3)→ℤ}
    (s : ℝ) (i : Image p q r c₀) : ℝ :=
  let B₁ := LinearCoefficientFibre.columns (n+2) (LinearCoefficientFibre.realLine p.a p.b)
  let B₃ := Wave3GTripleMass.basis n p q r
  (scaleProduct s B₃ / scaleProduct s B₁)*gaussian s ‖bulk_lift p q r (coefficientVector (representative i).val)‖

private theorem raw_positive {d : ℕ} (p : PrimitivePoint) (c₀ : Fin d → ℤ)
    (s : ℝ) (h : 1 ≤ s) :
    0 < ∑' c : Fibre p c₀, CoefficientLaw.raw s c.val :=
  FibreWeights.positive ((CoefficientLaw.summable h).subtype _) (fun _ => (exp_pos _).le)
    (j:=⟨c₀,rfl⟩) (exp_pos _)

private theorem pullback_mean {d : ℕ} (p q r : PrimitivePoint) (c₀ : Fin d → ℤ)
    (s : ℝ) (h : 1 ≤ s) (test : ℚ×ℚ → ℝ) (bounded : ∀ x, |test x| ≤ 1) :
    let E := {c : Fin d → ℤ | read p c = read p c₀}
    let a := fun c : Fibre p c₀ => CoefficientLaw.raw s c.val
    let A := fun i : Image p q r c₀ => CoefficientLaw.mass a (locate q r) i / (∑' c,a c)
    FibreWeights.conditioned (CoefficientLaw.raw s) id E (fun c => test (pair q r c)) =
      FibreWeights.mean A (fun i => test i.val) := by
  intro E a A
  have sum : Summable a := (CoefficientLaw.summable h).subtype _
  have w0 (c : Fibre p c₀) : 0 ≤ a c := (exp_pos _).le
  have pos := raw_positive p c₀ s h
  have changeNum :
      (fun z => CoefficientLaw.raw s z * E.indicator (fun c => test (pair q r c)) z) =
        E.indicator (fun z => CoefficientLaw.raw s z * test (pair q r z)) := by
    funext z
    by_cases hz : z ∈ E <;> simp [hz]
  have changeDen : (fun z => CoefficientLaw.raw s z * E.indicator (fun _ => 1) z) =
      E.indicator (CoefficientLaw.raw s) := by
    funext z
    by_cases hz : z ∈ E <;> simp [hz]
  have num := (CoefficientLaw.regroup (locate q r) a sum w0
    (fun i => test i.val) (fun i => bounded i.val)).tsum_eq
  have den : (∑' i : Image p q r c₀, CoefficientLaw.mass a (locate q r) i) = ∑' c,a c := by
    simpa only [mul_one] using (CoefficientLaw.regroup (locate q r) a sum w0
      (fun _ => (1:ℝ)) (by norm_num)).tsum_eq
  unfold FibreWeights.conditioned FibreWeights.mean
  simp only [id_eq]
  rw [changeNum, changeDen, ←_root_.tsum_subtype, ←_root_.tsum_subtype]
  change (∑' c : Fibre p c₀, a c*test (pair q r c.val))/(∑' c,a c) = _
  change _ = ∑' c : Fibre p c₀, a c*test (pair q r c.val) at num
  rw [← num]
  dsimp only [A]
  simp_rw [div_mul_eq_mul_div, tsum_div_const, den]
  rw [div_div_div_cancel_right₀ pos.ne']

/-- Compare every bounded signed bulk test on the exact ancestor
fibre with the Gaussian on its reachable projected grid. -/
theorem signed_transport {n : ℕ} (p q r : PrimitivePoint)
    (pq : Wave3GTripleKernel.separate p q) (pr : Wave3GTripleKernel.separate p r)
    (qr : Wave3GTripleKernel.separate q r)
    (spq : slope p ≠ slope q) (spr : slope p ≠ slope r) (sqr : slope q ≠ slope r)
    (pCap : |slope p| ≤ 1) (qCap : |slope q| ≤ 1) (c₀ : Fin (n+3)→ℤ) {s W : ℝ}
    (s1 : 1 ≤ s) (Wpos : 0 < W)
    (bound : ∀ i, ‖Wave3GTripleMass.basis n p q r i‖ ≤ W)
    (small₃ : thetaError (s/W) < 1)
    (small₁ : thetaError (s/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2)) < 1)
    (test : ℚ×ℚ → ℝ) (bounded : ∀ x, |test x| ≤ 1) :
    let E := {c : Fin (n+3)→ℤ | read p c = read p c₀}
    let e₁ := thetaError (s/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2))
    let e₃ := thetaError (s/W)
    let low := (1-e₃)^n/(1+e₁)^(n+2)
    let high := (1+e₃)^n/(1-e₁)^(n+2)
    let b := referenceWeight (p:=p) (q:=q) (r:=r) (c₀:=c₀) s
    |FibreWeights.conditioned (CoefficientLaw.raw s) id E (fun c => test (pair q r c))| ≤
      |FibreWeights.mean b (fun i => test i.val)| +
        (high/low-1)*FibreWeights.mean b (fun i => |test i.val|) := by
  intro E e₁ e₃ low high b
  let a := fun c : Fibre p c₀ => CoefficientLaw.raw s c.val
  let T := ∑' c,a c
  let A := fun i : Image p q r c₀ => CoefficientLaw.mass a (locate q r) i / T
  have spos := zero_lt_one.trans_le s1
  have e10 : 0 ≤ e₁ := thetaErrorNonneg (div_pos spos (sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr p.nonzero)))))
  have e30 : 0 ≤ e₃ := thetaErrorNonneg (div_pos spos Wpos)
  have lpos : 0 < low := div_pos (pow_pos (sub_pos.mpr small₃) _)
    (pow_pos (by linarith only [e10]) _)
  have upos : 0 < high := div_pos (pow_pos (by linarith only [e30]) _)
    (pow_pos (sub_pos.mpr small₁) _)
  have rawSum : Summable a := (CoefficientLaw.summable s1).subtype _
  have raw0 (c : Fibre p c₀) : 0 ≤ a c := (exp_pos _).le
  have Tpos : 0 < T := raw_positive p c₀ s s1
  have ASum : Summable A := (CoefficientLaw.massSummable (locate q r) a rawSum raw0).div_const _
  have Apos (i : Image p q r c₀) : 0 < A i := by
    apply div_pos _ Tpos
    have hit : locate q r (representative i) = i := Subtype.ext (represent i)
    exact FibreWeights.positive (rawSum.subtype _) (fun c => raw0 c.val)
      (j:=⟨representative i,hit⟩) (exp_pos _)
  have sand (i : Image p q r c₀) : low*b i ≤ A i ∧ A i ≤ high*b i := by
    let u := representative i
    have h := ellipse_bounds p q r pq pr qr spq spr sqr pCap qCap u.val spos Wpos bound small₃ small₁
    let E' := {z : Fin (n+3)→ℤ | read p z=read p u.val}
    let C := {z : Fin (n+3)→ℤ | Wave3GTripleKernel.sameValues p q r u.val z}
    have eq : FibreWeights.conditioned (CoefficientLaw.raw s) id E' (C.indicator (fun _ => 1)) = A i := by
      have prob := conditional_pair_probability p q r u.val s
      change FibreWeights.conditioned (CoefficientLaw.raw s) id E' (C.indicator (fun _ => 1)) =
        (∑' z : C, CoefficientLaw.raw s z.val) / (∑' z : E', CoefficientLaw.raw s z.val) at prob
      rw [prob]
      have same : E'=E := by
        unfold E'
        rw [u.property]
      rw [same]
      change (∑' z : C, CoefficientLaw.raw s z.val)/T =
        CoefficientLaw.mass a (locate q r) i / T
      rw [mass_eq]
      rfl
    change low*b i ≤ FibreWeights.conditioned (CoefficientLaw.raw s) id E' (C.indicator (fun _ => 1)) ∧
      FibreWeights.conditioned (CoefficientLaw.raw s) id E' (C.indicator (fun _ => 1)) ≤ high*b i at h
    rwa [eq] at h
  have bp (i : Image p q r c₀) : 0 < b i :=
    pos_of_mul_pos_right ((Apos i).trans_le (sand i).2) upos.le
  have bs : Summable b := Summable.of_nonneg_of_le (fun _ => (bp _).le)
    (fun i => (le_div_iff₀ lpos).mpr (by simpa only [mul_comm] using (sand i).1))
    (ASum.div_const _)
  let k := locate q r (⟨c₀,rfl⟩ : Fibre p c₀)
  have totalPos : 0 < ∑' i,b i := FibreWeights.positive bs (fun i => (bp i).le) (bp k)
  have order : low ≤ high := le_of_mul_le_mul_right ((sand k).1.trans (sand k).2) (bp k)
  rw [pullback_mean p q r c₀ s s1 test bounded]
  exact FibreWeights.tilted lpos order ASum bs (fun i => (bp i).le) totalPos
    (fun i => (sand i).1) (fun i => (sand i).2) (fun i => test i.val) (fun i => bounded i.val)

end Wave3GAncestorPlaneLaw

#print axioms Wave3GAncestorPlaneLaw.signed_transport
