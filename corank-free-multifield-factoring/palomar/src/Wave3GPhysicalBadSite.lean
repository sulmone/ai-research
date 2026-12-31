/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GScalarReference
public import Wave3GProjectedBadMass

@[expose] public section

noncomputable section
namespace Wave3GPhysicalBadSite

open Real GaussianFibres GaussianContent IntegerInputScales Filter
open Wave3GAncestorPlaneLaw Wave3GPhysicalAxes Wave3GScalarReference
open Wave3GScalarProgression (cofactor)
open Wave3GAncestorLaw (evaluation)
open FifthSourceIdealPair (multiplier)
open scoped Classical Topology

theorem cofactor_injective {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (w : ℕ×ℕ)
    (wb : 0<w.2) (wstep : multiplier Q r w ≠ 0) (D : ℤ) (D0 : D ≠ 0) :
    Function.Injective (cofactor (Q:=Q) (r:=r) f w D) := by
  intro x y h
  unfold cofactor at h
  have d0 : (D:ℚ) ≠ 0 := Int.cast_ne_zero.mpr D0
  have h := (div_left_inj₀ d0).mp h
  exact mul_left_cancel₀ (mul_ne_zero (Int.cast_ne_zero.mpr wstep)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr wb.ne'))) (add_left_cancel h)

/-- Bound the radial strip, the tail, and the content score of the
reached integer cofactor on the exact finite coefficient tape. -/
theorem conditional_bad : ∀ᶠ N : ℕ in atTop,
    ∀ {n Q r : ℕ} (f : FieldIncidences.Form (n+3)) (v w : ℕ×ℕ)
    (vb : 0<v.2) (wb : 0<w.2) (vp : v.1.Coprime v.2) (wp : w.1.Coprime w.2)
    (_vstep : multiplier Q r v ≠ 0) (_wstep : multiplier Q r w ≠ 0)
    (_distinct : Wave3GTripleKernel.separate (primitive v vb vp) (primitive w wb wp))
    (_different : (v.1:ℝ)/v.2 ≠ (w.1:ℝ)/w.2)
    (c₀ : Fin (n+3)→ℤ) (D : ℤ) (_D0 : D ≠ 0)
    (σ : ℕ) (_σpos : 0<σ) (_large : 64≤N.size) (_degree : n+3≤N.size)
    (a : ℤ) (h : ℕ) (_h0 : 0<h) (M R low X floor : ℝ)
    (_M0 : 0<M) (_R0 : 0≤R) (_low0 : 0≤low) (_floor0 : 0<floor),
    let p := primitive v vb vp
    let q := primitive w wb wp
    let E := {c : Fin (n+3)→ℤ | read p c = read p c₀}
    let F := cofactor (Q:=Q) (r:=r) f w D
    let T := width (n+1) Q r v w D σ
    let C := center (Q:=Q) (r:=r) f v w D c₀
    let δ := exp (-((L N)^12/20000))
    let e₁ := thetaError ((σ:ℝ)/sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2))
    let e₂ := thetaError ((σ:ℝ)/(sqrt 6*M^2))
    let test := PhysicalScalarException.test h (IntegerPhaseDenominator.z N) (RoundedScoreCutoffs.down ((L N)^16)) low X
    |(p.a:ℝ)|≤M → |(p.b:ℝ)|≤M → |(q.a:ℝ)|≤M → |(q.b:ℝ)|≤M →
    e₁ < 1 → e₂ < 1 → ((1+e₂)^(n+1)/(1-e₁)^(n+2))/((1-e₂)^(n+1)/(1+e₁)^(n+2))-1≤1 →
    floor ≤ OriginalSignedRootTape.mass σ E →
    4*exp (-(N.size:ℝ)^10)≤floor → 8*exp (-(N.size:ℝ)^10)/floor≤δ →
    (∀ c : Fibre p c₀, D ∣ evaluation (Q:=Q) (r:=r) f w c.val) →
    Set.range (fun i : Image p q q c₀ => F i.val.1) =
      Set.range (fun j : ℤ => (value a h j:ℚ)) →
    0<T → thetaError (T/h)≤1/2 →
    exp (4*(L N)^16)*(h:ℝ)≤T → low/T≤exp (-((L N)^16/2)) →
    (L N)^12/20000≤Real.pi*R^2/2 → |C|+R*T≤X →
    OriginalSignedRootTape.finiteMean N.size σ E
      (fun c => test (evaluation (Q:=Q) (r:=r) f w c / D)) ≤ 53*δ := by
  filter_upwards [Wave3GProjectedBadMass.first] with N projected
  intro n Q r f v w vb wb vp wp vstep wstep distinct different c₀ D D0 σ σpos large degree
    a h h0 M R low X floor M0 R0 low0 floor0 p q E F T C δ e₁ e₂ test
    pA pB qA qB e1 e2 tilt mass small fine divides images T0 flat mesh strip radius cover
  let score (z : ℚ) := test ⌊F z⌋
  have scoreBounds (z : ℚ) : 0≤score z ∧ score z≤1 := by
    dsimp only [score,test,PhysicalScalarException.test]
    split <;> norm_num
  have same : E.indicator (fun c => test (evaluation (Q:=Q) (r:=r) f w c / D)) =
      E.indicator (fun c => score (read q c)) := by
    funext c
    by_cases hc : c∈E
    · rw [Set.indicator_of_mem hc,Set.indicator_of_mem hc]
      exact (Wave3GScalarProgression.physical_score f w wb wp D c (divides ⟨c,hc⟩) test).symm
    · rw [Set.indicator_of_notMem hc,Set.indicator_of_notMem hc]
  have finiteEq :
      OriginalSignedRootTape.finiteMean N.size σ E
        (fun c => test (evaluation (Q:=Q) (r:=r) f w c / D)) =
      OriginalSignedRootTape.finiteMean N.size σ E (fun c => score (read q c)) := by
    unfold OriginalSignedRootTape.finiteMean
    rw [same]
  rw [finiteEq]
  have modelEq := Wave3GScalarProgression.progression_mean (p:=p) (q:=q) (c₀:=c₀)
    σ T C F (cofactor_injective f w wb wstep D D0) a h h0 test images
    (exact_weight f v w vb wb vp wp vstep wstep different c₀ D D0 σ (Nat.cast_pos.mpr σpos) divides)
  have modelPrice := projected a h h0 T C R low X T0 R0 low0 flat mesh strip radius cover
  change _ ≤ 26*δ at modelPrice
  have sl : Wave3GTriplePlane.slope p ≠ Wave3GTriplePlane.slope q := by
    simpa only [p,q,Wave3GTriplePlane.slope,primitive,Int.cast_natCast] using different
  exact Wave3GAncestorBadBudget.bad_budget p q distinct sl c₀ N.size σ large degree σpos M0
    pA pB qA qB floor δ floor0 score scoreBounds e1 e2 tilt mass small fine
    (modelEq.trans_le modelPrice)

end Wave3GPhysicalBadSite

#print axioms Wave3GPhysicalBadSite.conditional_bad
