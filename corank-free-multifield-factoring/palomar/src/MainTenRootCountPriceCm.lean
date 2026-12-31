/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainTenRootPointPriceCm
public import Wave3GMainRetimedSmoothTail

@[expose] public section

/-! Sum the sharper point density on the actual retimed Main carrier. -/
noncomputable section
namespace MainTenRootCountPriceCm

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open FifthIncoming FifthIncomingPublic FiniteExpectation
open Wave3GPrivateTenMainInputs (sigma sigma_pos degree width)
open MainRoutedSchedule (levelBits)
open Wave3GMainRoute10 (route10)
open OriginalMainScalarObservation (scalarConstant)
open scoped Classical Topology

theorem finite_sum {I : Type*} (σ j d : ℕ) (σp : 0<σ) (jp : 0<j)
    (S : Finset I) (r : I→(Fin d→ℤ)→ℝ) :
    FifthOwnFieldCount.finiteMean σ j d (fun c => ∑ i∈S,r i c) =
      ∑ i∈S,FifthOwnFieldCount.finiteMean σ j d (r i) := by
  unfold FifthOwnFieldCount.finiteMean
  simp_rw [←OriginalFiniteCoefficientLaw.original σ j σp jp d]
  rw [←(OriginalFiniteCoefficientLaw.vectors σ j σp jp d).mean_sum]
  apply (OriginalFiniteCoefficientLaw.vectors σ j σp jp d).congr
  intro xs _
  unfold DyadicSearchLaw.completed
  by_cases hx : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs)
  · simp only [ite_eq_left hx]
  · simp only [ite_eq_right hx,sum_const_zero]

/-- Sum the per-point lower bound on the literal retimed sample.
The resulting mean is the mean used by the reached variance bound. -/
theorem mean_floor (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (bp : (0:ℝ)<B) (bhi : (B:ℝ)<9614997/10000000) :
    ∀ᶠ N in atTop, ∀ (j : Fin 10) {n y P p Q r S : ℕ}, n+2=degree N →
    let M := Wave3GPrivateTenMainInputs.fieldHeight N
    let i := route10 j
    let V := width N B (levelBits N i)
    let e := levelBits N (i+1)
    p∈sourcePrimes P → Q∈fieldPrimes M → r∈offsets M →
    y≤P → p≤S → y≤S → S<Q → (∀ l : ℕ, l.Prime → l≤S → ¬l∣N) →
    ∀ {b : Polynomial (ZMod 2)}, Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀ family : BaseFamily N n M b,
    ((points y M V p Q r).card:ℝ)*scalarConstant (1/512)*exp (-(333/1000:ℝ)*H N) ≤
      Wave3GMainRetimedSmoothTail.centre N n y (2^e) M V p Q r B (family.form Q r) := by
  filter_upwards [MainTenRootPointPriceCm.point_floor rh grh bp bhi,InputDegreeScale.sizeTop.eventually_ge_atTop 64]
    with N floor big
  intro j n y P p Q r S deg M i V e hp hQ hr yp ps ys sq rough b irr mon bd family
  let f := family.form Q r
  let T := points y M V p Q r
  rw [Wave3GMainRetimedSmoothTail.centre_exact]
  unfold Wave3GMainRetimedSmoothTail.count
  rw [finite_sum (sigma N B) N.size (n+2) (sigma_pos B big) ((by decide : 0<64).trans_le big)]
  have bound := sum_le_sum (s:=T) (fun v hv => floor j deg hp hQ hr yp ps ys sq rough irr mon bd family v hv)
  simp only [sum_const,nsmul_eq_mul,←mul_assoc] at bound
  exact bound

end MainTenRootCountPriceCm

#print axioms MainTenRootCountPriceCm.mean_floor
