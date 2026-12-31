/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSourceGuardTape
public import Wave3GPhysicalSourceObs
public import PhysicalUnmarkedLaw
import all PhysicalUnmarkedLaw

@[expose] public section

noncomputable section
namespace Wave3GPhysicalGuardAverage

open Filter Real Finset IntegerInputScales FifthIncoming FiniteExpectation StrongConcentration
open OriginalFieldLaw Wave3GAnchorRetention
open scoped Classical Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

/-- Average the failed mark events over the actual rational
environment before selecting the common field address. For each
mark use its own conditional caption and source-site multiplicity. -/
theorem guard_average {n N M pTag W cut : ℕ} (jp : 0<N.size)
    (env : 0<envSize M) (pPrime : pTag.Prime) (pField : pTag≤3*M/4)
    (ports : ℕ→ℕ→Finset FieldIncidences.Point)
    (form : ℕ→ℕ→FieldIncidences.Form (n+2))
    (targets : Finset ℕ) (qPrime : ∀q∈targets,q.Prime) (lower : ∀q∈targets,q<pTag)
    (bad : (q : ℕ)→ℕ→ℕ→ZMod q→Prop) (U : ℕ→ℝ) (U0 : ∀q∈targets,0≤U q)
    (sites : ∀ q∈targets,∀ Q∈fieldPrimes M,∀ r∈offsets M,∀ v∈ports Q r,
      0<v.2 ∧ v.1.Coprime v.2 ∧ v.1≤W ∧ v.2≤W ∧ W≤2*v.2 ∧ v.2.Coprime q)
    (tag : ∀Q∈fieldPrimes M,∀r∈offsets M,∀v∈ports Q r,
      (pTag:ℤ)∣(r:ℤ)*v.2-(Q:ℤ)*v.1) :
    let coef := SharedRootDrawCm.coefficientLaw N n jp
    let obs := fun Q r => Wave3GPhysicalSourceObs.observe (Q:=Q) (r:=r) (form Q r)
    let src := fun (_ : FieldIncidences.Point) => Wave3GPhysicalSourceObs.ordinary cut
    let tags := fun (_ : FieldIncidences.Point) z => Wave3GPhysicalSourceObs.tags targets z
    let ok := fun Q r v z => ∀q∈tags v z,¬bad q Q r (FieldIncidences.slope q v)
    (∀q∈targets,∀Q∈fieldPrimes M,∀r∈offsets M,∀v∈ports Q r,
      coef.prob (fun xs=>src v (obs Q r v xs) ∧ q∈tags v (obs Q r v xs) ∧ bad q Q r (FieldIncidences.slope q v))≤
      (U q/(q:ℝ))*(if FifthIncoming.admissible q Q r (FieldIncidences.slope q v) ∧ bad q Q r (FieldIncidences.slope q v)
        then 1 else 0)) →
    originalMean M (fun Q r => coef.mean (fun xs =>
      total (ports Q r) (rawBit (obs Q r) src) xs -
      total (ports Q r) (rawBit (obs Q r) (fun v z=>src v z ∧ ok Q r v z)) xs))≤
    ∑q∈targets, if hq : q∈targets then
      let _ : NeZero q := ⟨(qPrime q hq).ne_zero⟩
      ((3*(2*(W*W/(pTag*q))+1):ℕ):ℝ)*U q*
        FifthChildRationalGrid.markedMean q M (fun Q r s => if bad q Q r s then 1 else 0)
      else 0 := by
  intro coef obs src tags ok localPrice
  let Addr := PhysicalUnmarkedLaw.rational M env
  let cost (q Q r : ℕ) (v : FieldIncidences.Point) :=
    coef.prob (fun xs=>src v (obs Q r v xs) ∧ q∈tags v (obs Q r v xs) ∧ bad q Q r (FieldIncidences.slope q v))
  have erasure (Q r : ℕ) :
      coef.mean (fun xs => total (ports Q r) (rawBit (obs Q r) src) xs -
        total (ports Q r) (rawBit (obs Q r) (fun v z=>src v z ∧ ok Q r v z)) xs)≤
      ∑q∈targets,∑v∈ports Q r,cost q Q r v := by
    have tagsSub : ∀v∈ports Q r,∀xs∈coef.support,tags v (obs Q r v xs)⊆targets := by
      intro v hv xs hx
      cases val : obs Q r v xs with
      | none => simp [tags,Wave3GPhysicalSourceObs.tags]
      | some z =>
        intro q hq
        exact (Wave3GPhysicalSourceObs.tag_data targets z q (val ▸ hq)).1
    apply (Wave3GSourceGuardTape.guard_sum coef (ports Q r) (obs Q r) src tags
      (fun v q=>¬bad q Q r (FieldIncidences.slope q v)) targets tagsSub).trans
    apply sum_le_sum
    intro q hq
    apply sum_le_sum
    intro v hv
    apply coef.prob_mono
    intro xs _
    exact fun h => ⟨h.1,h.2.1,not_not.mp h.2.2⟩
  apply (originalMono M _ _ (fun Q _ r _ => erasure Q r)).trans
  rw [←PhysicalUnmarkedLaw.rationalMean M env (fun Q r => ∑q∈targets,∑v∈ports Q r,cost q Q r v)]
  change Addr.mean (fun addr=>∑q∈targets,∑v∈ports addr.1 addr.2,cost q addr.1 addr.2 v)≤_
  rw [Addr.mean_sum]
  apply sum_le_sum
  intro q hq
  rw [show Addr.mean (fun e => ∑v∈ports e.1 e.2,cost q e.1 e.2 v) =
    originalMean M (fun Q r => ∑v∈ports Q r,cost q Q r v) from
    PhysicalUnmarkedLaw.rationalMean M env (fun Q r => ∑v∈ports Q r,cost q Q r v)]
  rw [dite_eq_left hq]
  let _ : Fact q.Prime := ⟨qPrime q hq⟩
  exact Wave3GSourceGuardAverage.tagged pPrime (lower q hq) pField ports (bad q) (cost q) (U q)
    (U0 q hq) (sites q hq) tag (localPrice q hq)

end Wave3GPhysicalGuardAverage

#print axioms Wave3GPhysicalGuardAverage.guard_average
