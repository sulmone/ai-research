/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSourceAddressSelection
public import Wave3GPhysicalGuardAverage

@[expose] public section

noncomputable section
namespace Wave3GSelectedSourceAddress

open Real Filter Finset IntegerInputScales Coppersmith CoppersmithUnaryPeeling
open FifthIncoming FifthChildRationalGrid FiniteExpectation OriginalFieldLaw StrongConcentration
open Wave3GAnchorRetention
open Wave3GOneFieldHit (hitScore)
open Wave3GPhysicalSourceObs (observe ordinary)
open scoped Classical Topology
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

/-- Select actual common field addresses using the paid mark events.
The candidate box and its ordinary lower mean remain explicit inputs. -/
theorem actual {B margin ε L : ℝ} {s : PeelingStepR}
    (valid : PeelingStepValidAt B kappa_u eta_copp margin s)
    (gap : s.pHi-s.pLo+eta_copp≤3/10) (small : 13*ε≤1/20) :
    ∀ᶠ N : ℕ in atTop,∀{n M pTag A cut : ℕ} (jp : 0<N.size) (env : 0<envSize M),
    pTag.Prime → pTag≤3*M/4 →
    ∀(ports : ℕ→ℕ→Finset FieldIncidences.Point) (form : ℕ→ℕ→FieldIncidences.Form (n+2))
      (targets : Finset ℕ) (qPrime : ∀q∈targets,q.Prime)
      (bad : (q : ℕ)→ℕ→ℕ→ZMod q→Prop) (U : ℕ→ℝ) (good : (ℕ×ℕ)→Prop),
    (∀q∈targets,0≤U q ∧ q<pTag) →
    (∀q∈targets,∀Q∈fieldPrimes M,∀r∈offsets M,∀v∈ports Q r,
      0<v.2 ∧ v.1.Coprime v.2 ∧ v.1≤A ∧ v.2≤A ∧ A≤2*v.2 ∧ v.2.Coprime q) →
    (∀Q∈fieldPrimes M,∀r∈offsets M,∀v∈ports Q r,(pTag:ℤ)∣(r:ℤ)*v.2-(Q:ℤ)*v.1) →
    (targets.card:ℝ)≤exp ((s.a1+ε)*H N) →
    let p := PhysicalUnmarkedLaw.rational M env
    let coef := SharedRootDrawCm.coefficientLaw N n jp
    let obs := fun Q r => observe (Q:=Q) (r:=r) (form Q r)
    let src := fun (_ : FieldIncidences.Point) => ordinary cut
    let tags := fun (_ : FieldIncidences.Point) z => Wave3GPhysicalSourceObs.tags targets z
    let ok := fun Q r v z => ∀q∈tags v z,¬bad q Q r (FieldIncidences.slope q v)
    let raw (e : ℕ×ℕ) := total (ports e.1 e.2) (hitScore cut e.1 e.2 (form e.1 e.2))
    let gated (e : ℕ×ℕ) := total (ports e.1 e.2) (rawBit (obs e.1 e.2) (fun v z => src v z ∧ ok e.1 e.2 v z))
    let t := 1/(3*(kappa_u*s.pLo))
    let W := (s.pHi+B)/2
    let a := B-eta_copp
    let r := exp (((B-t-3*ε)-(L+3*ε))*H N)
    let payment := (6*exp ((2*W-s.pLo-a+4*ε)*H N)+3)*
      (3*exp (-((L-2*ε)*H N)))*exp (-((2*B-s.a1-t-2*ε)*H N))
    (∀e∈p.support,good e → r≤coef.mean (raw e)) →
    (∀q∈targets,∀Q∈fieldPrimes M,∀r∈offsets M,∀v∈ports Q r,
      coef.prob (fun xs => src v (obs Q r v xs) ∧ q∈tags v (obs Q r v xs) ∧ bad q Q r (FieldIncidences.slope q v))≤
        (U q/(q:ℝ))*(if admissible q Q r (FieldIncidences.slope q v) ∧ bad q Q r (FieldIncidences.slope q v) then 1 else 0)) →
    (∀q,∀hq : q∈targets,
      let _ : NeZero q := ⟨(qPrime q hq).ne_zero⟩
      ((3*(2*(A*A/(pTag*q))+1):ℕ):ℝ)*U q*
        markedMean q M (fun Q r z => if bad q Q r z then 1 else 0)≤payment) →
    p.prob good-4*exp (-(H N/50))≤p.prob (fun e => good e ∧
      coef.mean (fun xs => raw e xs-gated e xs)≤coef.mean (raw e)/4) := by
  filter_upwards [Wave3GSourceAddressSelection.select (L:=L) valid gap small] with N select
  intro n M pTag A cut jp env pp pM ports form targets prime bad U good qData sites tag targetCount
    p coef obs src tags ok raw gated t W a r payment floor localPrice perPrice
  let cost (q : ℕ) (e : ℕ×ℕ) :=
    ∑v∈ports e.1 e.2,
      coef.prob (fun xs => src v (obs e.1 e.2 v xs) ∧ q∈tags v (obs e.1 e.2 v xs) ∧
        bad q e.1 e.2 (FieldIncidences.slope q v))
  let loss (e : ℕ×ℕ) := coef.mean (fun xs => raw e xs-gated e xs)
  have rawEq (e : ℕ×ℕ) : raw e=total (ports e.1 e.2) (rawBit (obs e.1 e.2) src) := by
    funext xs
    unfold raw total
    apply sum_congr rfl
    intro w _
    exact (Wave3GPhysicalSourceObs.source_bit cut (form e.1 e.2) w xs).symm
  have mono (e : ℕ×ℕ) : 0≤loss e := by
    apply coef.mean_nonneg
    intro xs _
    rw [rawEq]
    apply sub_nonneg.mpr (sum_le_sum fun i _ => ?_)
    unfold rawBit
    by_cases hit : src i (obs e.1 e.2 i xs) <;> by_cases g : ok e.1 e.2 i (obs e.1 e.2 i xs) <;>
      simp [hit,g]
  have budget (e : ℕ×ℕ) : loss e≤∑q∈targets,cost q e := by
    have tagsSub : ∀v∈ports e.1 e.2,∀xs∈coef.support,tags v (obs e.1 e.2 v xs)⊆targets := by
      intro v _ xs _
      cases eq : obs e.1 e.2 v xs with
      | none => simp [tags,Wave3GPhysicalSourceObs.tags]
      | some z =>
        intro q hq
        exact (Wave3GPhysicalSourceObs.tag_data targets z q (eq ▸ hq)).1
    unfold loss gated
    rw [rawEq]
    apply (Wave3GSourceGuardTape.guard_sum coef (ports e.1 e.2) (obs e.1 e.2) src tags
      (fun v q => ¬bad q e.1 e.2 (FieldIncidences.slope q v)) targets tagsSub).trans
    apply sum_le_sum
    intro q hq
    apply sum_le_sum
    intro v hv
    apply coef.prob_mono
    intro xs _
    exact fun h => ⟨h.1,h.2.1,not_not.mp h.2.2⟩
  have byTag (q : ℕ) (hq : q∈targets) : p.mean (cost q)≤payment := by
    let _ : Fact q.Prime := ⟨prime q hq⟩
    have b := Wave3GSourceGuardAverage.tagged pp (qData q hq).2 pM ports (bad q)
      (fun Q r v => coef.prob (fun xs => src v (obs Q r v xs) ∧ q∈tags v (obs Q r v xs) ∧
        bad q Q r (FieldIncidences.slope q v))) (U q) (qData q hq).1 (sites q hq) tag (localPrice q hq)
    have eq := PhysicalUnmarkedLaw.rationalMean M env (fun Q r => cost q (Q,r))
    change p.mean (cost q)=originalMean M (fun Q r => cost q (Q,r)) at eq
    rw [eq]
    exact b.trans (perPrice q hq)
  exact select p good (fun e => coef.mean (raw e)) loss targets cost floor
    (fun e _ => ⟨mono e,budget e⟩) targetCount byTag

end Wave3GSelectedSourceAddress

#print axioms Wave3GSelectedSourceAddress.actual
