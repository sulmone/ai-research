/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GModularSourceUpper
public import Wave3GPhysicalFibreTape
public import Wave3GExactBulkScore
public import Wave3GRawOrdinary
import all Wave3GFinitePair

@[expose] public section

noncomputable section
namespace Wave3GActivatedSource

open Real Filter FiniteExpectation IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthOwnRationalPopulation AuxiliaryPrintedScales OriginalFieldLaw
open scoped Topology Classical
open private cutoffBits from Wave3GFinitePair
set_option maxHeartbeats 2600000
set_option maxRecDepth 13000

/-- The true activation on one coefficient tape. The q-root and the
ordinary divided smooth observation use the same completed word. -/
def activated {n q : ℕ} (cut Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (s : ZMod q) (v : ℕ×ℕ) (xs : List (Option ℤ)) : Prop :=
  Wave3GPhysicalFibreTape.reaches (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) xs ∧
    SmoothIntervals.smooth cut (FifthChildPointCase.value q Q r f v (Wave3GPhysicalFibreTape.decode (n+2) xs))

theorem activated_exact {n q : ℕ} [Fact q.Prime] (cut Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (s : ZMod q) (v : ℕ×ℕ) (vd : v.2.Coprime q) (label : FieldIncidences.slope q v=s.val)
    (qcut : q≤cut) (xs : List (Option ℤ)) :
    activated cut Q r f s v xs ↔
      Wave3GRawOrdinary.hit cut Q r f v xs ∧
        q∣FifthChildPointCase.value 1 Q r f v (Wave3GPhysicalFibreTape.decode (n+2) xs) := by
  let x := Wave3GPhysicalFibreTape.decode (n+2) xs
  let G := sampledForm Q r f (VectorCoefficientLaw.listed x)
  let F := FieldIncidences.evaluation G v
  have root : x∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s ↔ q∣F.natAbs := by
    change FieldIncidences.isRoot G q s.val ↔ q∣FieldIncidences.norm G v
    rw [←label]
    exact (FieldIncidences.rootAtSlope G v vd).symm
  have h : FifthChildPointCase.value 1 Q r f v x=F.natAbs := by simp [FifthChildPointCase.value,F,G]
  have qp := (Fact.out : q.Prime).pos
  have smoothQ : SmoothIntervals.smooth cut q := Nat.mem_smoothNumbers'.mpr (fun p pp dv => by
    rw [(Nat.prime_dvd_prime_iff_eq pp (Fact.out : q.Prime)).mp dv]
    omega)
  have equiv (tag : q∣F.natAbs) :
      SmoothIntervals.smooth cut (FifthChildPointCase.value q Q r f v x) ↔
        SmoothIntervals.smooth cut (FifthChildPointCase.value 1 Q r f v x) := by
    have d : (q:ℤ)∣F := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr tag)
    change SmoothIntervals.smooth cut (F/(q:ℤ)).natAbs ↔ _
    rw [Wave3GExactBulkScore.div_abs q qp F d,h]
    exact ⟨fun s => Nat.div_mul_cancel tag ▸ Nat.mul_mem_smoothNumbers s smoothQ,
      fun s => Nat.mem_smoothNumbers_of_dvd s (Nat.div_dvd_of_dvd tag)⟩
  unfold activated Wave3GRawOrdinary.hit Wave3GPhysicalFibreTape.reaches
  change (xs=VectorCoefficientLaw.listed x ∧ x∈FifthChildRootLaw.event (Q:=Q) (r:=r) f s) ∧
      SmoothIntervals.smooth cut (FifthChildPointCase.value q Q r f v x) ↔
    (xs=VectorCoefficientLaw.listed x ∧ SmoothIntervals.smooth cut (FifthChildPointCase.value 1 Q r f v x)) ∧
      q∣FifthChildPointCase.value 1 Q r f v x
  rw [root]
  constructor
  · rintro ⟨⟨complete,tag⟩,smooth⟩
    exact ⟨⟨complete,(equiv tag).mp smooth⟩,h.symm ▸ tag⟩
  · rintro ⟨⟨complete,smooth⟩,marked⟩
    have tag : q∣F.natAbs := h ▸ marked
    exact ⟨⟨complete,tag⟩,(equiv tag).mpr smooth⟩

/-- Unconditional activated source mass has the extra 1/q factor
on the original finite tape, including at singleton labels. -/
theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {κ W a cap ε : ℝ} (κ1 : 1<κ) (κ2 : κ<2) (W0 : (1/2:ℝ)<W)
    (a0 : (1/2:ℝ)<a) (a1 : a≤1) (cap0 : 0<cap)
    (slack : (1/2:ℝ)≤15*κ*W-18/κ) (eps : 0<ε)
    (densityRoom : (1/κ+κ*W)/(3*a)+ε≤966/1000) (room : a/10<1/κ+κ*W) :
    ∀ᶠ N : ℕ in atTop,∀ (jp : 0<N.size) (n q y Q r : ℕ) [Fact q.Prime],
      ∀ (s : ZMod q) (v : ℕ×ℕ) (c e : ℕ→ℤ),
      n+2=ActualFieldDegree.degree κ N → 2<q → q≤alphabet κ cap N → admissible q Q r s →
      Q∈fieldPrimes (height κ N) → r∈offsets (height κ N) →
      PointData q y (height κ N) (alphabet κ W N) Q r s v →
      FifthBaseCenter.homogeneous c (ActualFieldDegree.degree κ N) (r:ℤ) (Q:ℤ)=N →
      (∀j : ℕ,0<j → j≤ActualFieldDegree.degree κ N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀j,0≤e j ∧ e j≤1) →
      let f := FifthSourcePairCase.fixed n Q r c e
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
      (SharedRootDrawCm.coefficientLaw N n jp).prob (activated (alphabet κ a N) Q r f s v)≤
        (3/(q:ℝ))*exp (-(((1/κ+κ*W)/(3*a)-2*ε)*H N)) := by
  filter_upwards [Wave3GModularSourceUpper.finitePoint rh grh κ1 κ2 W0 a0 a1 cap0 slack eps densityRoom room,
    cutoffBits (zero_lt_one.trans κ1) κ2 cap0] with N points guards
  intro jp n q y Q r prime s v c e degree q2 capQ ad hQ hr vd anchor digits parity f unit
  let P := SharedRootDrawCm.coefficientLaw N n jp
  let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
  let R := Wave3GPhysicalFibreTape.reaches E
  let F (z : Fin (n+2)→ℤ) := ScalarPopulations.ordinary (alphabet κ a N) (FifthChildPointCase.value q Q r f v z)
  let obs := fun xs => F (Wave3GPhysicalFibreTape.decode (n+2) xs)
  let b := exp (-(((1/κ+κ*W)/(3*a)-2*ε)*H N))
  have qP := prime.out.pos
  obtain ⟨wide,dJ,qJ,flat,log⟩ := guards q qP capQ
  have fUnit (z : Fin (n+2)→ℤ) : |F z|≤1 := by
    unfold F ScalarPopulations.ordinary
    split <;> norm_num
  have mass := OriginalSignedRootTape.affineRoot N.size (noise N) wide
    (Nat.pow_pos (by decide)) (degree ▸ dJ) qJ q2 f s ad flat (degree.symm ▸ log) F fUnit
  have bounds := Wave3GPhysicalFibreTape.ancestor_mean N jp E F
  change P.prob R=OriginalSignedRootTape.finiteMass N.size (noise N) E ∧ _ at bounds
  have p0 : 0<P.prob R := by
    rw [bounds.1]
    exact (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr qP))).trans_le mass.1
  have massCap : P.prob R≤3/(q:ℝ) := by
    rw [bounds.1, le_div_iff₀ (Nat.cast_pos.mpr qP),mul_comm]
    exact mass.2.1
  have score := points n q y Q r s v c e degree q2 capQ ad hQ hr vd anchor digits parity unit
  change |AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s F|≤b at score
  rw [AuxiliaryFiniteTransfer.finite,ite_eq_right (by omega : q≠1)] at score
  have fp := (le_abs_self _).trans score
  have eq : P.prob (activated (alphabet κ a N) Q r f s v)=P.mean (keep R obs) := by
    apply P.congr
    intro xs _
    by_cases h : Wave3GPhysicalFibreTape.reaches (FifthChildRootLaw.event (Q:=Q) (r:=r) f s) xs <;>
      simp [activated,h,R,E,obs,F,ScalarPopulations.ordinary,keep]
  rw [eq,←conditionalIntegral P R obs]
  apply (mul_le_mul_of_nonneg_left ?_ p0.le).trans
    (mul_le_mul_of_nonneg_right massCap (exp_pos _).le)
  change (conditioned P R).mean obs≤b
  rw [bounds.2 p0]
  exact fp

end Wave3GActivatedSource

#print axioms Wave3GActivatedSource.actual
#print axioms Wave3GActivatedSource.activated_exact
