/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Link23PrintedWitness
public import FifthChildPointCase
import all FifthChildPointCase

@[expose] public section

namespace Link23ReachedWitness

open FifthIncoming Finset
open scoped Classical

/-- A fixed marked-prime test is the ordinary test on the exact
cofactor, with a guard that the fixed prime actually divides. -/
theorem singleton_marked (y q m : ℕ) :
    ScalarPopulations.marked y {q} (fun _ => 1) m =
      if q ∣ m then ScalarPopulations.ordinary y (m/q) else 0 := by
  by_cases d : q ∣ m
  · simp [ScalarPopulations.marked, ScalarPopulations.hit, ScalarPopulations.ordinary, d]
  · simp [ScalarPopulations.marked, ScalarPopulations.hit, d]

/-- The divisor guard for the prescribed algebraic prime comes from
the actual sampled polynomial at the site's own slope. -/
theorem rooted_ordinary_eq_marked {n q Q r : ℕ} [Fact q.Prime]
    (f : FieldIncidences.Form (n+2)) (v : ℕ × ℕ) (c : Fin (n+2) → ℤ)
    (s : ZMod q) (unit : v.2.Coprime q) (slope : FieldIncidences.slope q v = s.val)
    (root : c ∈ FifthChildRootLaw.event (Q:=Q) (r:=r) f s) (y : ℕ) :
    let F := sampledForm Q r f (VectorCoefficientLaw.listed c)
    ScalarPopulations.ordinary y (FifthChildPointCase.value q Q r f v c) =
      ScalarPopulations.marked y {q} (fun _ => 1) (FieldIncidences.norm F v) := by
  intro F
  have route : FieldIncidences.isRoot F q (FieldIncidences.slope q v) := by
    rw [slope]
    exact root
  have div := (FieldIncidences.rootAtSlope F v unit).mpr route
  have castDiv : (q : ℤ) ∣ FieldIncidences.evaluation F v := Int.ofNat_dvd_left.mpr div
  rw [singleton_marked, ite_eq_left div]
  unfold FifthChildPointCase.value FieldIncidences.norm
  change ScalarPopulations.ordinary y ((FieldIncidences.evaluation F v / (q:ℤ)).natAbs) =
    ScalarPopulations.ordinary y ((FieldIncidences.evaluation F v).natAbs / q)
  rw [Int.natAbs_ediv_of_dvd castDiv]
  rfl

/-- A positive whole-octave score can be supplied by a different
prime and hence gives no individual anchor hit by itself. -/
theorem band_can_miss_fixed_prime {y P p q : ℕ} {w : ℕ → ℝ}
    (pp : p ∈ CompleteBandMoment.band P) (pq : q ∈ CompleteBandMoment.band P)
    (distinct : p ≠ q) (above : y ≤ P) (positive : 0 < w q) :
    0 < ScalarPopulations.marked y (CompleteBandMoment.band P) w q ∧
      ¬ ScalarPopulations.hit y p q := by
  have prime (t : ℕ) (ht : t ∈ CompleteBandMoment.band P) : t.Prime := (mem_filter.mp ht).2
  have parent (t : ℕ) (ht : t ∈ CompleteBandMoment.band P) : y < t :=
    above.trans_lt (mem_Ioc.mp (mem_filter.mp ht).1).1
  have one : ScalarPopulations.hit y q q := by
    refine ⟨dvd_rfl, ?_⟩
    rw [Nat.div_self (prime q pq).pos]
    apply Nat.mem_smoothNumbers'.mpr
    intro t tp td
    exact (tp.not_dvd_one td).elim
  have h (t : ℕ) (ht : t ∈ CompleteBandMoment.band P) (ne : t ≠ q) :
      ¬ ScalarPopulations.hit y t q := fun hit =>
    ne (ScalarPopulations.uniqueParent (prime t ht) (prime q pq) (parent t ht) hit one)
  refine ⟨?_,h p pp distinct⟩
  unfold ScalarPopulations.marked
  rw [sum_eq_single_of_mem q pq (fun t ht ne => ite_eq_right (h t ht ne)), ite_eq_left one]
  exact positive

private def shiftConstant {n : ℕ} (q : ℕ) (c : Fin (n+2) → ℤ) (i : Fin (n+2)) : ℤ :=
  c i + if i = 0 then (q : ℤ) else 0

/-- Two coefficient vectors can have the same modular root and
different integer evaluations at the earlier source point. -/
theorem root_preserved_source_changed {n q Q r : ℕ} [Fact q.Prime]
    (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (c : Fin (n+2) → ℤ) (root : c ∈ FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
    (v : ℕ × ℕ) (denom : 0 < v.2) (step : FifthSourceIdealPair.multiplier Q r v ≠ 0) :
    ∃ c' ∈ FifthChildRootLaw.event (Q:=Q) (r:=r) f s,
      FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed c')) v ≠
        FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed c)) v := by
  let c' := shiftConstant q c
  have cast (i : Fin (n+2)) : (c' i : ZMod q) = (c i : ZMod q) := by
    by_cases hi : i = 0 <;> simp [c', shiftConstant, hi]
  have eqRoot (a : Fin (n+2) → ℤ) :
      a ∈ FifthChildRootLaw.event (Q:=Q) (r:=r) f s ↔
        FifthIncomingPublic.modularValue s (sampledForm Q r f (VectorCoefficientLaw.listed a)) = 0 := by
    simp [FifthChildRootLaw.event, FieldIncidences.isRoot, FifthIncomingPublic.modularValue]
  refine ⟨c', (eqRoot c').mpr ?_, ?_⟩
  · have r0 := (eqRoot c).mp root
    rw [FifthChildRootLaw.modular] at r0 ⊢
    simpa only [cast] using r0
  · have target :
        ScalarCoefficientPlane.target n v.1 v.2 c' =
          ScalarCoefficientPlane.target n v.1 v.2 c + q * (v.2 : ℤ)^(n+1) := by
      simp only [ScalarCoefficientPlane.target, EvaluationPlane.homogeneous, c', shiftConstant,
        add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single
        (f := fun i : Fin (n+2) => (if i = 0 then (q:ℤ) else 0) *
          (v.1:ℤ)^(i:ℕ) * (v.2:ℤ)^(n+1-(i:ℕ))) 0]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    rw [FifthSourceIdealPair.listedObservation, FifthSourceIdealPair.listedObservation, target]
    have nz : FifthSourceIdealPair.multiplier Q r v * (↑q * (v.2:ℤ)^(n+1)) ≠ 0 := by
      exact mul_ne_zero step (mul_ne_zero
        (Int.ofNat_ne_zero.mpr (Fact.out : q.Prime).ne_zero)
        (pow_ne_zero _ (Int.ofNat_ne_zero.mpr denom.ne')))
    intro eq
    apply nz
    linarith only [eq, mul_add (FifthSourceIdealPair.multiplier Q r v)
      (ScalarCoefficientPlane.target n v.1 v.2 c) (↑q * (v.2:ℤ)^(n+1))]


/-- The tagged rational carrier uses the prescribed prime exactly
once as an external tag and an ordinary smooth quotient. -/
theorem tagged_rational_hit {q p y M V Q r : ℕ} {s : ZMod q} (pp : 0 < p)
    {v : ℕ × ℕ} (hv : v ∈ AuxiliaryTaggedPoints.points q p y M V Q r s) :
    ScalarPopulations.hit y p (FifthSourceIdealPair.rationalHeight Q r v) := by
  obtain ⟨_, mem, eqn, _⟩ := mem_filter.mp hv
  let k := PhysicalRationalHistogram.numerator Q r p v
  have h : Q*v.1 + p*k = r*v.2 := eqn
  have hk : FifthSourceIdealPair.rationalHeight Q r v = p*k := by
    unfold FifthSourceIdealPair.rationalHeight
    rw [←h, Nat.add_sub_cancel_left]
  have sm := (tagData pp mem).2.2.2.1
  unfold ScalarPopulations.hit
  rw [hk, Nat.mul_div_cancel_left _ pp]
  exact ⟨dvd_mul_right p k, sm⟩

open LateAuxiliarySchedule LateAuxiliaryWindow in
/-- On the printed finite tape, an ordinary count of zero is exactly
the absence of a completed coefficient word with a smooth divided
evaluation at one of its rational sites. At q=1 there is no division. -/
theorem printed_ordinary_zero_iff {j N n q : ℕ} {r : Row}
    (p Q a : ℕ) (s : ZMod q) (f : FieldIncidences.Form (n+2))
    (alive : ¬Q∣N) (xs : List (Option ℤ)) :
    LateAuxiliaryRealizedFloor.hitsOnWord (j:=j) (N:=N) (r:=r) p Q a s f .ordinary xs = 0 ↔
      ¬ ∃ c : Fin (n+2) → ℤ, PhysicalAuxiliaryCountLaw.completed xs = some c ∧
        ∃ v ∈ LateAuxiliaryPhysicalCentre.points (j:=j) (r:=r) (N:=N) q p Q a s,
          SmoothIntervals.smooth (2^exponent j r N) (FifthChildPointCase.value q Q a f v c) := by
  unfold LateAuxiliaryRealizedFloor.hitsOnWord
  cases h : PhysicalAuxiliaryCountLaw.completed (d:=n+2) xs with
  | none => simp [AuxiliaryCompletedLaw.observed]
  | some c =>
    simp only [AuxiliaryCompletedLaw.observed, Option.elim_some, Option.some.injEq,
      exists_eq_left', LateAuxiliaryCountDecomposition.hits, ite_eq_right alive,
      PhysicalPointTest.test, PhysicalSignedPhase.Test.read]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by
      unfold ScalarPopulations.ordinary
      split <;> norm_num)]
    push Not
    simp [ScalarPopulations.ordinary]


open FiniteExpectation OriginalFieldLaw in
/-- A miss bound on a modular-root class can be restricted to an
exact ancestor fibre at a cost of its conditional mass. -/
theorem nested_conditioning_tail {Ω : Type*} (p : Law Ω) (ancestor root bad : Ω → Prop)
    (subset : ∀ x ∈ p.support, ancestor x → root x) (rootPos : 0 < p.prob root) :
    (conditioned p root).prob ancestor * (conditioned p ancestor).prob bad ≤
      (conditioned p root).prob bad := by
  have mass : p.prob root * (conditioned p root).prob ancestor = p.prob ancestor := by
    change p.prob root * (conditioned p root).mean (fun x => if ancestor x then 1 else 0) =
      p.mean (fun x => if ancestor x then 1 else 0)
    rw [conditionalIntegral]
    apply p.congr
    intro x hx
    unfold keep
    by_cases ha : ancestor x
    · simp [ha, subset x hx ha]
    · simp [ha]
  have upper : p.prob ancestor * (conditioned p ancestor).prob bad ≤
      p.prob root * (conditioned p root).prob bad := by
    change p.prob ancestor * (conditioned p ancestor).mean (fun x => if bad x then 1 else 0) ≤
      p.prob root * (conditioned p root).mean (fun x => if bad x then 1 else 0)
    rw [conditionalIntegral, conditionalIntegral]
    apply p.mono
    intro x hx
    unfold keep
    by_cases ha : ancestor x
    · simp [ha, subset x hx ha]
    · by_cases hr : root x <;> by_cases hb : bad x <;> simp [ha, hr, hb]
  apply le_of_mul_le_mul_left _ rootPos
  rwa [← mul_assoc, mass]

open FiniteExpectation OriginalFieldLaw in
/-- If a prime divides the actual source evaluation, its source
slope supplies that modular root on the entire exact ancestor
fibre. The one-fibre transfer must still pay for that fibre's mass. -/
theorem ancestor_evaluation_tail {n q Q r : ℕ} [Fact q.Prime]
    (p : Law (Fin (n+2) → ℤ)) (f : FieldIncidences.Form (n+2))
    (s : ZMod q) (v : ℕ × ℕ) (w : ℤ) (unit : v.2.Coprime q)
    (slope : FieldIncidences.slope q v = s.val) (divides : q ∣ w.natAbs)
    (bad : (Fin (n+2) → ℤ) → Prop) :
    let A := fun c => FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed c)) v = w
    let R := fun c => c ∈ FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    0 < p.prob R →
    (conditioned p R).prob A * (conditioned p A).prob bad ≤ (conditioned p R).prob bad := by
  intro A R pos
  refine nested_conditioning_tail p A R bad (fun c _ ac => ?_) pos
  let g := sampledForm Q r f (VectorCoefficientLaw.listed c)
  have dv : q ∣ FieldIncidences.norm g v := by
    change FieldIncidences.evaluation g v = w at ac
    unfold FieldIncidences.norm
    rwa [ac]
  change FieldIncidences.isRoot g q s.val
  rw [←slope]
  exact (FieldIncidences.rootAtSlope g v unit).mp dv


open FiniteExpectation OriginalFieldLaw PhysicalFiniteSampler AuxiliaryPrintedScales in
/-- Restrict the printed modular-root tape law to one reached integer
source fibre. The result uses the same finite proposal words. -/
theorem printed_tape_ancestor_tail {n q Q r : ℕ} [Fact q.Prime]
    (N : ℕ) (jp : 0 < N.size) (f : FieldIncidences.Form (n+2))
    (s : ZMod q) (v : ℕ × ℕ) (w : ℤ) (unit : v.2.Coprime q)
    (slope : FieldIncidences.slope q v = s.val) (divides : q ∣ w.natAbs)
    (bad : List (Option ℤ) → Prop) :
    let V := OriginalFiniteCoefficientLaw.vectors (noise N) N.size (Nat.pow_pos (by decide)) jp (n+2)
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let A := fun xs => ∃ c : Fin (n+2) → ℤ,
      PhysicalAuxiliaryCountLaw.completed xs = some c ∧
      FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed c)) v = w
    let T := PhysicalAuxiliaryCountLaw.tape (Q:=Q) (r:=r) N jp f s
    0 < V.prob (accepts id R) →
    T.prob A * (conditioned V A).prob bad ≤ T.prob bad := by
  intro V R A T pos
  have q1 : q ≠ 1 := (Fact.out : q.Prime).ne_one
  have tapeEq : T = conditioned V (accepts id R) := by
    unfold T PhysicalAuxiliaryCountLaw.tape
    rw [ite_eq_right q1]
  rw [tapeEq]
  apply nested_conditioning_tail V A (accepts id R) bad ?_ pos
  rintro xs _ ⟨c, done, eq⟩
  let g := sampledForm Q r f (VectorCoefficientLaw.listed c)
  have div : q ∣ FieldIncidences.norm g v := by
    unfold FieldIncidences.norm
    rwa [eq]
  have mem : c ∈ R := by
    change FieldIncidences.isRoot g q s.val
    rw [←slope]
    exact (FieldIncidences.rootAtSlope g v unit).mp div
  unfold PhysicalAuxiliaryCountLaw.completed at done
  split at done
  · rename_i ok
    obtain rfl := Option.some.inj done
    exact ⟨ok, mem⟩
  · cases done

end Link23ReachedWitness

#print axioms Link23ReachedWitness.singleton_marked
#print axioms Link23ReachedWitness.rooted_ordinary_eq_marked
#print axioms Link23ReachedWitness.band_can_miss_fixed_prime
#print axioms Link23ReachedWitness.root_preserved_source_changed

#print axioms Link23ReachedWitness.tagged_rational_hit
#print axioms Link23ReachedWitness.printed_ordinary_zero_iff

#print axioms Link23ReachedWitness.nested_conditioning_tail
#print axioms Link23ReachedWitness.ancestor_evaluation_tail

#print axioms Link23ReachedWitness.printed_tape_ancestor_tail
