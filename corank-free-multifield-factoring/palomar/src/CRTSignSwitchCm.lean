module

public import BitTapeCompareGuard
public import LiteralPublicFactorJoin
public import KalaiCompositeRow
public import BitTapeLaw
import all BitTapeCompareGuard
import all LiteralPublicFactorJoin
import all KalaiCompositeRow
import all BitTapeLaw

@[expose] public section

/-! Brown's class-fibre half bound transfers to the physical square and
GCD guard once the reached packets carry the required sign involution. -/
namespace CRTSignSwitchCm

open BitTape KalaiCompositeHalving

variable {N : ℕ} [NeZero N]

theorem guard_iff_separates (A : ℕ) (r z : ZMod N) (square : r^2 = z^2) :
    (Compare.Guard.answer A r z).isSome ↔ separates r z := by
  unfold Compare.Guard.answer
  rw [ite_eq_left square, BitPublicFinalClock.compare_value, Option.isSome_map,
    PublicCanonicalFactor.compare, PublicCanonicalFactor.check_some]
  unfold PublicCanonicalFactor.diff separates
  rw [show r-z = -(z-r) by ring, LiteralPublicFactorJoin.gcd_neg]

/-- Under a verified unit square, missing the physical factor guard is
exactly global equality up to sign. -/
theorem guard_miss_iff_global_sign (A : ℕ) (odd : Odd N) (r z : ZMod N)
    (unit : IsUnit r) (square : r^2 = z^2) :
    Compare.Guard.answer A r z = none ↔ sameSign z r := by
  constructor
  · intro miss
    apply loss_global_sign square.symm
    intro hit
    have found := (guard_iff_separates A r z square).mpr hit
    simp [miss] at found
  · intro sign
    unfold Compare.Guard.answer
    rw [ite_eq_left square, BitPublicFinalClock.compare_value,
      PublicCanonicalFactor.compare_sign odd r r z unit rfl sign]
    simp [PublicCanonicalFactor.compare, PublicCanonicalFactor.diff,
      PublicCanonicalFactor.check, proper]

/-- Translating the marked class by Brown's non-global ratio turns an
ordinary miss into a hit of the checked physical comparison. -/
theorem guard_switch (A : ℕ) {r y z ratio : ZMod N} (unit : IsUnit r)
    (ys : r^2 = y^2) (zs : r^2 = z^2) (mixed : ¬ sameSign ratio 1)
    (translated : sameSign z (ratio*y)) (miss : Compare.Guard.answer A r y = none) :
    (Compare.Guard.answer A r z).isSome := by
  apply (guard_iff_separates A r z zs).mpr
  apply switch_of_loss unit ys.symm zs.symm mixed translated
  intro hit
  have got := (guard_iff_separates A r y ys).mpr hit
  simp [miss] at got

/-- A packet involution with the Brown sign effect gives a half count for
the actual guard, counting safe early factor replies as successes. -/
theorem half_packets {Ω : Type} [Fintype Ω] (A : ℕ) (flip : Ω → Ω)
    (involution : Function.Involutive flip) (early : Ω → Prop) (r ratio : ZMod N)
    (z : Ω → ZMod N) (unit : IsUnit r) (mixed : ¬ sameSign ratio 1)
    (square : ∀ t, ¬ early t → r^2 = (z t)^2)
    (switch : ∀ t, ¬ early t → ¬ early (flip t) → sameSign (z (flip t)) (ratio*z t)) :
    Fintype.card Ω ≤ 2 * (SparseFiniteSolver.events
      (fun t => early t ∨ (Compare.Guard.answer A r (z t)).isSome)).card := by
  classical
  have half := half_with_early flip involution early r ratio z unit mixed
    (fun t h => (square t h).symm) switch
  have eq : SparseFiniteSolver.events (fun t => early t ∨ (Compare.Guard.answer A r (z t)).isSome) =
      Finset.univ.filter (fun t => early t ∨ separates r (z t)) := by
    ext t
    simp only [SparseFiniteSolver.mem_events, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hit : early t
    · simp [hit]
    · simp [hit, guard_iff_separates A r (z t) (square t hit)]
  rw [eq]
  exact half


/-- Brown's checked class fibre already has a sign involution. It suffices
for a physical packet law to identify its packet space and success event
with that fibre. No independent sampling of the reconstructed roots is
required. -/
theorem checked_fibre_transport {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    {ι FieldIndex Row B Ω : Type} [Fintype Ω] {K Atom Probe : FieldIndex → Type}
    [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Fintype (Probe j)]
    {ends : ι → KalaiCompositeRow.Classes u v}
    (P : KalaiCompositeRow.CheckedPlan (FieldIndex := FieldIndex) (Row := Row) (B := B)
      (K := K) (Atom := Atom) (Probe := Probe) ends)
    (start : KalaiCompositeRow.Classes u v) (cop : u.Coprime (3*v))
    [Fintype (RawFibre (KalaiCompositeRow.canonical start) (KalaiCompositeRow.canonical ∘ ends))]
    (identify : Ω ≃ RawFibre (KalaiCompositeRow.canonical start) (KalaiCompositeRow.canonical ∘ ends))
    (accepted : Ω → Prop) (agrees : ∀ t, accepted t ↔ (KalaiCompositeRow.fibreResult P start (identify t)).isSome) :
    Fintype.card Ω ≤ 2 * (SparseFiniteSolver.events accepted).card := by
  classical
  have brown := KalaiCompositeRow.checked_fibre_half P start cop
  have same : SparseFiniteSolver.events accepted = SparseFiniteSolver.events
      (fun t => (KalaiCompositeRow.fibreResult P start (identify t)).isSome) := by
    ext t
    simp only [SparseFiniteSolver.mem_events, agrees]
  rw [same, BitTape.Law.count identify (fun t => (KalaiCompositeRow.fibreResult P start t).isSome),
    Fintype.card_congr identify]
  convert brown using 1
  apply congrArg (fun ts => 2 * Finset.card ts)
  ext t
  simp only [SparseFiniteSolver.mem_events, Finset.mem_filter, Finset.mem_univ, true_and]

end CRTSignSwitchCm

#print axioms CRTSignSwitchCm.guard_iff_separates
#print axioms CRTSignSwitchCm.guard_miss_iff_global_sign
#print axioms CRTSignSwitchCm.guard_switch
#print axioms CRTSignSwitchCm.half_packets

#print axioms CRTSignSwitchCm.checked_fibre_transport
