module

public import BoundedBatchCm
public import BatchFailureCoverageCm
public import BitTapeFairPrefix
import all BoundedBatchCm
import all BitTapeFairPrefix

@[expose] public section

/-! Classify a censored physical run from its reached configuration.
Even a timeout has a finite cylinder law, and its event can be charged
to the active phase rather than to an unobserved future guard. -/
noncomputable section
namespace BoundedPhaseLawCm

open BitTape BatchStageTraceCm MeasureTheory Filter

theorem observe_agrees {I Q : Type} [DecidableEq Q]
    (raw : Draw.Rule I Cell Q) (done : Q) (fuel : ℕ) (q : Q) (m : Store I Cell)
    (w v : Stream) (same : ∀ i < fuel, w i = v i) :
    CensoredDrawCm.observe raw done fuel q m w = CensoredDrawCm.observe raw done fuel q m v := by
  induction fuel generalizing q m w v with
  | zero => rfl
  | succ n ih =>
    by_cases returned : q = done
    · simp only [CensoredDrawCm.observe, ite_eq_left returned]
    · let tick := Draw.step raw q m (w 0)
      have head := same 0 (Nat.zero_lt_succ n)
      have length : tick.2.2.length ≤ 1 := by
        by_cases read : (raw q (peek m)).1 = true <;> simp [tick, Draw.step, read]
      have later : ∀ i < n, Fair.drop tick.2.2.length w i = Fair.drop tick.2.2.length v i := by
        intro i hi
        exact same _ (by omega)
      simp only [CensoredDrawCm.observe, ite_eq_right returned, ← head]
      exact congrArg (fun r => {r with coins := tick.2.2 ++ r.coins})
        (ih tick.1 tick.2.1 _ _ later)

structure Tags (C : BoundedBatchCm.Checked) where
  active : C.raw.PC → Phase
  rejected : Store (BoundedBatchCm.Internal C.raw) Cell → Phase

def seen (C : BoundedBatchCm.Checked) (N k : ℕ) (w : Stream) :=
  CensoredDrawCm.observe C.raw.rule C.raw.done (BitYCutoffCm.f k N) C.raw.start
    (Block.fill C.raw.Aux (BoundedBatchCm.input N k)) w

def failure (C : BoundedBatchCm.Checked) (tags : Tags C) (N k : ℕ) (w : Stream) : Option Phase :=
  let r := seen C N k w
  if r.control = C.raw.done then
    if (C.value r.tapes).isSome then none else some (tags.rejected r.tapes)
  else some (tags.active r.control)

def failed (C : BoundedBatchCm.Checked) (tags : Tags C) (N k : ℕ) (phase : Phase) : Set Stream :=
  {w | failure C tags N k w = some phase}

theorem failure_determined (C : BoundedBatchCm.Checked) (tags : Tags C) (N k : ℕ) (phase : Phase) :
    Fair.Determined (BitYCutoffCm.f k N) (failed C tags N k phase) := by
  intro w v same present
  have eq : seen C N k w = seen C N k v := observe_agrees _ _ _ _ _ _ _ same
  simpa only [failed, Set.mem_ofPred_eq, failure, ← eq] using present

theorem failure_measurable (C : BoundedBatchCm.Checked) (tags : Tags C) (N k : ℕ) (phase : Phase) :
    MeasurableSet (failed C tags N k phase) :=
  (failure_determined C tags N k phase).measurable

theorem failure_complement (C : BoundedBatchCm.Checked) (tags : Tags C) (N k : ℕ) :
    {w | (C.batch.out N k w).isSome = true}ᶜ = ⋃ p ∈ BatchFailureCoverageCm.targets N k, failed C tags N k p := by
  ext w
  have split : (C.batch.out N k w).isSome = true ↔ failure C tags N k w = none := by
    change (if (seen C N k w).control = C.raw.done then C.value (seen C N k w).tapes else none).isSome =
      true ↔ _
    unfold failure
    by_cases returned : (seen C N k w).control = C.raw.done
    · cases val : C.value (seen C N k w).tapes <;> simp [returned, val]
    · simp [returned]
  change (¬(C.batch.out N k w).isSome = true) ↔ _
  rw [split]
  simp only [Set.mem_iUnion, BatchFailureCoverageCm.targets, Finset.mem_univ]
  cases h : failure C tags N k w <;> simp [failed, h]

theorem success_measurable (C : BoundedBatchCm.Checked) (N k : ℕ) :
    MeasurableSet {w | (C.batch.out N k w).isSome = true} := by
  apply MeasurableSet.of_compl
  rw [failure_complement C ⟨fun _ => .setup, fun _ => .setup⟩]
  exact MeasurableSet.iUnion (fun phase => MeasurableSet.iUnion
    (fun _ => failure_measurable C _ N k phase))

theorem challenge_of_failure_sum (C : BoundedBatchCm.Checked) (tags : Tags C)
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (priced : ∃ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      NativeLiteralPrimeTest.test N = false →
      (∑ phase ∈ BatchFailureCoverageCm.targets N k, BitZFair.law.real (failed C tags N k phase)) ≤ 1 / 2) :
    ChallengeShapeAudit.CoppersmithGoal := by
  apply C.batch.challenge_of_success rh grh
  apply Wave3DBatchLaws.fixed_batch_floor_of_event_coverage C.batch.out
    BatchFailureCoverageCm.targets (failed C tags) (success_measurable C)
  apply priced.mono
  intro k late
  filter_upwards [late] with N bounds composite
  exact ⟨(failure_complement C tags N k).le, bounds composite⟩

end BoundedPhaseLawCm

#print axioms BoundedPhaseLawCm.observe_agrees
#print axioms BoundedPhaseLawCm.failure_measurable
#print axioms BoundedPhaseLawCm.failure_complement

#print axioms BoundedPhaseLawCm.challenge_of_failure_sum
