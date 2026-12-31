module

public import BatchStageTraceCm
public import CompiledBatchCm
public import BitTapeDrawSweep
public import Wave3DBatchLaws
import all BitTapeDrawSweep

public section

noncomputable section
namespace BatchFailureCoverageCm

open BitTape BatchStageTraceCm Filter MeasureTheory
open scoped ENNReal

abbrev Work (Aux : Type) := Compact.Stack ⊕ Aux

structure Pipeline (Aux : Type) where
  setup : Stage (Work Aux)
  cascade : Stage (Work Aux)
  auxiliary : Stage (Work Aux)
  sparse : Stage (Work Aux)
  recover : Draw.Block (Work Aux)

@[expose] def Pipeline.before {Aux : Type} (P : Pipeline Aux) : List (Stage (Work Aux)) :=
  [⟨.setup, P.setup.body, P.setup.passed⟩, ⟨.cascade, P.cascade.body, P.cascade.passed⟩,
   ⟨.auxiliary, P.auxiliary.body, P.auxiliary.passed⟩, ⟨.sparse, P.sparse.body, P.sparse.passed⟩]

@[expose] def Pipeline.last {Aux : Type} (P : Pipeline Aux) : Stage (Work Aux) :=
  ⟨.reconstruction, P.recover, fun view => decide (view (.inl .flag) = some (.bit true))⟩

@[expose] def Pipeline.stages {Aux : Type} (P : Pipeline Aux) : List (Stage (Work Aux)) :=
  P.before ++ [P.last]

@[expose] def widen {Aux : Type} (compact : Store Compact.Stack Cell) : Store (Work Aux) Cell
  | .inl tape => compact tape
  | .inr _ => []

@[expose] def source {Aux : Type} (N k : ℕ) : Store (Work Aux) Cell :=
  widen (Compact.source N (BitTapeClockCm.packedIndex k N) (BitYCutoffCm.f k N))

structure Observation (Aux : Type) where
  state : Store (Work Aux) Cell
  out : Option ℕ
  phase : Option Phase
  coins : List Bool
  work : ℕ

/-- The stage data are generated before classification. The terminal
tag is a reached tape observation, with its own physical execution. -/
structure Driver (Aux : Type) where
  pipeline : Pipeline Aux
  scale : ℕ → ℕ → ℕ
  scaleSmall : BitYFeasible.Small BitYParameters.width (fun q => scale q.N q.k)
  observe : ℕ → ℕ → Stream → Observation Aux
  trace : ∀ N k, 0 < N → ∀ w,
    let r := observe N k w
    Trace pipeline.stages (source N k) w r.state r.coins r.work r.phase
  publicResult : ∀ N k, 0 < N → ∀ w i,
    (observe N k w).state (.inl i) = Compact.output N (observe N k w).out i
  clock : ∀ N k, 0 < N → ∀ w, 2 * (observe N k w).work + 2 ≤ scale N k * BitYCutoffCm.f k N
  sound : ∀ N k, 0 < N → ∀ w d, (observe N k w).out = some d → BitXHeap.Safe N d

private def exportLink (Aux : Type) : Link (Tape (Work Aux)) Compact.Stack where
  toSlot | .inr (.inl i) => some i | _ => none
  fromSlot i := some (.inr (.inl i))
  forward := by
    intro i port h
    rcases i with (_ | i)
    · cases h
    · cases i <;> cases h; rfl
  backward := by intro i port h; cases h; rfl

private def keepPublic {Aux : Type} : Tape (Work Aux) → Bool
  | .inr (.inl _) => true
  | _ => false

@[expose] def Driver.taggedBlock {Aux : Type} [Fintype Aux] [DecidableEq Aux] (D : Driver Aux) :=
  run D.pipeline.stages

def Driver.block {Aux : Type} [Fintype Aux] [DecidableEq Aux] (D : Driver Aux) :
    Draw.Block Compact.Stack :=
  (exportLink Aux).drawSub (D.taggedBlock.seq (Sweep.program keepPublic).draw)

@[expose] def Driver.out {Aux : Type} (D : Driver Aux) (N k : ℕ) (w : Stream) : Option ℕ :=
  if 0 < N then (D.observe N k w).out else none

def Driver.batch {Aux : Type} [Fintype Aux] [DecidableEq Aux] (D : Driver Aux) :
    CompiledBatchCm.Batch where
  block := D.block
  scale := D.scale
  scaleSmall := D.scaleSmall
  out := D.out
  coins N k w := (D.observe N k w).coins
  paid N k positive w := by
    let r := D.observe N k w
    have trace := (D.trace N k positive w).exec
    have cleared :
        Sweep.retain keepPublic (store r.phase r.state) =
          store none (widen (Compact.output N r.out)) := by
      funext i
      rcases i with (tag | i)
      · rfl
      · rcases i with (port | aux)
        · exact D.publicResult N k positive w port
        · rfl
    have empty : ∀ i, keepPublic i = false → ((store none (source (Aux := Aux) N k)) i).length ≤ 0 := by
      intro i hidden
      rcases i with (tag | i)
      · rfl
      · rcases i with (port | aux)
        · cases hidden
        · rfl
    have wiped := trace.sweep keepPublic empty cleared
    have run := (exportLink Aux).drawRun wiped
      (m := Compact.source N (BitTapeClockCm.packedIndex k N) (BitYCutoffCm.f k N))
      (s := Compact.output N r.out)
      (by rintro (tag | (port | aux)) <;> rfl)
      (by rintro (tag | (port | aux)) <;> rfl)
      (by intro _ impossible; cases impossible)
    simpa only [Driver.block, Driver.taggedBlock, Driver.out, ite_eq_left positive, r] using run.mono (D.clock N k positive w)
  coversCoins N k positive w := (D.trace N k positive w).covers
  sound N k positive w d accepted :=
    D.sound N k positive w d (by simpa only [Driver.out, ite_eq_left positive] using accepted)

theorem Driver.failure_tag_on_miss {Aux : Type} (D : Driver Aux)
    (N k : ℕ) (positive : 0 < N) (w : Stream) (miss : D.out N k w = none) :
    ∃ phase : Phase, (D.observe N k w).phase = some phase := by
  cases tagged : (D.observe N k w).phase with
  | some phase => exact ⟨phase, rfl⟩
  | none =>
    exfalso
    have run := D.trace N k positive w
    dsimp only at run
    rw [tagged] at run
    have guard := run.last_passed D.pipeline.before D.pipeline.last
    have flag := D.publicResult N k positive w .flag
    have empty : (D.observe N k w).out = none := by
      simpa only [Driver.out, ite_eq_left positive] using miss
    change decide (((D.observe N k w).state (.inl .flag)).head? = some (.bit true)) = true at guard
    rw [flag, empty] at guard
    contradiction

@[expose] def Driver.failed {Aux : Type} (D : Driver Aux) (N k : ℕ) (phase : Phase) : Set Stream :=
  {w | 0 < N ∧ (D.observe N k w).phase = some phase}

@[expose] def targets (_N _k : ℕ) : Finset Phase := Finset.univ

theorem Driver.failure_disjoint {Aux : Type} (D : Driver Aux) (N k : ℕ)
    {first second : Phase} (different : first ≠ second) :
    Disjoint (D.failed N k first) (D.failed N k second) := by
  refine Set.disjoint_left.mpr ?_
  intro w taggedFirst taggedSecond
  have same : some first = some second := taggedFirst.2.symm.trans taggedSecond.2
  exact different (Option.some.inj same)

theorem Driver.failure_coverage {Aux : Type} (D : Driver Aux) (N k : ℕ) (positive : 0 < N) :
    {w | (D.out N k w).isSome = true}ᶜ ⊆ ⋃ phase ∈ targets N k, D.failed N k phase := by
  intro w missing
  change ¬(D.out N k w).isSome = true at missing
  have miss : D.out N k w = none := by
    cases observed : D.out N k w <;> simp_all
  obtain ⟨phase, code⟩ := D.failure_tag_on_miss N k positive w miss
  exact Set.mem_iUnion.mpr ⟨phase, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, positive, code⟩⟩

theorem Driver.measurable_success {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (D : Driver Aux) (N k : ℕ) : MeasurableSet {w | (D.out N k w).isSome = true} := by
  by_cases positive : 0 < N
  · exact D.batch.engine.measurable positive k
  · simp only [Driver.out, ite_eq_right positive, Option.isSome_none, Bool.false_eq_true,
      Set.ofPred_false, MeasurableSet.empty]

theorem Driver.measurable_failure {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (D : Driver Aux) (N k : ℕ) (phase : Phase) : MeasurableSet (D.failed N k phase) := by
  by_cases positive : 0 < N
  · let cutoff := D.scale N k * BitYCutoffCm.f k N
    have same : D.failed N k phase =
        Status.Program.accepts D.taggedBlock (.inl phase) (store none (source N k)) cutoff := by
      ext w
      have paid := (D.trace N k positive w).exec
      change _ ↔ w ∈ Status.Program.accepts (run D.pipeline.stages) (.inl phase)
        (store none (source N k)) (D.scale N k * BitYCutoffCm.f k N)
      rw [Status.Program.accepts_iff _ _ paid (D.trace N k positive w).covers
        (le_trans (by omega : 2 * (D.observe N k w).work ≤ 2 * (D.observe N k w).work + 2)
          (D.clock N k positive w))]
      by_cases tag : (D.observe N k w).phase = some phase <;> simp [Driver.failed, store, positive, tag]
    rw [same]
    exact Status.measurable_win _ _ _ _
  · simp [Driver.failed, positive]

theorem Driver.batch_success {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (D : Driver Aux)
    (priced : ∃ᶠ k : ℕ in Filter.atTop, ∀ᶠ N : ℕ in Filter.atTop,
      NativeLiteralPrimeTest.test N = false →
      (∑ phase ∈ targets N k, BitZFair.law.real (D.failed N k phase)) ≤ 1 / 2) :
    PanelRetryClosureCm.BatchSuccess D.batch.engine := by
  apply Wave3DBatchLaws.fixed_batch_floor_of_event_coverage D.out targets D.failed D.measurable_success
  apply priced.mono
  intro k eventuallyPriced
  filter_upwards [eventuallyPriced, Filter.eventually_gt_atTop (0 : ℕ)] with N charge positive composite
  exact ⟨D.failure_coverage N k positive, charge composite⟩

theorem Driver.challenge_of_failure_sum {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (D : Driver Aux) (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (priced : ∃ᶠ k : ℕ in Filter.atTop, ∀ᶠ N : ℕ in Filter.atTop,
      NativeLiteralPrimeTest.test N = false →
      (∑ phase ∈ targets N k, BitZFair.law.real (D.failed N k phase)) ≤ 1 / 2) :
    ChallengeShapeAudit.CoppersmithGoal :=
  D.batch.challenge_of_success rh grh (D.batch_success priced)

end BatchFailureCoverageCm

#print axioms BatchFailureCoverageCm.Driver.failure_coverage
#print axioms BatchFailureCoverageCm.Driver.measurable_success
#print axioms BatchFailureCoverageCm.Driver.measurable_failure
#print axioms BatchFailureCoverageCm.Driver.challenge_of_failure_sum
