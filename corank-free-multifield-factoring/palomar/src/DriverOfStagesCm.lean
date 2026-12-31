module

public import BatchFailureCoverageCm

@[expose] public section

/-! Construct the observer from the five physical phase readers.
Only a passed guard forwards the unread suffix to the next phase. -/
noncomputable section
namespace DriverOfStagesCm

open BitTape BatchStageTraceCm BatchFailureCoverageCm Filter

structure Result (I : Type) where
  state : Store I Cell
  coins : List Bool
  work : ℕ
  phase : Option Phase := none

abbrev Reader (I : Type) := Stage I → Store I Cell → Stream → Result I

def run {I : Type} (read : Reader I) :
    List (Stage I) → Store I Cell → Stream → Result I
  | [], m, _ => ⟨m, [], 1, none⟩
  | stage :: stages, m, w =>
    let current := read stage m w
    if stage.passed (peek current.state) then
      let next := run read stages current.state (Fair.drop current.coins.length w)
      ⟨next.state, current.coins ++ next.coins, current.work + 1 + (next.work + 2), next.phase⟩
    else ⟨current.state, current.coins, current.work + 1 + (1 + 2), some stage.phase⟩

structure Valid {I : Type} (read : Reader I) (good : Store I Cell → Prop) (stage : Stage I) : Prop where
  runs : ∀ m, good m → ∀ w,
    let result := read stage m w
    stage.body.Exec m result.state result.coins result.work ∧
      Draw.Covers w 0 result.coins ∧
      (stage.passed (peek result.state) = true → good result.state)

theorem trace {I : Type} (read : Reader I) (good : Store I Cell → Prop) (stages : List (Stage I))
    (verified : ∀ stage ∈ stages, Valid read good stage) (m : Store I Cell) (initial : good m) (w : Stream) :
    let r := run read stages m w
    Trace stages m w r.state r.coins r.work r.phase := by
  induction stages generalizing m w with
  | nil => exact Trace.finished m w
  | cons stage rest ih =>
    let current := read stage m w
    obtain ⟨paid, covers, preserved⟩ := (verified stage List.mem_cons_self).runs m initial w
    by_cases pass : stage.passed (peek current.state) = true
    · have tail := ih (fun s h => verified s (List.mem_cons_of_mem _ h)) current.state
        (preserved pass) (Fair.drop current.coins.length w)
      simpa only [run, ite_eq_left pass, current] using Trace.passed paid covers pass tail
    · have failed : stage.passed (peek current.state) = false := Bool.eq_false_iff.mpr pass
      simpa only [run, current, ite_eq_right pass] using Trace.rejected (rest := rest) paid covers failed

def firstFailure {I : Type} (read : Reader I) (phase : Phase) :
    List (Stage I) → Store I Cell → Stream → Prop
  | [], _, _ => False
  | stage :: stages, m, w =>
    let result := read stage m w
    (stage.passed (peek result.state) = false ∧ stage.phase = phase) ∨
      (stage.passed (peek result.state) = true ∧
        firstFailure read phase stages result.state (Fair.drop result.coins.length w))

theorem phase_iff {I : Type} (read : Reader I) (phase : Phase)
    (stages : List (Stage I)) (m : Store I Cell) (w : Stream) :
    (run read stages m w).phase = some phase ↔ firstFailure read phase stages m w := by
  induction stages generalizing m w with
  | nil => simp [run, firstFailure]
  | cons stage rest ih =>
    cases pass : stage.passed (peek (read stage m w).state)
    · simp only [run, pass, reduceCtorEq, ite_false, Option.some.injEq, firstFailure, true_and,
        false_and, or_false]
    · simp only [run, pass, ite_true, firstFailure, reduceCtorEq, false_and, true_and, false_or, ih]

structure Controller (Aux : Type) where
  pipeline : Pipeline Aux
  reader : ℕ → ℕ → Reader (Work Aux)
  decode : Store (Work Aux) Cell → Option ℕ
  scale : ℕ → ℕ → ℕ
  scaleSmall : BitYFeasible.Small BitYParameters.width (fun q => scale q.N q.k)

def Controller.result {Aux : Type} (C : Controller Aux) (N k : ℕ) (w : Stream) :=
  run (C.reader N k) C.pipeline.stages (source N k) w

structure Checked {Aux : Type} (C : Controller Aux) : Prop where
  good : ∀ N k, 0 < N → ∃ inv : Store (Work Aux) Cell → Prop,
    inv (source N k) ∧ ∀ stage ∈ C.pipeline.stages, Valid (C.reader N k) inv stage
  publicResult : ∀ N k, 0 < N → ∀ w i,
    let state := (C.result N k w).state
    state (.inl i) = Compact.output N (C.decode state) i
  clock : ∀ N k, 0 < N → ∀ w, 2 * (C.result N k w).work + 2 ≤ C.scale N k * BitYCutoffCm.f k N
  sound : ∀ N k, 0 < N → ∀ w d, C.decode (C.result N k w).state = some d → BitXHeap.Safe N d

def Controller.driver {Aux : Type} (C : Controller Aux) (checked : Checked C) : Driver Aux where
  pipeline := C.pipeline
  scale := C.scale
  scaleSmall := C.scaleSmall
  observe N k w :=
    let r := C.result N k w
    ⟨r.state, C.decode r.state, r.phase, r.coins, r.work⟩
  trace N k positive w := by
    obtain ⟨inv, initial, valid⟩ := checked.good N k positive
    exact trace (C.reader N k) inv C.pipeline.stages valid (source N k) initial w
  publicResult := checked.publicResult
  clock := checked.clock
  sound := checked.sound

theorem Controller.failed_iff {Aux : Type} (C : Controller Aux) (checked : Checked C)
    (N k : ℕ) (phase : Phase) (w : Stream) :
    w ∈ (C.driver checked).failed N k phase ↔
      0 < N ∧ firstFailure (C.reader N k) phase C.pipeline.stages (source N k) w := by
  exact and_congr_right (fun _ => phase_iff (C.reader N k) phase C.pipeline.stages (source N k) w)

theorem Controller.challenge_of_phase_bounds {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (C : Controller Aux) (checked : Checked C)
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (priced : ∃ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      NativeLiteralPrimeTest.test N = false → ∀ phase : Phase,
        BitZFair.law.real ((C.driver checked).failed N k phase) ≤ 1 / 10) :
    ChallengeShapeAudit.CoppersmithGoal := by
  apply (C.driver checked).challenge_of_failure_sum rh grh
  apply priced.mono
  intro k events
  filter_upwards [events] with N bounds composite
  have count : (targets N k).card = 5 := by change (Finset.univ : Finset Phase).card = 5; decide
  calc
    (∑ phase ∈ targets N k, BitZFair.law.real ((C.driver checked).failed N k phase)) ≤
        ∑ _phase ∈ targets N k, (1 / 10 : ℝ) :=
      Finset.sum_le_sum (fun phase _ => bounds composite phase)
    _ = 1 / 2 := by rw [Finset.sum_const, count]; norm_num

end DriverOfStagesCm

#print axioms DriverOfStagesCm.trace
#print axioms DriverOfStagesCm.Controller.failed_iff

#print axioms DriverOfStagesCm.Controller.challenge_of_phase_bounds
