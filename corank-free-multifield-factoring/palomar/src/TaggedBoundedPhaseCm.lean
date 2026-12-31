module

public import TaggedCensoredDrawCm
public import BitTapeFairPrefix
import all BitTapeFairPrefix

@[expose] public section

/-! The physical phase tapes have the finite cylinder law of the
actual censored run, and implement the BoundedPhaseLaw debits. -/
noncomputable section
namespace TaggedBoundedPhaseCm

open BitTape BatchStageTraceCm MeasureTheory Filter
open TaggedCensoredDrawCm (Classifier phaseOf observed)

set_option maxRecDepth 27000
set_option maxHeartbeats 850000

def pad {n : ℕ} (x : Fin n → Bool) : Stream :=
  fun i => if h : i < n then x ⟨i,h⟩ else false

def prefixes {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q)
    (classifier : Classifier I Q) (fuel : ℕ) (q : Q) (m : Store I Cell) (p : Phase) :
    Finset (Fin fuel → Bool) :=
  Finset.univ.filter (fun x => phaseOf classifier done (CensoredDrawCm.observe raw done fuel q m (pad x)) = some p)

def stamped {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q)
    (classifier : Classifier I Q) (fuel : ℕ) (q : Q) (m : Store I Cell) (p : Phase) :
    Set Stream :=
  {w | observed classifier done (CensoredDrawCm.observe raw done fuel q m w) (.inl p) = [.bit true]}

theorem partition {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q)
    (classifier : Classifier I Q) (fuel : ℕ) (q : Q) (m : Store I Cell) (p : Phase) :
    stamped raw done classifier fuel q m p =
      ⋃ x ∈ prefixes raw done classifier fuel q m p, BitZFair.part x := by
  ext w
  change (observed classifier done (CensoredDrawCm.observe raw done fuel q m w)) (.inl p) =
      [.bit true] ↔ _
  rw [TaggedCensoredDrawCm.phase_cell]
  simp only [Set.mem_iUnion, prefixes, Finset.mem_filter, Finset.mem_univ, true_and, BitZFair.part, Set.mem_ofPred_eq]
  have same : ∀ i < fuel, w i = pad (BitZFair.cut fuel w) i := by
    intro i h
    simp only [pad, dite_eq_left h, BitZFair.cut]
  have agree := BoundedPhaseLawCm.observe_agrees raw done fuel q m w (pad (BitZFair.cut fuel w)) same
  constructor
  · intro tagged
    exact ⟨BitZFair.cut fuel w, by rwa [← agree], rfl⟩
  · rintro ⟨x, hit, rfl⟩
    rwa [agree]

/-- The tag's exact fair mass is the number of tagged fuel prefixes
times the uniform mass of one such prefix. -/
theorem mass {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q)
    (classifier : Classifier I Q) (fuel : ℕ) (q : Q) (m : Store I Cell) (p : Phase) :
    BitZFair.law.real (stamped raw done classifier fuel q m p) =
      (prefixes raw done classifier fuel q m p).card * (1/2:ℝ)^fuel := by
  let s := prefixes raw done classifier fuel q m p
  have separate : (s : Set (Fin fuel → Bool)).PairwiseDisjoint BitZFair.part := by
    intro a _ b _ different
    apply Set.disjoint_left.mpr
    intro w ha hb
    exact different ((show BitZFair.cut fuel w = a from ha).symm.trans hb)
  rw [partition, measureReal_biUnion_finset separate (fun i _ => BitZFair.measurable_part i)]
  simp [BitZFair.mass, s]

theorem measurable_stamped {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q)
    (classifier : Classifier I Q) (fuel : ℕ) (q : Q) (m : Store I Cell) (p : Phase) :
    MeasurableSet (stamped raw done classifier fuel q m p) := by
  rw [partition]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun i _ => BitZFair.measurable_part i)

theorem markers_unique {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q)
    (classifier : Classifier I Q) (fuel : ℕ) (q : Q) (m : Store I Cell) (w : Stream)
    {a b : Phase} (left : w ∈ stamped raw done classifier fuel q m a)
    (right : w ∈ stamped raw done classifier fuel q m b) : a = b := by
  have x := (TaggedCensoredDrawCm.phase_cell classifier done (CensoredDrawCm.observe raw done fuel q m w) a).mp left
  have y := (TaggedCensoredDrawCm.phase_cell classifier done (CensoredDrawCm.observe raw done fuel q m w) b).mp right
  exact Option.some.inj (x.symm.trans y)

def completedReader (C : BoundedBatchCm.Checked)
    (reject : View (BoundedBatchCm.Internal C.raw) Cell → Phase) :
    View (BoundedBatchCm.Internal C.raw) Cell → Option Phase :=
  fun v => if v (.inl .flag) == some (.bit true) then none else some (reject v)

def agreesAtDone (C : BoundedBatchCm.Checked) (tags : BoundedPhaseLawCm.Tags C)
    (read : View (BoundedBatchCm.Internal C.raw) Cell → Option Phase) : Prop :=
  ∀ N k, 0 < N → ∀ w : Stream,
    let obs := BoundedPhaseLawCm.seen C N k w
    obs.control = C.raw.done →
      read (peek obs.tapes) = if (C.value obs.tapes).isSome then none else some (tags.rejected obs.tapes)

theorem completed_agrees (C : BoundedBatchCm.Checked) (tags : BoundedPhaseLawCm.Tags C)
    (read : View (BoundedBatchCm.Internal C.raw) Cell → Phase)
    (reject : ∀ N k, 0 < N → ∀ w : Stream,
      let obs := BoundedPhaseLawCm.seen C N k w
      obs.control = C.raw.done → read (peek obs.tapes) = tags.rejected obs.tapes) :
    agreesAtDone C tags (completedReader C read) := by
  intro N k positive w obs finished
  have ran := CensoredDrawCm.observe_raw C.raw.rule C.raw.done (BitYCutoffCm.f k N) C.raw.start
    (Block.fill C.raw.Aux (BoundedBatchCm.input N k)) w
  change Draw.Runs C.raw.rule C.raw.start (Block.fill C.raw.Aux (BoundedBatchCm.input N k))
    obs.control obs.tapes obs.coins (BitYCutoffCm.f k N) at ran
  rw [finished] at ran
  have flag := C.canonical N k positive _ _ _ ran .flag
  have classified := reject N k positive w finished
  cases v : C.value obs.tapes with
  | none =>
    have off : (obs.tapes (.inl .flag)).head? = some (.bit false) := by rw [flag, v]; rfl
    simpa only [completedReader, peek, off, Bool.false_eq_true, beq_eq_false_iff_ne.mpr
      (show (some (.bit false) : Option Cell) ≠ some (.bit true) by decide), ite_false, v,
      Option.isSome_none] using congrArg some classified
  | some d =>
    have on : (obs.tapes (.inl .flag)).head? = some (.bit true) := by rw [flag, v]; rfl
    simp only [completedReader, peek, on, beq_self_eq_true, ite_true, Option.isSome_some]

def physical (C : BoundedBatchCm.Checked) (tags : BoundedPhaseLawCm.Tags C)
    (read : View (BoundedBatchCm.Internal C.raw) Cell → Option Phase) (N k : ℕ) (p : Phase) :=
  stamped C.raw.rule C.raw.done ⟨tags.active,read⟩ (BitYCutoffCm.f k N) C.raw.start
    (Block.fill C.raw.Aux (BoundedBatchCm.input N k)) p

theorem bounded_agreement (C : BoundedBatchCm.Checked) (tags : BoundedPhaseLawCm.Tags C)
    (read : View (BoundedBatchCm.Internal C.raw) Cell → Option Phase)
    (compatible : agreesAtDone C tags read) (N k : ℕ) (positive : 0 < N) (p : Phase) :
    physical C tags read N k p = BoundedPhaseLawCm.failed C tags N k p := by
  ext w
  let obs := BoundedPhaseLawCm.seen C N k w
  change observed ⟨tags.active,read⟩ C.raw.done obs (.inl p) = [.bit true] ↔
    BoundedPhaseLawCm.failure C tags N k w = some p
  rw [TaggedCensoredDrawCm.phase_cell]
  change (if obs.control = C.raw.done then read (peek obs.tapes) else some (tags.active obs.control)) = some p ↔
    (if obs.control = C.raw.done then
      if (C.value obs.tapes).isSome then none else some (tags.rejected obs.tapes)
      else some (tags.active obs.control)) = some p
  by_cases h : obs.control = C.raw.done
  · rw [ite_eq_left h, ite_eq_left h, compatible N k positive w h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Run the physical five-phase observer from the Checked machine's
actual input. Its phase tapes agree with the old debit events. -/
theorem physical_exec (C : BoundedBatchCm.Checked) (tags : BoundedPhaseLawCm.Tags C)
    (read : View (BoundedBatchCm.Internal C.raw) Cell → Option Phase)
    (compatible : agreesAtDone C tags read) (N k : ℕ) (positive : 0 < N) (w : Stream) :
    let classifier : Classifier (BoundedBatchCm.Internal C.raw) C.raw.PC := ⟨tags.active,read⟩
    let start := Block.fill C.raw.Aux (BoundedBatchCm.input N k)
    let seen := BoundedPhaseLawCm.seen C N k w
    let out := observed classifier C.raw.done seen
    (TaggedCensoredDrawCm.block C.raw classifier).Exec
      (TaggedCensoredDrawCm.store (BitYCutoffCm.f k N) none none start) out seen.coins (BitYCutoffCm.f k N+1) ∧
      Draw.Covers w 0 seen.coins ∧
      TaggedCensoredDrawCm.strip out =
        CensoredDrawCm.store seen.remaining (some (decide (seen.control = C.raw.done))) seen.tapes ∧
      ∀ p, out (.inl p) = [.bit true] ↔ BoundedPhaseLawCm.failure C tags N k w = some p := by
  intro classifier start seen out
  obtain ⟨ran, coins⟩ := TaggedCensoredDrawCm.exec C.raw classifier (BitYCutoffCm.f k N)
    (BoundedBatchCm.input N k) w
  refine ⟨ran, coins, rfl, ?_⟩
  intro p
  change w ∈ physical C tags read N k p ↔ w ∈ BoundedPhaseLawCm.failed C tags N k p
  rw [bounded_agreement C tags read compatible N k positive p]

theorem challenge (C : BoundedBatchCm.Checked) (tags : BoundedPhaseLawCm.Tags C)
    (read : View (BoundedBatchCm.Internal C.raw) Cell → Option Phase)
    (compatible : agreesAtDone C tags read)
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (charged : ∃ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      NativeLiteralPrimeTest.test N = false →
      (∑ p ∈ BatchFailureCoverageCm.targets N k, BitZFair.law.real (physical C tags read N k p)) ≤ 1 / 2) :
    ChallengeShapeAudit.CoppersmithGoal := by
  apply BoundedPhaseLawCm.challenge_of_failure_sum C tags rh grh
  apply charged.mono
  intro k times
  filter_upwards [times, eventually_gt_atTop (0 : ℕ)] with N paid positive
  intro composite
  have same := Finset.sum_congr (rfl : BatchFailureCoverageCm.targets N k = _) (fun p _ =>
    congrArg BitZFair.law.real (bounded_agreement C tags read compatible N k positive p))
  rw [← same]
  exact paid composite

end TaggedBoundedPhaseCm

#print axioms TaggedBoundedPhaseCm.mass
#print axioms TaggedBoundedPhaseCm.completed_agrees
#print axioms TaggedBoundedPhaseCm.bounded_agreement
#print axioms TaggedBoundedPhaseCm.physical_exec
#print axioms TaggedBoundedPhaseCm.challenge
