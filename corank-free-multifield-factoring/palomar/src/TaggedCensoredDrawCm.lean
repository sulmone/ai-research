module

public import BoundedPhaseLawCm
public import BitTapeDrawSubcall
import all BitTapeDrawSubcall

public section

/-! Reuse the actual censored rule and stamp one phase tape on its
terminal transition. The original countdown, stop bit, and data retain
their exact values and the bit requests are unchanged. -/
noncomputable section
namespace TaggedCensoredDrawCm

open BitTape BatchStageTraceCm

set_option maxRecDepth 24000
set_option maxHeartbeats 700000

structure Classifier (I Q : Type) where
  active : Q → Phase
  finished : View I Cell → Option Phase

abbrev Tape (I : Type) := Phase ⊕ CensoredDrawCm.Tape I

@[expose] def bank {I : Type} (failure : Option Phase) (m : Store (CensoredDrawCm.Tape I) Cell) : Store (Tape I) Cell :=
  BatchStageTraceCm.store failure m

@[expose] def store {I : Type} (fuel : ℕ) (status : Option Bool) (failure : Option Phase)
    (m : Store I Cell) : Store (Tape I) Cell :=
  bank failure (CensoredDrawCm.store fuel status m)

@[expose] def strip {I : Type} (m : Store (Tape I) Cell) : Store (CensoredDrawCm.Tape I) Cell :=
  fun i => m (.inr i)

private def stampAt {I Q : Type} [DecidableEq Q] (classifier : Classifier I Q) (done : Q) :
    Option Q → View (CensoredDrawCm.Tape I) Cell → Option Phase
  | none, _ => none
  | some q, v =>
    if q = done then classifier.finished (fun i => v (some (some i)))
    else if (v none).isNone then some (classifier.active q) else none

def rule {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q) (classifier : Classifier I Q) :
    Draw.Rule (Tape I) Cell (Option Q) := fun q v =>
  let view := fun i => v (.inr i)
  let prior := CensoredDrawCm.rule raw done q view
  let tag := stampAt classifier done q view
  (prior.1, fun b =>
    let next := prior.2 b
    (next.1, fun
      | .inl p => if tag = some p then .push (.bit true) else .stay
      | .inr i => next.2 i))

theorem stopped {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q)
    (classifier : Classifier I Q) : Draw.Stopped (rule raw done classifier) none := by
  intro v
  apply Prod.ext
  · rfl
  · funext b
    apply Prod.ext
    · rfl
    · funext i
      cases i <;> rfl

/-- Projection commutes with every physical step, including the
transition that stamps the phase. -/
theorem raw_step {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q)
    (classifier : Classifier I Q) (q : Option Q) (m : Store (Tape I) Cell) (b : Bool) :
    let actual := Draw.step (rule raw done classifier) q m b
    (actual.1, strip actual.2.1, actual.2.2) =
      Draw.step (CensoredDrawCm.rule raw done) q (strip m) b := by rfl

private theorem step_bank {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q)
    (classifier : Classifier I Q) (q : Option Q) (m : Store (CensoredDrawCm.Tape I) Cell) (b : Bool) :
    let original := Draw.step (CensoredDrawCm.rule raw done) q m b
    Draw.step (rule raw done classifier) q (bank none m) b =
      (original.1, bank (stampAt classifier done q (peek m)) original.2.1, original.2.2) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  rcases i with (p|i)
  · change (if stampAt classifier done q (peek m) = some p then Cmd.push (Cell.bit true) else Cmd.stay).act [] =
      if stampAt classifier done q (peek m) = some p then [Cell.bit true] else []
    by_cases h : stampAt classifier done q (peek m) = some p <;> simp [h, Cmd.act]
  · rfl

@[expose] def phaseOf {I Q : Type} [DecidableEq Q] (classifier : Classifier I Q) (done : Q)
    (o : CensoredDrawCm.Observation I Q) : Option Phase :=
  if o.control = done then classifier.finished (peek o.tapes) else some (classifier.active o.control)

@[expose] def observed {I Q : Type} [DecidableEq Q] (classifier : Classifier I Q) (done : Q)
    (o : CensoredDrawCm.Observation I Q) : Store (Tape I) Cell :=
  store o.remaining (some (decide (o.control = done))) (phaseOf classifier done o) o.tapes

private theorem returned_step {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q)
    (classifier : Classifier I Q) (fuel : ℕ) (m : Store I Cell) :
    Draw.Runs (rule raw done classifier) (some done) (store fuel none none m)
      none (store fuel (some true) (classifier.finished (peek m)) m) [] 1 := by
  have data : Draw.step (CensoredDrawCm.rule raw done) (some done) (CensoredDrawCm.store fuel none m) false =
      (none, CensoredDrawCm.store fuel (some true) m, []) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Draw.step,CensoredDrawCm.rule,CensoredDrawCm.finishRule,Draw.pureStep]
    · funext i
      rcases i with (_|(_|_)) <;>
        simp [Draw.step,CensoredDrawCm.rule,CensoredDrawCm.finishRule,Draw.pureStep,CensoredDrawCm.store,update,Cmd.act]
    · simp [Draw.step,CensoredDrawCm.rule,CensoredDrawCm.finishRule,Draw.pureStep]
  apply Draw.Runs.single false
  change Draw.step (rule raw done classifier) (some done) (bank none (CensoredDrawCm.store fuel none m)) false = _
  rw [step_bank, data]
  simp [stampAt, store, peek, CensoredDrawCm.store]
  rfl

private theorem expired_step {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q)
    (classifier : Classifier I Q) (q : Q) (m : Store I Cell) (still : q ≠ done) :
    Draw.Runs (rule raw done classifier) (some q) (store 0 none none m)
      none (store 0 (some false) (some (classifier.active q)) m) [] 1 := by
  have data : Draw.step (CensoredDrawCm.rule raw done) (some q) (CensoredDrawCm.store 0 none m) false =
      (none, CensoredDrawCm.store 0 (some false) m, []) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Draw.step,CensoredDrawCm.rule,CensoredDrawCm.finishRule,Draw.pureStep,still,peek,CensoredDrawCm.store,Arena.tally]
    · funext i
      rcases i with (_|(_|_)) <;>
        simp [Draw.step,CensoredDrawCm.rule,CensoredDrawCm.finishRule,Draw.pureStep,still,peek,
          CensoredDrawCm.store,Arena.tally,update,Cmd.act]
    · simp [Draw.step,CensoredDrawCm.rule,CensoredDrawCm.finishRule,Draw.pureStep,still,peek,CensoredDrawCm.store,Arena.tally]
  apply Draw.Runs.single false
  change Draw.step (rule raw done classifier) (some q) (bank none (CensoredDrawCm.store 0 none m)) false = _
  rw [step_bank, data]
  simp [stampAt, store, peek, CensoredDrawCm.store, still, Arena.tally]

private theorem live_step {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q)
    (classifier : Classifier I Q) (q : Q) (m : Store I Cell) (n : ℕ) (b : Bool) (still : q ≠ done) :
    let tick := Draw.step raw q m b
    Draw.Runs (rule raw done classifier) (some q) (store (n+1) none none m)
      (some tick.1) (store n none none tick.2.1) tick.2.2 1 := by
  intro tick
  have eq : CensoredDrawCm.rule raw done (some q) (peek (CensoredDrawCm.store (n+1) none m)) =
      ((raw q (peek m)).1, fun b =>
        let result := (raw q (peek m)).2 b
        (some result.1, fun
          | none => Cmd.pop
          | some none => .stay
          | some (some i) => result.2 i)) := by
    simp only [CensoredDrawCm.rule, ite_eq_right still]
    rfl
  have data : Draw.step (CensoredDrawCm.rule raw done) (some q) (CensoredDrawCm.store (n+1) none m) b =
      (some tick.1, CensoredDrawCm.store n none tick.2.1, tick.2.2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Draw.step, eq, tick]
    · funext i
      rcases i with (_|(_|_)) <;> simp [Draw.step, eq, tick, update, Cmd.act,CensoredDrawCm.store,Arena.tally]
    · simp [Draw.step, eq, tick]
  apply Draw.Runs.single b
  change Draw.step (rule raw done classifier) (some q) (bank none (CensoredDrawCm.store (n+1) none m)) b = _
  rw [step_bank, data]
  simp [stampAt, store, peek, CensoredDrawCm.store, still, Arena.tally]

theorem observe_run {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q)
    (classifier : Classifier I Q) (fuel : ℕ) (q : Q) (m : Store I Cell) (w : Stream) :
    let seen := CensoredDrawCm.observe raw done fuel q m w
    Draw.Runs (rule raw done classifier) (some q) (store fuel none none m) none
      (observed classifier done seen) seen.coins (fuel+1) := by
  induction fuel generalizing q m w with
  | zero =>
    by_cases h : q = done
    · subst q
      simpa only [CensoredDrawCm.observe, observed, phaseOf, ite_true, decide_true] using
        returned_step raw done classifier 0 m
    · simpa [CensoredDrawCm.observe, observed, phaseOf, h] using expired_step raw done classifier q m h
  | succ n ih =>
    by_cases h : q = done
    · subst q
      simpa only [CensoredDrawCm.observe, observed, phaseOf, ite_true, decide_true] using
        (returned_step raw done classifier (n+1) m).mono (by omega : 1 ≤ n+1+1)
    · let tick := Draw.step raw q m (w 0)
      have first := live_step raw done classifier q m n (w 0) h
      have after := ih tick.1 tick.2.1 (Fair.drop tick.2.2.length w)
      simpa only [CensoredDrawCm.observe, ite_eq_right h, observed, phaseOf, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm] using first.trans after

private def ports (I : Type) : Link I I where
  toSlot := some
  fromSlot := some
  forward := by intro i j h; cases h; rfl
  backward := by intro i j h; cases h; rfl

def block {I : Type} [Fintype I] (P : Draw.Block I) (classifier : Classifier (I ⊕ P.Aux) P.PC) :
    Draw.Block (Tape (I ⊕ P.Aux)) :=
  (ports _).drawCall (rule P.rule P.done classifier) (some P.start) none (stopped P.rule P.done classifier)

theorem exec {I : Type} [Fintype I] (P : Draw.Block I)
    (classifier : Classifier (I ⊕ P.Aux) P.PC) (fuel : ℕ) (m : Store I Cell) (w : Stream) :
    let seen := CensoredDrawCm.observe P.rule P.done fuel P.start (Block.fill P.Aux m) w
    (block P classifier).Exec (store fuel none none (Block.fill P.Aux m)) (observed classifier P.done seen)
      seen.coins (fuel+1) ∧ Draw.Covers w 0 seen.coins := by
  exact ⟨(ports _).drawInvoke (stopped P.rule P.done classifier)
    (observe_run P.rule P.done classifier fuel P.start (Block.fill P.Aux m) w)
    (fun _ => rfl) (fun _ => rfl) (by intro i h; cases h),
    CensoredDrawCm.observe_covers _ _ _ _ _ _⟩

theorem original_store {I Q : Type} [DecidableEq Q] (classifier : Classifier I Q) (done : Q)
    (o : CensoredDrawCm.Observation I Q) :
    strip (observed classifier done o) = CensoredDrawCm.store o.remaining (some (decide (o.control = done))) o.tapes := by
  rfl

theorem phase_cell {I Q : Type} [DecidableEq Q] (classifier : Classifier I Q) (done : Q)
    (o : CensoredDrawCm.Observation I Q) (phase : Phase) :
    observed classifier done o (.inl phase) = [.bit true] ↔ phaseOf classifier done o = some phase := by
  by_cases h : phaseOf classifier done o = some phase <;> simp [observed, store, bank, BatchStageTraceCm.store, h]

end TaggedCensoredDrawCm

#print axioms TaggedCensoredDrawCm.raw_step
#print axioms TaggedCensoredDrawCm.exec
#print axioms TaggedCensoredDrawCm.original_store
