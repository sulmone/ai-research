module

public import BitTapeDrawBlock
public import BitTapeFairCylinder
public import BitTapeArena
import all BitTapeDrawBlock
import all BitTapeFairCylinder
import all BitTapeArena

@[expose] public section

/-! A countdown tape advances in lockstep with a physical draw rule.
The wrapper returns the observed stop bit, the exact consumed prefix,
and the residual public and scratch tapes. -/
namespace CensoredDrawCm

open BitTape

abbrev Tape (I : Type) := Option (Option I)

def store {I : Type} (fuel : ℕ) (status : Option Bool) (state : Store I Cell) : Store (Tape I) Cell
  | none => Arena.tally fuel
  | some none => status.toList.map Cell.bit
  | some (some i) => state i

structure Observation (I Q : Type) where
  control : Q
  tapes : Store I Cell
  remaining : ℕ
  coins : List Bool

def observe {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q) :
    ℕ → Q → Store I Cell → Stream → Observation I Q
  | 0, q, m, _ => ⟨q, m, 0, []⟩
  | n + 1, q, m, w =>
    if q = done then ⟨q, m, n + 1, []⟩ else
    let tick := Draw.step raw q m (w 0)
    let tail := observe raw done n tick.1 tick.2.1 (Fair.drop tick.2.2.length w)
    {tail with coins := tick.2.2 ++ tail.coins}

def finishRule {I Q : Type} (returned : Bool) : Bool × (Bool → Option Q × (Tape I → Cmd Cell)) :=
  Draw.pureStep none (fun
    | some none => .push (.bit returned)
    | _ => .stay)

def rule {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q) :
    Draw.Rule (Tape I) Cell (Option Q)
  | none, _ => Draw.idle none
  | some q, view =>
    if q = done then finishRule true
    else if (view none).isNone then finishRule false
    else
      let z := raw q (fun i => view (some (some i)))
      (z.1, fun bit =>
        let result := z.2 bit
        (some result.1, fun
          | none => .pop
          | some none => .stay
          | some (some i) => result.2 i))

theorem stopped {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q) :
    Draw.Stopped (rule raw done) none := fun _ => rfl

private theorem done_step {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q)
    (done : Q) (fuel : ℕ) (m : Store I Cell) :
    Draw.Runs (rule raw done) (some done) (store fuel none m)
      none (store fuel (some true) m) [] 1 := by
  apply Draw.Runs.one false
  · simp [Draw.step, rule, finishRule, Draw.pureStep]
  · simp [Draw.step, rule, finishRule, Draw.pureStep]
  · intro i
    rcases i with (_ | i)
    · simp [Draw.step, rule, finishRule, Draw.pureStep, store, update, Cmd.act]
    · cases i <;> simp [Draw.step, rule, finishRule, Draw.pureStep, store, update, Cmd.act]

private theorem empty_step {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q)
    (q done : Q) (m : Store I Cell) (stillRunning : q ≠ done) :
    Draw.Runs (rule raw done) (some q) (store 0 none m)
      none (store 0 (some false) m) [] 1 := by
  apply Draw.Runs.one false
  · simp [Draw.step, rule, finishRule, Draw.pureStep, stillRunning, peek, store, Arena.tally]
  · simp [Draw.step, rule, finishRule, Draw.pureStep, stillRunning, peek, store, Arena.tally]
  · intro i
    rcases i with (_ | i)
    · simp [Draw.step, rule, finishRule, Draw.pureStep, stillRunning, peek, store, Arena.tally, update, Cmd.act]
    · cases i <;> simp [Draw.step, rule, finishRule, Draw.pureStep, stillRunning,
        peek, store, Arena.tally, update, Cmd.act]

private theorem live_step {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q)
    (q done : Q) (m : Store I Cell) (n : ℕ) (bit : Bool) (running : q ≠ done) :
    let result := Draw.step raw q m bit
    Draw.Runs (rule raw done) (some q) (store (n + 1) none m)
      (some result.1) (store n none result.2.1) result.2.2 1 := by
  have ruleEq : rule raw done (some q) (peek (store (n + 1) none m)) =
      ((raw q (peek m)).1, fun b =>
        let result := (raw q (peek m)).2 b
        (some result.1, fun
          | none => Cmd.pop
          | some none => .stay
          | some (some i) => result.2 i)) := by
    simp only [rule, ite_eq_right running]
    rfl
  apply Draw.Runs.one bit
  · simp [Draw.step, ruleEq]
  · simp [Draw.step, ruleEq]
  · intro i
    rcases i with (_ | i)
    · simp [Draw.step, ruleEq, update, Cmd.act, store, Arena.tally]
    · cases i <;> simp [Draw.step, ruleEq, store, update, Cmd.act]

theorem observe_run {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q)
    (fuel : ℕ) (q : Q) (m : Store I Cell) (w : Stream) :
    let seen := observe raw done fuel q m w
    Draw.Runs (rule raw done) (some q) (store fuel none m) none
      (store seen.remaining (some (decide (seen.control = done))) seen.tapes) seen.coins (fuel + 1) :=
  by
    induction fuel generalizing q m w with
    | zero =>
      by_cases returned : q = done
      · subst q
        simpa [observe] using done_step raw done 0 m
      · simpa [observe, returned] using empty_step raw q done m returned
    | succ n ih =>
      by_cases returned : q = done
      · subst q
        simpa [observe] using (done_step raw done (n + 1) m).mono (by omega : 1 ≤ n + 1 + 1)
      · let seen := Draw.step raw q m (w 0)
        have tick := live_step raw q done m n (w 0) returned
        have tail := ih seen.1 seen.2.1 (Fair.drop seen.2.2.length w)
        simpa only [observe, ite_eq_right returned, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          tick.trans tail

theorem observe_covers {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q)
    (fuel : ℕ) (q : Q) (m : Store I Cell) (w : Stream) :
    Draw.Covers w 0 (observe raw done fuel q m w).coins := by
  induction fuel generalizing q m w with
  | zero => trivial
  | succ n ih =>
    by_cases returned : q = done
    · simp [observe, returned, Draw.Covers]
    · let tick := Draw.step raw q m (w 0)
      have init : Draw.Covers w 0 tick.2.2 := by
        by_cases asks : (raw q (peek m)).1 = true <;> simp [tick, Draw.step, asks, Draw.Covers]
      simp only [observe, ite_eq_right returned]
      refine Draw.covers_append.mpr ⟨init, ?_⟩
      simpa using (Fair.covers_drop _ _ _ _).mp (ih tick.1 tick.2.1 _)

theorem observe_raw {I Q : Type} [DecidableEq Q] (raw : Draw.Rule I Cell Q) (done : Q)
    (fuel : ℕ) (q : Q) (m : Store I Cell) (w : Stream) :
    let seen := observe raw done fuel q m w
    Draw.Runs raw q m seen.control seen.tapes seen.coins fuel := by
  induction fuel generalizing q m w with
  | zero => exact .refl _ _
  | succ n ih =>
    by_cases returned : q = done
    · simp only [observe, ite_eq_left returned]
      exact (Draw.Runs.refl q m).mono (by omega)
    · let tick := Draw.step raw q m (w 0)
      have first : Draw.Runs raw q m tick.1 tick.2.1 tick.2.2 1 := .single (w 0) rfl
      have tail := ih tick.1 tick.2.1 (Fair.drop tick.2.2.length w)
      simpa only [observe, ite_eq_right returned, Nat.add_comm] using first.trans tail

end CensoredDrawCm

#print axioms CensoredDrawCm.observe_run
#print axioms CensoredDrawCm.observe_covers
#print axioms CensoredDrawCm.observe_raw
