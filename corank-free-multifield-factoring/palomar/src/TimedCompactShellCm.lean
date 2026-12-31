/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedCensoredExecCm
public import FreshCompactReachedCm
public import BoundedBatchCm
public import BoundedPhaseLawCm
public import BandShellBulkRoundCm
public import BatchStageTraceCm

public section

/-! Physically compose the compact setup and reached shell/Pass-1
controller, then observe that same raw program with the countdown.
Source-request construction stays an explicit deterministic stage. -/
noncomputable section
namespace TimedCompactShellCm

open BitTape BitXCode MeasureTheory
open TreeIO (state)
open FreshSetupBootCm (Knobs)
open BatchStageTraceCm (Phase)

set_option maxRecDepth 39000
set_option maxHeartbeats 3200000

abbrev Tape := FreshSetupEntryCm.Tape ⊕ Pair.Port

@[expose] def bank (setup : Store FreshSetupEntryCm.Tape Cell) (shell : Store Pair.Port Cell) : Store Tape Cell :=
  Sum.elim setup shell

private def setupLink : Link FreshSetupEntryCm.Tape Tape where
  toSlot s := some (.inl s)
  fromSlot | .inl s => some s | _ => none
  forward := by intro s p h; cases h; rfl
  backward := by rintro (_ | _) s h <;> cases h; rfl

private def shellLink : Link Pair.Port Tape where
  toSlot s := some (.inr s)
  fromSlot | .inr s => some s | _ => none
  forward := by intro s p h; cases h; rfl
  backward := by rintro (_ | _) s h <;> cases h; rfl

@[expose] def ready (view : View Tape Cell) : Bool := (view (.inr .second)).isSome

private def skipShell := (Order.Control.one (fun (_ : View Tape Cell) _ => .stay)).draw

def raw (knobs : Knobs) (plan : Block Tape) (source : Draw.Block Pair.Port) (bulkEntry : T) :=
  (setupLink.drawSub (FreshSetupEntryCm.full knobs)).seq
    (plan.draw.seq (Draw.Block.choose ready
      (shellLink.drawSub (BandShellBulkRoundCm.cascade source bulkEntry)) skipShell))

def active (knobs : Knobs) (plan : Block Tape) (source : Draw.Block Pair.Port)
    (bulkEntry : T) : (raw knobs plan source bulkEntry).PC → Phase
  | .inl _ => .setup
  | .inr _ => .cascade

@[expose] def work (setup plan shell : ℕ) := setup + 1 + (plan + 1 + (shell + 2))

theorem assembled {knobs : Knobs} {plan : Block Tape} {source : Draw.Block Pair.Port}
    {bulkEntry : T} {initial installed : Store FreshSetupEntryCm.Tape Cell}
    {scratch prepared final : Store Pair.Port Cell}
    {setupCoins shellCoins : List Bool} {setupWork planWork shellWork : ℕ}
    (setup : (FreshSetupEntryCm.full knobs).Exec initial installed setupCoins setupWork)
    (built : plan.Exec (bank installed scratch) (bank installed prepared) planWork)
    (allowed : ready (peek (bank installed prepared)) = true)
    (shell : (BandShellBulkRoundCm.cascade source bulkEntry).Exec prepared final shellCoins shellWork) :
    (raw knobs plan source bulkEntry).Exec (bank initial scratch) (bank installed final)
      (setupCoins ++ shellCoins) (work setupWork planWork shellWork) := by
  have a := setupLink.drawRun setup (m := bank initial scratch) (s := bank installed scratch)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have b := shellLink.drawRun shell (m := bank installed prepared) (s := bank installed final)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have entered := Draw.Block.choose_yes (D := skipShell) allowed b
  simpa only [raw, work, List.nil_append] using a.seq (built.draw.seq entered)

theorem assembled_rejected {knobs : Knobs} {plan : Block Tape} {source : Draw.Block Pair.Port}
    {bulkEntry : T} {initial installed : Store FreshSetupEntryCm.Tape Cell}
    {scratch checked : Store Pair.Port Cell}
    {coins : List Bool} {setupWork planWork : ℕ}
    (setup : (FreshSetupEntryCm.full knobs).Exec initial installed coins setupWork)
    (built : plan.Exec (bank installed scratch) (bank installed checked) planWork)
    (declined : ready (peek (bank installed checked)) = false) :
    (raw knobs plan source bulkEntry).Exec (bank initial scratch) (bank installed checked)
      coins (work setupWork planWork 1) := by
  have a := setupLink.drawRun setup (m := bank initial scratch) (s := bank installed scratch)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have idle : skipShell.Exec (bank installed checked) (bank installed checked) [] 1 := by
    apply Block.Exec.draw
    apply Order.Control.exec
    intro i
    rfl
  have stay := Draw.Block.choose_no
    (P := shellLink.drawSub (BandShellBulkRoundCm.cascade source bulkEntry)) declined idle
  simpa only [raw, work, List.append_nil] using a.seq (built.draw.seq stay)

section Clock

variable {I : Type} [Fintype I]

abbrev ClockTape (P : Draw.Block I) := CensoredDrawCm.Tape (I ⊕ P.Aux)

private def identity (J : Type) : Link J J where
  toSlot := some
  fromSlot := some
  forward := by intro i j same; cases same; rfl
  backward := by intro i j same; cases same; rfl

def timed (P : Draw.Block I) : Draw.Block (ClockTape P) :=
  (identity (ClockTape P)).drawCall (CensoredDrawCm.rule P.rule P.done) (some P.start) none
    (CensoredDrawCm.stopped P.rule P.done)

@[expose] def initialClock (P : Draw.Block I) (fuel : ℕ) (m : Store I Cell) : Store (ClockTape P) Cell :=
  CensoredDrawCm.store fuel none (Block.fill P.Aux m)

@[expose] def seen (P : Draw.Block I) (fuel : ℕ) (m : Store I Cell) (w : Stream) :=
  CensoredDrawCm.observe P.rule P.done fuel P.start (Block.fill P.Aux m) w

@[expose] def observedClock (P : Draw.Block I) (fuel : ℕ) (m : Store I Cell) (w : Stream) :
    Store (ClockTape P) Cell :=
  let obs := seen P fuel m w
  CensoredDrawCm.store obs.remaining (some (decide (obs.control = P.done))) obs.tapes

/-- The timed controller observes the actual reached or censored state
on every stream. Its outer work includes the last status stamp. -/
theorem timed_exec (P : Draw.Block I) (fuel : ℕ) (m : Store I Cell) (w : Stream) :
    (timed P).Exec (initialClock P fuel m) (observedClock P fuel m w)
      (seen P fuel m w).coins (fuel + 1) ∧
    Draw.Covers w 0 (seen P fuel m w).coins := by
  have steps := CensoredDrawCm.observe_run P.rule P.done fuel P.start (Block.fill P.Aux m) w
  refine ⟨(identity _).drawInvoke (CensoredDrawCm.stopped P.rule P.done) steps
    (m := initialClock P fuel m) (s := observedClock P fuel m w) (fun _ => rfl) (fun _ => rfl)
    (by intro i h; cases h), CensoredDrawCm.observe_covers _ _ _ _ _ _⟩

theorem timed_reached {P : Draw.Block I} {m s : Store I Cell} {fuel work : ℕ}
    {coins : List Bool} (run : P.Exec m s coins work) (room : work ≤ fuel)
    (w : Stream) (covered : Draw.Covers w 0 coins) :
    ∃ residual, seen P fuel m w = ⟨P.done, Block.fill P.Aux s, residual, coins⟩ ∧
      (timed P).Exec (initialClock P fuel m)
        (CensoredDrawCm.store residual (some true) (Block.fill P.Aux s)) coins (fuel + 1) := by
  obtain ⟨residual, exactRun⟩ := ReachedCensoredExecCm.reached P.stopped run room w covered
  have paid := (timed_exec P fuel m w).1
  change seen P fuel m w = _ at exactRun
  unfold observedClock at paid
  rw [exactRun] at paid
  refine ⟨residual, exactRun, ?_⟩
  simpa only [decide_eq_true (show P.done = P.done from rfl), decide_true] using paid

end Clock

def timeoutPhase (knobs : Knobs) (plan : Block Tape) (source : Draw.Block Pair.Port)
    (bulkEntry : T) (fuel : ℕ) (m : Store Tape Cell) (w : Stream) : Option Phase :=
  let P := raw knobs plan source bulkEntry
  let observed := seen P fuel m w
  if observed.control = P.done then none
  else some (active knobs plan source bulkEntry observed.control)

theorem timeout_is_reached (knobs : Knobs) (plan : Block Tape)
    (source : Draw.Block Pair.Port) (bulkEntry : T) (fuel : ℕ) (m : Store Tape Cell) (w : Stream)
    {phase : Phase} (timedOut : timeoutPhase knobs plan source bulkEntry fuel m w = some phase) :
    let P := raw knobs plan source bulkEntry
    let obs := seen P fuel m w
    (observedClock P fuel m w) (some none) = [.bit false] ∧
      active knobs plan source bulkEntry obs.control = phase := by
  intro P obs
  have same : timeoutPhase knobs plan source bulkEntry fuel m w =
      (if obs.control = P.done then none else some (active knobs plan source bulkEntry obs.control)) := rfl
  rw [same] at timedOut
  by_cases h : obs.control = P.done
  · simp [h] at timedOut
  · have atPhase : active knobs plan source bulkEntry obs.control = phase := by
      simpa only [ite_eq_right h, Option.some.injEq] using timedOut
    exact ⟨by simp [observedClock, CensoredDrawCm.store, obs, h], atPhase⟩

/-- A reached setup/source-shell receipt composes under the actual
Coppersmith countdown. The caller must pay the measured raw sum and
certify the shell prefix against the suffix left by setup. -/
theorem coppersmith_reached {knobs : Knobs} {plan : Block Tape} {source : Draw.Block Pair.Port}
    {bulkEntry : T} {N k : ℕ} {initial installed : Store FreshSetupEntryCm.Tape Cell}
    {scratch prepared final : Store Pair.Port Cell}
    {setupCoins shellCoins : List Bool} {setupWork planWork shellWork : ℕ}
    (setup : (FreshSetupEntryCm.full knobs).Exec initial installed setupCoins setupWork)
    (built : plan.Exec (bank installed scratch) (bank installed prepared) planWork)
    (allowed : ready (peek (bank installed prepared)) = true)
    (shell : (BandShellBulkRoundCm.cascade source bulkEntry).Exec prepared final shellCoins shellWork)
    (room : work setupWork planWork shellWork ≤ BitYCutoffCm.f k N)
    (w : Stream) (first : Draw.Covers w 0 setupCoins)
    (later : Draw.Covers (Fair.drop setupCoins.length w) 0 shellCoins) :
    let P := raw knobs plan source bulkEntry
    let fuel := BitYCutoffCm.f k N
    ∃ residual, timeoutPhase knobs plan source bulkEntry fuel (bank initial scratch) w = none ∧
      (timed P).Exec (initialClock P fuel (bank initial scratch))
        (CensoredDrawCm.store residual (some true) (Block.fill P.Aux (bank installed final)))
        (setupCoins ++ shellCoins) (fuel + 1) := by
  intro P fuel
  have exactCoins : Draw.Covers w 0 (setupCoins ++ shellCoins) := by
    apply Draw.covers_append.mpr
    refine ⟨first, ?_⟩
    simpa only [Nat.add_zero, Nat.zero_add] using
      (Fair.covers_drop setupCoins.length 0 w shellCoins).mp later
  obtain ⟨residual, seenRun, actual⟩ := timed_reached (P := P)
    (assembled setup built allowed shell) room w exactCoins
  refine ⟨residual, ?_, actual⟩
  have done : (seen P fuel (bank initial scratch) w).control = P.done :=
    congrArg CensoredDrawCm.Observation.control seenRun
  exact ite_eq_left done

/-- The original Compact binary budget port is retained by the timer. -/
@[expose] def cutoffPort : Tape := .inl (.inl (.inl .f))

private def retainedCutoff (P : Draw.Block Tape) : ClockTape P :=
  some (some (.inl cutoffPort))

private noncomputable def expandLink (P : Draw.Block Tape) : Link Bool (ClockTape P) := by
  classical
  exact {
    toSlot := fun b => some (if b then none else retainedCutoff P)
    fromSlot := fun x => if x = none then some true else if x = retainedCutoff P then some false else none
    forward := by intro i x h; cases i <;> cases h <;> simp [retainedCutoff]
    backward := by intro x i h; split_ifs at h <;> cases h <;> simp_all [retainedCutoff]
  }

noncomputable def arm (P : Draw.Block Tape) := (expandLink P).subcall Expand.block

theorem arm_exec (P : Draw.Block Tape) (fuel : ℕ) (m : Store Tape Cell)
    (packed : m cutoffPort = Compact.bin fuel) :
    (arm P).Exec (initialClock P 0 m) (initialClock P fuel m)
      (Expand.price fuel.size fuel) := by
  have expand := Expand.exec (Nat.lt_size_self fuel)
  exact (expandLink P).subrun expand (m := initialClock P 0 m) (s := initialClock P fuel m)
    (by
      intro i
      cases i
      · exact packed.symm
      · rfl)
    (by
      intro i
      cases i
      · exact packed.symm
      · rfl)
    (by
      intro i h
      cases i with
      | none => simp [expandLink] at h
      | some j => cases j <;> rfl)

noncomputable def armed (P : Draw.Block Tape) := (arm P).draw.seq (timed P)

theorem armed_exec (P : Draw.Block Tape) (m : Store Tape Cell) (fuel : ℕ)
    (packed : m cutoffPort = Compact.bin fuel) (w : Stream) :
    (armed P).Exec (initialClock P 0 m) (observedClock P fuel m w)
      (seen P fuel m w).coins (Expand.price fuel.size fuel + 1 + (fuel + 1)) ∧
    Draw.Covers w 0 (seen P fuel m w).coins := by
  have clock := timed_exec P fuel m w
  refine ⟨?_, clock.2⟩
  simpa only [armed, List.nil_append] using (arm_exec P fuel m packed).draw.seq clock.1

theorem timeout_measurable (knobs : Knobs) (plan : Block Tape)
    (source : Draw.Block Pair.Port) (bulkEntry : T) (fuel : ℕ) (m : Store Tape Cell) (phase : Phase) :
    MeasurableSet {w | timeoutPhase knobs plan source bulkEntry fuel m w = some phase} := by
  apply Fair.Determined.measurable (q := fuel)
  intro w v agrees tagged
  let P := raw knobs plan source bulkEntry
  have exactState : seen P fuel m w = seen P fuel m v := BoundedPhaseLawCm.observe_agrees
    P.rule P.done fuel P.start (Block.fill P.Aux m) w v agrees
  have same : timeoutPhase knobs plan source bulkEntry fuel m w =
      timeoutPhase knobs plan source bulkEntry fuel m v :=
    congrArg (fun observed : CensoredDrawCm.Observation (Tape ⊕ P.Aux) P.PC =>
      if observed.control = P.done then (none : Option Phase)
      else some (active knobs plan source bulkEntry observed.control)) exactState
  change timeoutPhase knobs plan source bulkEntry fuel m w = some phase at tagged
  exact same.symm.trans tagged

/-- Charge binary-budget expansion before the measured timeout run. -/
theorem armed_reached {P : Draw.Block Tape} {m out : Store Tape Cell} {fuel work : ℕ}
    {coins : List Bool} (packed : m cutoffPort = Compact.bin fuel)
    (run : P.Exec m out coins work) (fits : work ≤ fuel) (w : Stream)
    (cover : Draw.Covers w 0 coins) :
    ∃ residual,
      (armed P).Exec (initialClock P 0 m)
        (CensoredDrawCm.store residual (some true) (Block.fill P.Aux out)) coins
        (Expand.price fuel.size fuel + 1 + (fuel + 1)) := by
  obtain ⟨residual, _, bounded⟩ := timed_reached run fits w cover
  exact ⟨residual, by simpa only [armed, List.nil_append] using (arm_exec P fuel m packed).draw.seq bounded⟩

theorem compact_cutoff (N k : ℕ) (setup : Store FreshSetupPhaseCm.Tape Cell)
    (middle count : List Cell) (scratch : Store Pair.Port Cell) :
    bank (FreshSetupEntryCm.bank (BoundedBatchCm.input N k) setup middle count)
      scratch cutoffPort = Compact.bin (BitYCutoffCm.f k N) := by rfl

end TimedCompactShellCm

#print axioms TimedCompactShellCm.assembled
#print axioms TimedCompactShellCm.timeout_is_reached
#print axioms TimedCompactShellCm.coppersmith_reached
#print axioms TimedCompactShellCm.assembled_rejected
#print axioms TimedCompactShellCm.armed_reached
#print axioms TimedCompactShellCm.armed_exec
#print axioms TimedCompactShellCm.timeout_measurable
