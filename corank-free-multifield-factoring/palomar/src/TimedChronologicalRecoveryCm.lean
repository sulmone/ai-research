/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ChronologicalRecoveryCm
public import TimedCompactShellCm
public import BoundedPhaseLawCm
import all ChronologicalRecoveryCm

public section

/-! Charge sparse and reconstruction failures at their reached
physical phase, including expiry before the final Compact return. -/
noncomputable section
namespace TimedChronologicalRecoveryCm

open BitTape BatchStageTraceCm MeasureTheory

abbrev Tape := ChronologicalRecoveryCm.Tape

def active : ChronologicalRecoveryCm.block.PC → Phase
  | .inl _ => .sparse
  | .inr _ => .reconstruction

@[expose] def status : Tape := .inl (.inr (.inl (.inl (.inl CorrectedPrefixSolveCm.status))))
@[expose] def factor : Tape := .inl (.inl .flag)

@[expose] def failure (t : ℕ) (m : Store Tape Cell) (w : Stream) : Option Phase :=
  let r := TimedCompactShellCm.seen ChronologicalRecoveryCm.block t m w
  if r.control = ChronologicalRecoveryCm.block.done then
    if (r.tapes (.inl factor)).head? = some (.bit true) then none
    else if (r.tapes (.inl status)).head? = some (.bit true) then some .reconstruction else some .sparse
  else some (active r.control)

@[expose] def failed (t : ℕ) (m : Store Tape Cell) (p : Phase) : Set Stream :=
  {w | failure t m w = some p}

theorem determined (t : ℕ) (m : Store Tape Cell) (p : Phase) : Fair.Determined t (failed t m p) := by
  intro w v same h
  have observed := BoundedPhaseLawCm.observe_agrees ChronologicalRecoveryCm.block.rule
    ChronologicalRecoveryCm.block.done t ChronologicalRecoveryCm.block.start
    (Block.fill ChronologicalRecoveryCm.block.Aux m) w v same
  change TimedCompactShellCm.seen ChronologicalRecoveryCm.block t m w =
    TimedCompactShellCm.seen ChronologicalRecoveryCm.block t m v at observed
  simpa only [failed, Set.mem_ofPred_eq, failure, ← observed] using h

theorem measurable_failure (t : ℕ) (m : Store Tape Cell) (p : Phase) :
    MeasurableSet (failed t m p) := (determined t m p).measurable

theorem reached {t work : ℕ} {m output : Store Tape Cell} {coins : List Bool}
    (run : ChronologicalRecoveryCm.block.Exec m output coins work) (room : work ≤ t)
    (w : Stream) (cover : Draw.Covers w 0 coins) :
    failure t m w =
      (if (output factor).head? = some (.bit true) then none
        else if (output status).head? = some (.bit true) then some .reconstruction else some .sparse) := by
  obtain ⟨left, observed, _⟩ := TimedCompactShellCm.timed_reached run room w cover
  unfold failure
  rw [observed]
  simp [Block.fill]
  rfl

theorem timeout {t : ℕ} {m : Store Tape Cell} {w : Stream}
    (stopped : (TimedCompactShellCm.seen ChronologicalRecoveryCm.block t m w).control ≠
      ChronologicalRecoveryCm.block.done) :
    failure t m w = some (active (TimedCompactShellCm.seen ChronologicalRecoveryCm.block t m w).control) := by
  exact ite_eq_right stopped

end TimedChronologicalRecoveryCm

#print axioms TimedChronologicalRecoveryCm.measurable_failure
#print axioms TimedChronologicalRecoveryCm.reached
#print axioms TimedChronologicalRecoveryCm.timeout
