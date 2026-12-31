/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AfterNumericSetupCm
public import ProbeSourceMountCm

public section

/-! Decode one scheduled plan, mount the actual probe request prefix
and horizon, then run the live compact setup on the original input. -/
noncomputable section
namespace PlannedCompactSetupCm

open BitTape BitXCode
open BitTape.Compact (source)
open FreshSetupEntryCm (bank blank prepared)
open ProbePlanNumbersCm (Query)
open BitYBaseCalls (Coefficients)

set_option maxRecDepth 38000
set_option maxHeartbeats 5300000

abbrev Core := FreshSetupEntryCm.Tape
abbrev Tape := Core ⊕ (Unit ⊕ ProbeSourceMountCm.Port)

@[expose] def probeHeader : Core := .inl (.inr (.inr (some false)))
@[expose] def probeClock : Core := .inl (.inr (.inr (some true)))
@[expose] def geometryTape : Core := .inl (.inl .d)

@[expose] def store (m : Store Core Cell) (plan : List Cell) (scratch : Store ProbeSourceMountCm.Port Cell) :
    Store Tape Cell
  | .inl i => m i
  | .inr (.inl ()) => plan
  | .inr (.inr .geometry) | .inr (.inr .plan) | .inr (.inr .prep) | .inr (.inr .clock) => []
  | .inr (.inr i) => scratch i

private def entry : Link EnumeratedFreshNumericCm.Tape Tape where
  toSlot | .inl i => some (.inl (.inl (.inl i))) | .inr () => some (.inr (.inl ()))
  fromSlot | .inl (.inl (.inl i)) => some (.inl i) | .inr (.inl ()) => some (.inr ()) | _ => none
  forward := by rintro (_ | _) j h <;> cases h <;> rfl
  backward := by rintro (((_ | _) | _) | (_ | _)) i h <;> cases h <;> rfl

private def setup : Link Core Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def probes : Link ProbeSourceMountCm.Port Tape where
  toSlot
    | .geometry => some (.inl geometryTape)
    | .plan => some (.inr (.inl ()))
    | .prep => some (.inl probeHeader)
    | .clock => some (.inl probeClock)
    | i => some (.inr (.inr i))
  fromSlot
    | .inl (.inl (.inl .d)) => some .geometry
    | .inl (.inl (.inr (.inr (some false)))) => some .prep
    | .inl (.inl (.inr (.inr (some true)))) => some .clock
    | .inr (.inl ()) => some .plan
    | .inr (.inr .geometry) | .inr (.inr .plan) | .inr (.inr .prep) | .inr (.inr .clock) => none
    | .inr (.inr i) => some i
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (((c | (a | (_ | b))) | extra) | (u | dst)) i h
    · cases c <;> cases h
      rfl
    · cases h
    · cases h
    · cases b <;> cases h <;> rfl
    · cases extra <;> cases h
    · cases u
      cases h
      rfl
    · cases dst <;> cases h <;> rfl

def block :=
  ((entry.subcall EnumeratedFreshNumericCm.block).seq (probes.subcall ProbeSourceMountCm.block)).draw.seq
    (setup.drawSub AfterNumericSetupCm.full)

@[expose] def schedulePlan (q : Query) := EnumeratedFreshNumericCm.plan q.knobs (ProbePlanNumbersCm.rest q)

@[expose] def index (q : Query) (padding : ℕ) := EnumeratedScheduleCm.index (schedulePlan q) padding

@[expose] def begin (q : Query) (padding : ℕ) :=
  let k := index q padding
  store (bank (source q.N (BitTapeClockCm.packedIndex k q.N) (BitYCutoffCm.f k q.N)) (blank [] 0) [] [])
    [] (fun _ => [])

set_option linter.constructorNameAsVariable false in
theorem exec (q : Query) (padding : ℕ)
    (resume : ∀ built, Coefficients q.N (ProbePlanNumbersCm.degree q) built →
      ∃ final coins paid,
        FreshSetupPhaseCm.block.Exec (prepared (ProbePlanNumbersCm.geometry q)
          (ProbePlanNumbersCm.probeWidth q) (FixedCompactProbeBudgetCm.fuel q.N) built) final coins paid) :
    ∃ final coins work, block.Exec (begin q padding)
      (store final (ProbeSourceMountCm.saved q) (ProbeSourceMountCm.finish q)) coins work := by
  let k := index q padding
  let j := BitTapeClockCm.packedIndex k q.N
  let f := BitYCutoffCm.f k q.N
  let A := ProbePlanNumbersCm.probeWidth q
  let horizon := FixedCompactProbeBudgetCm.fuel q.N
  let prep := ProbeBookEntryCm.inputPrefix q.N (ProbePlanNumbersCm.degree q) A
  let publicState := FreshSetupBootCm.configured q.N j f (Stage3NumericMountCm.plan (ProbePlanNumbersCm.geometry q))
  let p := ProbeSourceMountCm.saved q
  let emptyTape : Store ProbeSourceMountCm.Port Cell := fun _ => []
  let decoded := store (bank publicState (blank [] 0) [] []) p emptyTape
  let mounted := store (bank publicState (blank prep horizon) [] []) p (ProbeSourceMountCm.finish q)
  obtain ⟨_, first⟩ := EnumeratedFreshNumericCm.exec q.N q.positive q.knobs (ProbePlanNumbersCm.rest q)
    padding (BitYCutoffCm.f k q.N) f
  have installed := entry.subrun first (m := begin q padding) (s := decoded)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
    (by
      rintro (((_ | (_ | b)) | extra) | (_ | dst)) h
      · cases h
      · rfl
      · cases b with
        | none => rfl
        | some b => cases b <;> rfl
      · cases extra <;> rfl
      · cases h
      · cases dst <;> rfl)
  obtain ⟨_, numbers⟩ := ProbeSourceMountCm.exec q
  have ready := probes.subrun numbers (m := decoded) (s := mounted)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (((c | (a | (_ | b))) | extra) | (u | dst)) i
      · cases c <;> rfl
      · rfl
      · rfl
      · cases b <;> cases i
      · cases extra <;> rfl
      · cases u; cases i
      · cases dst <;> first | rfl | cases i)
  obtain ⟨final, coins, _, actual⟩ :=
    AfterNumericSetupCm.full_exec q.knobs q.N k q.positive A horizon resume
  have sequel := setup.drawRun actual
    (m := mounted) (s := store final p (ProbeSourceMountCm.finish q))
    (fun _ => rfl) (fun _ => rfl)
    (by rintro (_ | (_ | dst)) h; cases h; rfl; cases dst <;> rfl)
  exact ⟨final, coins, _, by simpa only [block, List.nil_append] using (installed.seq ready).draw.seq sequel⟩

end PlannedCompactSetupCm

#print axioms PlannedCompactSetupCm.exec
