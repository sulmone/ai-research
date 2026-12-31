/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PlannedCompactSetupCm
public import EnumeratedExactAuxNumericCm
public import ExactAuxProbeSourceMountCm
public import SetupFromGeometryCm
public import Batteries.Tactic.OpenPrivate
import all PlannedCompactSetupCm

public section

/-! The exact auxiliary degree and height drive the same live compact
archive, with the count and cutoff chosen independently by the plan. -/
noncomputable section
namespace ExactPlannedCompactSetupCm

open BitTape BitXCode
open FreshSetupEntryCm (bank blank)
open PlannedCompactSetupCm (Tape index begin store)
open ProbePlanNumbersCm (Query)
open BitYBaseCalls (Coefficients)
open private entry probes setup from PlannedCompactSetupCm

set_option maxRecDepth 38000
set_option maxHeartbeats 5600000

def block :=
  ((entry.subcall EnumeratedExactAuxNumericCm.block).seq (probes.subcall ExactAuxProbeSourceMountCm.block)).draw.seq
    (setup.drawSub SetupFromGeometryCm.full)

set_option linter.constructorNameAsVariable false in
theorem exec (q : Query) (padding : ℕ)
    (resume : ∀ built, Coefficients q.N (ExactProbePlanNumbersCm.degree q) built →
      ∃ final coins paid,
        FreshSetupPhaseCm.block.Exec
          (SetupFromGeometryCm.readyBank q.N (ExactProbePlanNumbersCm.degree q)
            (ExactAuxDegreeMountCm.height (ProbePlanNumbersCm.geometry q))
            (Stage3NumericMountCm.fields (ProbePlanNumbersCm.geometry q))
            (ProbePlanNumbersCm.cutoff q) (FixedCompactProbeBudgetCm.fuel q.N) built) final coins paid) :
    ∃ final coins work, block.Exec (begin q padding)
      (store final (ExactAuxProbeSourceMountCm.saved q) (ExactAuxProbeSourceMountCm.finish q)) coins work := by
  let k := index q padding
  let j := BitTapeClockCm.packedIndex k q.N
  let f := BitYCutoffCm.f k q.N
  let A := ProbePlanNumbersCm.cutoff q
  let horizon := FixedCompactProbeBudgetCm.fuel q.N
  let prep := ProbeBookEntryCm.inputPrefix q.N (ExactProbePlanNumbersCm.degree q) A
  let publicState := FreshSetupBootCm.configured q.N j f (ExactAuxDegreeMountCm.packet (ProbePlanNumbersCm.geometry q))
  let p := ExactAuxProbeSourceMountCm.saved q
  let emptyTape : Store ProbeSourceMountCm.Port Cell := fun _ => []
  let decoded := store (bank publicState (blank [] 0) [] []) p emptyTape
  let mounted := store (bank publicState (blank prep horizon) [] []) p (ExactAuxProbeSourceMountCm.finish q)
  obtain ⟨_, first⟩ := EnumeratedExactAuxNumericCm.exec q.N q.positive q.knobs (ProbePlanNumbersCm.rest q)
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
  obtain ⟨_, numbers⟩ := ExactAuxProbeSourceMountCm.exec q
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
    SetupFromGeometryCm.full_exec q.N j f (ExactProbePlanNumbersCm.degree q)
      (ExactAuxDegreeMountCm.height (ProbePlanNumbersCm.geometry q)) (Stage3NumericMountCm.fields (ProbePlanNumbersCm.geometry q))
      A horizon resume
  have sequel := setup.drawRun actual
    (m := mounted) (s := store final p (ExactAuxProbeSourceMountCm.finish q))
    (fun _ => rfl) (fun _ => rfl)
    (by rintro (_ | (_ | dst)) h; cases h; rfl; cases dst <;> rfl)
  exact ⟨final, coins, _, by simpa only [block, List.nil_append] using (installed.seq ready).draw.seq sequel⟩

end ExactPlannedCompactSetupCm

#print axioms ExactPlannedCompactSetupCm.exec
