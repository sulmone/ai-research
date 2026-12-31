/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PlannedCompactSetupCm
public import SetupFromGeometryCm
public import ScheduledNativeClockCm
public import Batteries.Tactic.OpenPrivate
import all PlannedCompactSetupCm

@[expose] public section

/-! Run the existing planned setup on the original index and the
generated cutoff. The decoder and setup blocks are unchanged. -/
noncomputable section
namespace ScheduledCompactSetupCm

open BitTape BitXCode
open FreshSetupEntryCm (bank blank prepared)
open PlannedCompactSetupCm (Tape index store)
open ProbePlanNumbersCm (Query)
open BitYBaseCalls (Coefficients)
open private entry probes setup from PlannedCompactSetupCm

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 5000000

def begin (q : Query) (padding : ℕ) : Store Tape Cell :=
  store (bank (ScheduledNativeClockCm.source q.N (index q padding)) (blank [] 0) [] []) [] (fun _=>[])

set_option linter.constructorNameAsVariable false in
theorem exec (q : Query) (padding : ℕ)
    (resume : ∀ built, Coefficients q.N (ProbePlanNumbersCm.degree q) built →
      ∃ final coins paid,
        FreshSetupPhaseCm.block.Exec (prepared (ProbePlanNumbersCm.geometry q)
          (ProbePlanNumbersCm.probeWidth q) (FixedCompactProbeBudgetCm.fuel q.N) built) final coins paid) :
    ∃ final coins work, PlannedCompactSetupCm.block.Exec (begin q padding)
      (store final (ProbeSourceMountCm.saved q) (ProbeSourceMountCm.finish q)) coins work := by
  let k := index q padding
  let j := ScheduledNativeClockCm.packedIndex k q.N
  let f := ScheduledNativeClockCm.cutoff k q.N
  let A := ProbePlanNumbersCm.probeWidth q
  let horizon := FixedCompactProbeBudgetCm.fuel q.N
  let n := ProbePlanNumbersCm.degree q
  let g := ProbePlanNumbersCm.geometry q
  let h := Stage3NumericMountCm.height g
  let fields := Stage3NumericMountCm.fields g
  let prep := ProbeBookEntryCm.inputPrefix q.N n A
  let publicState := FreshSetupBootCm.configured q.N j f (Stage3NumericMountCm.plan g)
  let p := ProbeSourceMountCm.saved q
  let emptyTape : Store ProbeSourceMountCm.Port Cell := fun _ => []
  let decoded := store (bank publicState (blank [] 0) [] []) p emptyTape
  let mounted := store (bank publicState (blank prep horizon) [] []) p (ProbeSourceMountCm.finish q)
  obtain ⟨_, first⟩ := EnumeratedFreshNumericCm.exec q.N q.positive q.knobs (ProbePlanNumbersCm.rest q)
    padding f f
  have installed := entry.subrun first (m := begin q padding) (s := decoded)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
    (by
      rintro (((_ | (_ | b)) | extra) | (_ | dst)) off
      · cases off
      · rfl
      · cases b with
        | none => rfl
        | some b => cases b <;> rfl
      · cases extra <;> rfl
      · cases off
      · cases dst <;> rfl)
  obtain ⟨_, numbers⟩ := ProbeSourceMountCm.exec q
  have ready := probes.subrun numbers (m := decoded) (s := mounted)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (((c | (a | (_ | b))) | extra) | (u | dst)) off
      · cases c <;> rfl
      · rfl
      · rfl
      · cases b <;> cases off
      · cases extra <;> rfl
      · cases u; cases off
      · cases dst <;> first | rfl | cases off)
  obtain ⟨final,coins,_,actual⟩ := SetupFromGeometryCm.full_exec q.N j f n h fields A horizon resume
  have sequel := setup.drawRun actual
    (m := mounted) (s := store final p (ProbeSourceMountCm.finish q))
    (fun _ => rfl) (fun _ => rfl)
    (by rintro (_ | (_ | dst)) off; cases off; rfl; cases dst <;> rfl)
  exact ⟨final,coins,_,by simpa only [PlannedCompactSetupCm.block,List.nil_append] using
    (installed.seq ready).draw.seq sequel⟩

end ScheduledCompactSetupCm

#print axioms ScheduledCompactSetupCm.exec
