/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalNativeFieldFamilyCm
public import CofinalPostNarrowProbeBooksCm

public section

/-! Compile each field family on copies of its reached setup header
and archive. The native descriptor stays in the designated work bank. -/
noncomputable section
namespace CofinalLiveFieldFamilyCm

open BitTape BitXCode
open ExpandedRadixRecoveryCm (injection)
open CofinalWinningDriverCm (Tape)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)
open CompactSourcePlanCm (headerPort archivePort)
open TreeIO (tape)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 175000

abbrev Setup := FreshSetupEntryCm.Tape
abbrev Family := CompactSourcePlanCm.Tape
abbrev Port := Tape ⊕ Family
local instance : DecidableEq Port := Classical.decEq _
local instance : DecidableEq Setup := Classical.decEq _

inductive Kind where | main | wide | narrow
  deriving DecidableEq
@[expose] instance : Fintype Kind := ⟨{.main, .wide, .narrow}, by intro k; cases k <;> simp⟩

@[expose] def source : Kind → Setup → Tape
  | .main, p => CofinalWinningDriverCm.mainPort (.inl (.inl (CofinalMainResidentReadCm.corePort p)))
  | .wide, p => CofinalWidePortsMountCm.sourceAt (CofinalFreshAuxCm.port (.inl p))
  | .narrow, p => CofinalHistoryResidentMountCm.source p

@[expose] def bank (m : Store Tape Cell) (localState : Store Family Cell) : Store Port Cell := Sum.elim m localState

@[expose] def setup (m : Store Tape Cell) (k : Kind) : Store Setup Cell := fun p =>
  if p = headerPort then m (source k headerPort) else if p = archivePort then m (source k archivePort) else []

@[expose] def entry (m : Store Tape Cell) (k : Kind) := CompactSourcePlanCm.bank (setup m k) [] [] [] []

@[expose] def descriptor : Family := .inr .x

@[expose] def copyHeader (k : Kind) := Block.copy (.inl (source k headerPort) : Port) (.inr (.inl headerPort)) (by nofun)
@[expose] def copyArchive (k : Kind) := Block.copy (.inl (source k archivePort) : Port) (.inr (.inl archivePort)) (by nofun)
private def mount := injection (J := Port) Sum.inr (fun _ _ h => Sum.inr.inj h)

def block (k : Kind) := ((copyHeader k).seq (copyArchive k)).seq (mount.subcall CofinalNativeFieldFamilyCm.block)

private theorem apart : headerPort ≠ archivePort := by nofun

theorem copied (m : Store Tape Cell) (k : Kind) :
    ((copyHeader k).seq (copyArchive k)).Exec (Block.fill Family m) (bank m (entry m k))
      ((3 * (m (source k headerPort)).length + 4) + 1 + (3 * (m (source k archivePort)).length + 4)) := by
  let h : Store Setup Cell := fun p => if p = headerPort then m (source k headerPort) else []
  let staged := bank m (CompactSourcePlanCm.bank h [] [] [] [])
  have a : (copyHeader k).Exec (Block.fill Family m) staged (3 * (m (source k headerPort)).length + 4) :=
    Block.copy_exec _ _ _ rfl rfl (ite_eq_left rfl) (by
      rintro (_ | (p | q)) off
      · rfl
      · exact (ite_eq_right (fun eq => off (congrArg (fun t : Setup => (.inr (.inl t) : Port)) eq))).symm
      · cases q <;> rfl)
  have b : (copyArchive k).Exec staged (bank m (entry m k)) (3 * (m (source k archivePort)).length + 4) :=
    Block.copy_exec _ _ _ rfl (ite_eq_right apart.symm)
      ((ite_eq_right apart.symm).trans (ite_eq_left rfl)) (by
      rintro (_ | (p | _)) off
      · rfl
      · have away : p ≠ archivePort := fun eq => off (congrArg (fun t : Setup => (.inr (.inl t) : Port)) eq)
        by_cases atHead : p = headerPort <;> simp [entry, setup, staged, h, bank, CompactSourcePlanCm.bank, away, atHead]
      · rfl)
  exact a.seq b

theorem reached_sigma {N n : ℕ} (m : Store Tape Cell) (k : Kind) (σ Q r cap : ℕ) (seed : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (typed : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (length : rows.length ≤ cap)
    (archive : m (source k archivePort) = FieldArchiveDecodeCm.archive (rows.map fun y => T.pair y .nil))
    (header : m (source k headerPort) = tape (RetimedMainNoiseResidentCm.header σ N n Q r seed)) :
    ∃ payload work, RL (BitYSetup.PricedRow n (BitYProbeCount.access (n + 3) + 20))
      (AcceptedFieldArchiveCm.accepted outs) payload ∧
      let done := CompactSourcePlanCm.bank (setup m k)
        (tape (ResidentAcceptedFamilyCm.output N n payload seed)) [] [] [.bit true]
      (block k).Exec (Block.fill Family m) (bank m done) work := by
  have archiveRead : setup m k archivePort = FieldArchiveDecodeCm.archive (rows.map fun y => T.pair y .nil) :=
    ((ite_eq_right apart.symm).trans (ite_eq_left rfl)).trans archive
  have headerRead : setup m k headerPort = tape (RetimedMainNoiseResidentCm.header σ N n Q r seed) :=
    (ite_eq_left rfl).trans header
  obtain ⟨payload, _, valid, ran⟩ := CofinalNativeFieldFamilyCm.reached_sigma (setup m k) σ Q r cap seed typed length archiveRead headerRead
  let done := CompactSourcePlanCm.bank (setup m k)
    (tape (ResidentAcceptedFamilyCm.output N n payload seed)) [] [] [.bit true]
  have compiled := mount.subrun ran (m := bank m (entry m k)) (s := bank m done)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | i) off
      · rfl
      · cases (off.symm.trans (mount.forward i (.inr i) rfl)))
  exact ⟨payload, _, valid, (copied m k).seq compiled⟩

theorem reached {N n : ℕ} (m : Store Tape Cell) (k : Kind) (Q r cap : ℕ) (seed : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (typed : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (length : rows.length ≤ cap)
    (archive : m (source k archivePort) = FieldArchiveDecodeCm.archive (rows.map fun y => T.pair y .nil))
    (header : m (source k headerPort) = tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed)) :
    ∃ payload work, RL (BitYSetup.PricedRow n (BitYProbeCount.access (n + 3) + 20))
      (AcceptedFieldArchiveCm.accepted outs) payload ∧
      let done := CompactSourcePlanCm.bank (setup m k)
        (tape (ResidentAcceptedFamilyCm.output N n payload seed)) [] [] [.bit true]
      (block k).Exec (Block.fill Family m) (bank m done) work :=
  reached_sigma m k (SharedRootDrawCm.noise N) Q r cap seed typed length archive header

end CofinalLiveFieldFamilyCm

#print axioms CofinalLiveFieldFamilyCm.reached_sigma
#print axioms CofinalLiveFieldFamilyCm.reached
