/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EnumeratedFreshNumericCm
public import InstalledSetupCopyCm
public import RunBandPlanCm
import all InstalledSetupCopyCm
import all EnumeratedFreshNumericCm
import all RunBandPlanCm

public section

/-! Identify the live installed setup inside the band machine. The
shared numerical plan has its own resident tape. -/
noncomputable section
namespace RuntimeSetupPortsCm

open BitTape
open CorrectedPrivateSurveyCm (Public)

set_option maxHeartbeats 3800000
set_option maxRecDepth 34000

abbrev Setup := FreshSetupEntryCm.Tape
abbrev Band := RunBandPlanCm.Port
abbrev Target := CorrectedBandTargetQueueCm.Port
abbrev Port := Band ⊕ Unit

@[expose] def bank (band : Store Band Cell) (saved : List Cell) : Store Port Cell := Sum.elim band (fun _ => saved)

private def inTarget (i : Setup) : Target := .inl (.inl (.inl (.inl i)))

private def fromTarget : Target → Option Setup
  | .inl (.inl (.inl (.inl i))) => some i
  | _ => none

private theorem target_back {p : Target} {i : Setup} (h : fromTarget p = some i) :
    inTarget i = p := by
  unfold fromTarget at h
  split at h <;> cases h
  rfl

def active (i : Setup) : Band := .inl (.inl (.inr (.inl (.inr (.inl (inTarget i))))))

def prior (i : Setup) : Band := .inl (.inl (.inl (inTarget i)))

def fromActive : Band → Option Setup
  | .inl (.inl (.inr (.inl (.inr (.inl p))))) => fromTarget p
  | _ => none

def fromPrior : Band → Option Setup
  | .inl (.inl (.inl p)) => fromTarget p
  | _ => none

private theorem active_back {p : Band} {i : Setup} (h : fromActive p = some i) : active i = p := by
  unfold fromActive at h
  split at h
  · rw [← target_back h]
    rfl
  · cases h

private theorem prior_back {p : Band} {i : Setup} (h : fromPrior p = some i) : prior i = p := by
  unfold fromPrior at h
  split at h
  · rw [← target_back h]
    rfl
  · cases h

private def fromCompact : Setup → Option Compact.Stack
  | .inl (.inl i) => some i
  | _ => none

private theorem compact_back {p : Setup} {i : Compact.Stack} (h : fromCompact p = some i) :
    Sum.inl (Sum.inl i) = p := by
  unfold fromCompact at h
  split at h <;> cases h
  rfl

def numericLink : Link EnumeratedFreshNumericCm.Tape Port where
  toSlot
    | .inl i => some (.inl (active (.inl (.inl i))))
    | .inr () => some (.inr ())
  fromSlot
    | .inl i => (fromActive i).bind fun s => (fromCompact s).map Sum.inl
    | .inr () => some (.inr ())
  forward := by rintro (_ | u) j h; cases h; rfl; cases u; cases h; rfl
  backward := by
    rintro (p | u) i h
    · cases a : fromActive p with
      | none => simp [a] at h
      | some t =>
        cases b : fromCompact t with
        | none => simp [a, b] at h
        | some l =>
          simp only [a, Option.bind_some, b, Option.map_some, Option.some.injEq] at h
          subst i
          rw [← active_back a, ← compact_back b]
    · cases u
      cases h
      rfl

def setupLink : Link Setup Port where
  toSlot i := some (.inl (active i))
  fromSlot | .inl p => fromActive p | .inr () => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (p | u) i h
    · exact congrArg (fun x => some (Sum.inl x : Port)) (active_back h)
    · cases u; cases h

def copyLink : Link InstalledSetupCopyCm.Port Port where
  toSlot | .inl i => some (.inl (active i)) | .inr i => some (.inl (prior i))
  fromSlot
    | .inl p =>
      match fromActive p with
      | some i => some (.inl i)
      | none => (fromPrior p).map Sum.inr
    | .inr () => none
  forward := by rintro (_ | _) j h <;> cases h <;> rfl
  backward := by
    rintro (p | u) i h
    · cases a : fromActive p with
      | some t =>
        simp only [a, Option.some.injEq] at h
        subst i
        exact congrArg (fun x => some (Sum.inl x : Port)) (active_back a)
      | none =>
        cases b : fromPrior p with
        | none => simp [a, b] at h
        | some t =>
          simp only [a, b, Option.map_some, Option.some.injEq] at h
          subst i
          exact congrArg (fun x => some (Sum.inl x : Port)) (prior_back b)
    · cases u; cases h

@[expose] def bandLink : Link Band Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

def waiting (carrier : Store AnchorBandBody.Tape Cell) (priorSetup activeSetup : Store Setup Cell)
    (is : List ℕ) (prior history provenance : List Cell) : Store Band Cell :=
  let priorState := CorrectedBandTargetQueueCm.input priorSetup is [] prior
  let nextState := BandDemandTargetMountCm.bank (BandLowerDependenciesCm.bank carrier [] [] [])
    (CorrectedBandTargetQueueCm.input activeSetup is [] []) [] [] []
  let storage := CorrectedLedgerNextBandCm.bank priorState nextState []
  RunBandPlanCm.bank (CorrectedRuntimeBandQueueCm.bank storage [] [] history provenance)
    RunBandPlanCm.emptyPair []

theorem active_unchanged (carrier : Store AnchorBandBody.Tape Cell)
    (priorSetup first second : Store Setup Cell) (is : List ℕ) (rows history provenance : List Cell)
    (p : Band) (h : fromActive p = none) :
    waiting carrier priorSetup first is rows history provenance p =
      waiting carrier priorSetup second is rows history provenance p := by
  rcases p with ((((k | ((c | ((p | t) | e)) | u)) | r)) | q)
  · rfl
  · rfl
  · rcases p with (((i | j) | a) | u)
    · cases h
    · cases j <;> rfl
    · cases a <;> rfl
    · cases u; rfl
  · cases t <;> rfl
  · cases e <;> rfl
  · cases u; rfl
  · cases r <;> rfl
  · rcases q with (p | u)
    · rfl
    · cases u; rfl

theorem prior_unchanged (carrier : Store AnchorBandBody.Tape Cell)
    (first second activeSetup : Store Setup Cell) (is : List ℕ) (rows history provenance : List Cell)
    (p : Band) (h : fromPrior p = none) :
    waiting carrier first activeSetup is rows history provenance p =
      waiting carrier second activeSetup is rows history provenance p := by
  rcases p with ((((k | q) | r)) | u)
  · rcases k with ((((i | j) | a) | u) | b)
    · cases h
    · cases j <;> rfl
    · cases a <;> rfl
    · cases u; rfl
    · cases b <;> rfl
  · rfl
  · cases r <;> rfl
  · rcases u with (p | e)
    · rfl
    · cases e; rfl

theorem active_and_saved (carrier : Store AnchorBandBody.Tape Cell)
    (priorSetup first second : Store Setup Cell) (is : List ℕ) (rows hist prov saved : List Cell)
    {coins : List Bool} {work : ℕ} {P : Draw.Block Setup}
    (ran : P.Exec first second coins work) :
    (setupLink.drawSub P).Exec
      (bank (waiting carrier priorSetup first is rows hist prov) saved)
      (bank (waiting carrier priorSetup second is rows hist prov) saved) coins work :=
  setupLink.drawRun ran (fun _ => rfl) (fun _ => rfl) (by
    rintro (p | u) h
    · exact active_unchanged carrier priorSetup first second is rows hist prov p h
    · cases u; rfl)

theorem mirrored (carrier : Store AnchorBandBody.Tape Cell) (s : Store Setup Cell)
    (is : List ℕ) (rows hist prov saved : List Cell) :
    (copyLink.subcall InstalledSetupCopyCm.block).Exec
      (bank (waiting carrier (fun _ => []) s is rows hist prov) saved)
      (bank (RunBandPlanCm.bank (CorrectedRuntimeBandQueueCm.input carrier s is [] rows hist prov)
        RunBandPlanCm.emptyPair []) saved) (InstalledSetupCopyCm.fee s) := by
  let before := waiting carrier (fun _ => []) s is rows hist prov
  let after := waiting carrier s s is rows hist prov
  have run := copyLink.subrun (InstalledSetupCopyCm.run s) (m := bank before saved) (s := bank after saved)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl) (by
      rintro (p | u) h
      · apply prior_unchanged
        cases a : fromActive p with
        | some t => simp [copyLink, a] at h
        | none =>
          cases b : fromPrior p with
          | none => rfl
          | some t => simp [copyLink, a, b] at h
      · cases u; rfl)
  exact run

theorem numerical (carrier : Store AnchorBandBody.Tape Cell)
    (first second : Store Compact.Stack Cell) (localState : Store FreshSetupPhaseCm.Tape Cell)
    (middle count : List Cell) (is : List ℕ) (rows hist prov saved : List Cell) {work : ℕ}
    (ran : EnumeratedFreshNumericCm.block.Exec (EnumeratedFreshNumericCm.bank first [])
      (EnumeratedFreshNumericCm.bank second saved) work) :
    (numericLink.subcall EnumeratedFreshNumericCm.block).Exec
      (bank (waiting carrier (fun _ => []) (FreshSetupEntryCm.bank first localState middle count)
        is rows hist prov) [])
      (bank (waiting carrier (fun _ => []) (FreshSetupEntryCm.bank second localState middle count)
        is rows hist prov) saved) work := by
  apply numericLink.subrun ran
  · rintro (_ | u)
    · rfl
    · cases u; rfl
  · rintro (_ | u)
    · rfl
    · cases u; rfl
  · rintro (p | u) h
    · cases a : fromActive p with
      | none => exact active_unchanged carrier _ _ _ is rows hist prov p a
      | some i =>
        rw [← active_back a]
        rcases i with ((p | q) | b)
        · simp [numericLink, a, fromCompact] at h
        · rfl
        · cases b <;> rfl
    · cases u; cases h

end RuntimeSetupPortsCm

#print axioms RuntimeSetupPortsCm.active_and_saved
#print axioms RuntimeSetupPortsCm.mirrored
