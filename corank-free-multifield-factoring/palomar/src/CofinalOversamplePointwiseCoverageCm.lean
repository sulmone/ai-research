/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalProductionPrivateNonwinnerCm
public import CofinalOversampleCompletionCutCm

public section

/-! Exact reached phase observation for nonwinners of the oversampled
Wide-first production core on their own public word. -/
noncomputable section
namespace CofinalOversamplePointwiseCoverageCm

open BitTape FairStoppedSuffix FairStoppedSuffix.Reader
open BatchStageTraceCm (Phase)
open CofinalWinningDriverCm (Tape)
open CofinalWideFirstCompletionCutCm (Continued)
open CofinalOversampleCompletionCutCm (openingCut completed_stores)
open CofinalOversampleFailurePhasesCm (Deadline)
open CofinalWideFirstFailurePhasesCm (terminalPhase)
open CofinalPublicWinningTailCm (finish Full)
open DrawChainCutCm (read)
open KalaiClassLaw (Reduced)
open KalaiCompositeRow (Classes classEquiv)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens fixed_body)
open CofinalIdealWinningFloorCm (Seeded seedWins)
open CofinalGuardedIdealFloorCm (original priced)
open ReachedPrivatePlanAgreement (fixed)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenArray64 (visitRoom)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8800000
set_option synthInstance.maxSize 175000

structure Terminal (narrow trim : Draw.Block Tape) (start : Store Compact.Stack Cell)
    (privateOut : Store PlannedPrivateEntryCm.Tape Cell) (budget : ℕ) (bits : List Bool) where
  state : Store (Full (CofinalOversampledWideFirstCoreCm.checked narrow trim)) Cell
  used : List Bool
  unread : List Bool
  work : ℕ
  cut : bits = used ++ unread
  fits : work ≤ budget
  rawRun : Continued (CofinalOversampledWideFirstCoreCm.rawCut narrow trim start privateOut) state used work
  noFactor : state (.inl Compact.Stack.flag) ≠ [Cell.bit true]
  opened : Store (Tape ⊕ (CofinalOversampledWideFirstCoreCm.beforeSweep narrow trim).Aux) Cell
  final : Store (Tape ⊕ (CofinalOversampledWideFirstCoreCm.beforeSweep narrow trim).Aux) Cell
  openBits : List Bool
  resumedBits : List Bool
  epilogueBits : List Bool
  openWork : ℕ
  resumedWork : ℕ
  bodyWork : ℕ
  openingRun : Continued (openingCut start privateOut)
    (read (Block.left (B := (CofinalOversampledWideFirstCoreCm.rest narrow trim).Aux)) opened) openBits openWork
  resumedRun : Draw.Runs (CofinalOversampledWideFirstCoreCm.rest narrow trim).rule
    (CofinalOversampledWideFirstCoreCm.rest narrow trim).start
    (read (Block.right (A := CofinalOversampleNativeOpeningCm.scheduled.Aux)) opened)
    (CofinalOversampledWideFirstCoreCm.rest narrow trim).done
    (read (Block.right (A := CofinalOversampleNativeOpeningCm.scheduled.Aux)) final) resumedBits resumedWork
  bodyRun : Continued ((openingCut start privateOut).left (CofinalOversampledWideFirstCoreCm.rest narrow trim))
    final (openBits ++ resumedBits) bodyWork
  chronology : used = openBits ++ resumedBits ++ epilogueBits
  paid : openWork + 1 + resumedWork ≤ bodyWork ∧ bodyWork ≤ work

@[expose] def Terminal.phase {narrow trim : Draw.Block Tape} {start : Store Compact.Stack Cell}
    {privateOut : Store PlannedPrivateEntryCm.Tape Cell} {budget : ℕ} {bits : List Bool}
    (terminal : Terminal narrow trim start privateOut budget bits) : Option Phase :=
  terminalPhase (fun i => terminal.opened (.inl i)) (fun i => terminal.final (.inl i))

inductive PublicFailure (narrow trim : Draw.Block Tape) (start : Store Compact.Stack Cell)
    (privateOut : Store PlannedPrivateEntryCm.Tape Cell) (budget : ℕ) (bits : List Bool) : Phase → Prop
  | deadline {p : Phase}
      (run : Deadline narrow trim (CofinalOversampledWideFirstCoreCm.landing narrow trim start privateOut)
        budget bits p) :
      PublicFailure narrow trim start privateOut budget bits p
  | flagged {p : Phase} (terminal : Terminal narrow trim start privateOut budget bits)
      (seen : terminal.phase = some p) :
      PublicFailure narrow trim start privateOut budget bits p
  | unlabelled (terminal : Terminal narrow trim start privateOut budget bits)
      (seen : terminal.phase = none) :
      PublicFailure narrow trim start privateOut budget bits .reconstruction

theorem observed (narrow trim : Draw.Block Tape) (start : Store Compact.Stack Cell)
    (privateOut : Store PlannedPrivateEntryCm.Tape Cell) (budget : ℕ) {bits tail : List Bool}
    (lost : (finish (CofinalOversampledWideFirstCoreCm.checked narrow trim)
      (CofinalOversampledWideFirstCoreCm.landing narrow trim start privateOut) budget).read bits =
      some (false, tail)) :
    ∃ p, PublicFailure narrow trim start privateOut budget bits p := by
  have fate := CofinalProductionPublicNegativeClockCm.read_false _ _ budget lost
  cases fate with
  | censored q state used cut live ran =>
    exact ⟨CofinalOversampleFailurePhasesCm.active narrow trim q,
      .deadline ⟨q, state, used, tail, cut, live, ran, rfl⟩⟩
  | rejected state used work cut fits ran noFactor =>
    obtain ⟨opened, final, openBits, resumedBits, epilogueBits, a, b, c,
      openRun, resumeRun, bodyRun, chronology, paid, bound⟩ :=
      completed_stores narrow trim start privateOut ran
    let terminal : Terminal narrow trim start privateOut budget bits :=
      ⟨state, used, tail, work, cut, fits, ran, noFactor, opened, final, openBits, resumedBits, epilogueBits,
        a, c, b, openRun, resumeRun, bodyRun, chronology, paid, bound⟩
    cases h : terminal.phase with
    | none => exact ⟨.reconstruction, .unlabelled terminal h⟩
    | some p => exact ⟨p, .flagged terminal h⟩

theorem PublicFailure.read {narrow trim : Draw.Block Tape} {start : Store Compact.Stack Cell}
    {privateOut : Store PlannedPrivateEntryCm.Tape Cell} {budget : ℕ} {bits : List Bool} {phase : Phase}
    (failure : PublicFailure narrow trim start privateOut budget bits phase) :
    ∃ tail, (finish (CofinalOversampledWideFirstCoreCm.checked narrow trim)
      (CofinalOversampledWideFirstCoreCm.landing narrow trim start privateOut) budget).read bits =
      some (false, tail) := by
  cases failure with
  | deadline run =>
    obtain ⟨q, state, used, tail, cut, live, walk, _⟩ := run
    exact ⟨tail, CofinalProductionPublicNegativeClockCm.stop_false _ _ _
      (.censored q state used cut live walk)⟩
  | flagged terminal _ =>
    exact ⟨terminal.unread, CofinalProductionPublicNegativeClockCm.stop_false _ _ _
      (.rejected terminal.state terminal.used terminal.work terminal.cut terminal.fits
        terminal.rawRun terminal.noFactor)⟩
  | unlabelled terminal _ =>
    exact ⟨terminal.unread, CofinalProductionPublicNegativeClockCm.stop_false _ _ _
      (.rejected terminal.state terminal.used terminal.work terminal.cut terminal.fits
        terminal.rawRun terminal.noFactor)⟩

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

@[expose] def stagedFinish (narrow trim : Draw.Block Tape) (start : Store Compact.Stack Cell) (budget : ℕ)
    (privateOut : Reduced (u*v) → History → Store PlannedPrivateEntryCm.Tape Cell)
    (seed : Reduced (u*v)) (history : History) : Reader Bool :=
  finish (CofinalOversampledWideFirstCoreCm.checked narrow trim)
    (CofinalOversampledWideFirstCoreCm.landing narrow trim start (privateOut seed history)) budget

@[expose] def failed (narrow trim : Draw.Block Tape) (start : Store Compact.Stack Cell) (budget : ℕ)
    (privateOut : Reduced (u*v) → History → Store PlannedPrivateEntryCm.Tape Cell)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {n fuel : ℕ} (phase : Phase) (x : Seeded (Classes u v) n fuel) : Prop :=
  ∃ h after,
    (screens rh grh (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) empty).read
      (List.ofFn x.2.2) = some (.complete h, after) ∧
    PublicFailure narrow trim start (privateOut (classEquiv.symm x.1) h) budget after phase

theorem covered {fuel : ℕ} (B ζ : ℚ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (narrow trim : Draw.Block Tape) (start : Store Compact.Stack Cell) (budget : ℕ)
    (privateOut : Reduced (u*v) → History → Store PlannedPrivateEntryCm.Tape Cell)
    (fits : ∀ seed (draws : Fin (raw (u*v) B ζ) → Reduced (u*v)),
      (fixed (priced (u := u) (v := v) B ζ rh grh (stagedFinish narrow trim start budget privateOut) seed) draws).depth ≤ fuel)
    (x : Seeded (Classes u v) (raw (u*v) B ζ) fuel) (admission : visitRoom B ζ x.1 x.2.1)
    (lost : ¬seedWins classEquiv.symm
      (original (u := u) (v := v) B ζ rh grh (stagedFinish narrow trim start budget privateOut)) x) :
    ∃ p, failed narrow trim start budget privateOut rh grh p x := by
  obtain ⟨history, after, tail, seenPrivate, publicLost⟩ :=
    CofinalProductionPrivateNonwinnerCm.public_loss B ζ rh grh
      (stagedFinish narrow trim start budget privateOut) fits x admission lost
  obtain ⟨p, bad⟩ := observed narrow trim start (privateOut (classEquiv.symm x.1) history) budget publicLost
  exact ⟨p, history, after, seenPrivate, bad⟩

theorem failed_no_factor {fuel : ℕ} (B ζ : ℚ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (narrow trim : Draw.Block Tape) (start : Store Compact.Stack Cell) (budget : ℕ)
    (privateOut : Reduced (u*v) → History → Store PlannedPrivateEntryCm.Tape Cell)
    {x : Seeded (Classes u v) (raw (u*v) B ζ) fuel} {p : Phase}
    (bad : failed narrow trim start budget privateOut rh grh p x) :
    ¬seedWins classEquiv.symm
      (original (u := u) (v := v) B ζ rh grh (stagedFinish narrow trim start budget privateOut)) x := by
  obtain ⟨history, after, privateRead, publicFailure⟩ := bad
  obtain ⟨rest, publicRead⟩ := PublicFailure.read publicFailure
  rintro ⟨answer, tail, chosen, yes⟩
  subst answer
  unfold original at chosen
  have privateRead' : (screens rh grh (classEquiv.symm x.1) (⇑classEquiv.symm ∘ x.2.1) empty).read (List.ofFn x.2.2) =
      some (.complete history, after) := privateRead
  rw [fixed_body, Reader.execute_bind, privateRead'] at chosen
  have lost : (stagedFinish narrow trim start budget privateOut (classEquiv.symm x.1) history).read after =
      some (false, rest) := publicRead
  change (stagedFinish narrow trim start budget privateOut (classEquiv.symm x.1) history).read after =
      some (true, tail) at chosen
  rw [lost] at chosen
  cases chosen

end CofinalOversamplePointwiseCoverageCm

#print axioms CofinalOversamplePointwiseCoverageCm.observed
#print axioms CofinalOversamplePointwiseCoverageCm.covered
#print axioms CofinalOversamplePointwiseCoverageCm.failed_no_factor
