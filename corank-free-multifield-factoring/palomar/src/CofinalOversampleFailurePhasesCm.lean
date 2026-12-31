/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOversampledWideFirstCoreCm
public import CofinalWideFirstFailurePhasesCm
public import CofinalReachedPhaseClassifierCm
public import CofinalProductionPublicNegativeClockCm
public import Batteries.Tactic.OpenPrivate
import all CofinalOversampledWideFirstCoreCm
import all CofinalWideFirstMixedCm
import all CofinalOversampleNativeOpeningCm
import all CofinalWinningDriverCm
import all CofinalMainSignedSchedulerCm
import all CofinalWideFirstMainFactorMountCm
import all CofinalClockedGuardCm

public section

/-! Resolve actual raw deadline controls and reached native terminal
tags of the oversampled Wide-first production branch. -/
noncomputable section
namespace CofinalOversampleFailurePhasesCm

open BitTape
open BatchStageTraceCm (Phase)
open CofinalWinningDriverCm (Tape canContinue)
open CofinalReachedPhaseClassifierCm (branch)
open CofinalProductionPublicNegativeClockCm (Stop Ticks)
open CofinalWideFirstFailurePhasesCm (bodyAt terminalPhase)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8800000
set_option synthInstance.maxSize 175000

def openingAt : CofinalOversampleNativeOpeningCm.scheduled.PC → Phase
  | .inl _ => .setup
  | .inr _ => .cascade

def prepareAt (narrow trim : Draw.Block Tape) :
    ((trim.seq CofinalPrepareReceiptsCm.block.draw).seq (CofinalWideFirstMixedCm.body narrow)).PC → Phase
  | .inl _ => .auxiliary
  | .inr q => bodyAt narrow q

def afterMainAt (narrow trim : Draw.Block Tape) :
    (CofinalOversampledWideFirstCoreCm.afterMain narrow trim).PC → Phase
  | .inl _ => .cascade
  | .inr (.inl _) => .cascade
  | .inr (.inr (.inl q)) => branch .cascade (fun _ => .cascade) (prepareAt narrow trim) q
  | .inr (.inr (.inr _)) => .reconstruction

def insideAt (narrow trim : Draw.Block Tape) :
    (CofinalOversampledWideFirstCoreCm.inside narrow trim).PC → Phase
  | .inl (.inl q) => openingAt q
  | .inl (.inr q) => branch .cascade (afterMainAt narrow trim) (fun _ => .setup) q
  | .inr _ => .reconstruction

def active (narrow trim : Draw.Block Tape) :
    (CofinalOversampledWideFirstCoreCm.checked narrow trim).raw.PC → Phase
  | .inl (.inl (.inl (.inl _))) => .setup
  | .inl (.inl (.inl (.inr q))) => insideAt narrow trim q
  | _ => .reconstruction

@[expose] def Deadline (narrow trim : Draw.Block Tape)
    (land : CofinalPublicWinningTailCm.Landing (CofinalOversampledWideFirstCoreCm.checked narrow trim))
    (budget : ℕ) (bits : List Bool) (phase : Phase) : Prop :=
  let C := CofinalOversampledWideFirstCoreCm.checked narrow trim
  ∃ (q : _) (state : Store (CofinalPublicWinningTailCm.Full C) Cell) (used tail : List Bool),
    bits = used ++ tail ∧ q ≠ C.raw.done ∧
    Ticks C.raw.rule C.raw.done (land.pc, land.store) (q, state) used budget ∧ active narrow trim q = phase

theorem from_stop (narrow trim : Draw.Block Tape)
    (land : CofinalPublicWinningTailCm.Landing (CofinalOversampledWideFirstCoreCm.checked narrow trim))
    (budget : ℕ) {bits tail : List Bool}
    (stop : Stop (CofinalOversampledWideFirstCoreCm.checked narrow trim) land budget bits tail) :
    (∃ p, Deadline narrow trim land budget bits p) ∨
      ∃ state used work, bits = used ++ tail ∧ work ≤ budget ∧
        Draw.Runs (CofinalOversampledWideFirstCoreCm.checked narrow trim).raw.rule land.pc land.store
          (CofinalOversampledWideFirstCoreCm.checked narrow trim).raw.done state used work ∧
        state (.inl Compact.Stack.flag) ≠ [Cell.bit true] := by
  cases stop with
  | rejected state used work cut fits ran flag =>
    exact Or.inr ⟨state, used, work, cut, fits, ran, flag⟩
  | censored q state used cut live ran =>
    exact Or.inl ⟨active narrow trim q, q, state, used, tail, cut, live, ran, rfl⟩

end CofinalOversampleFailurePhasesCm

#print axioms CofinalOversampleFailurePhasesCm.active
#print axioms CofinalOversampleFailurePhasesCm.from_stop
