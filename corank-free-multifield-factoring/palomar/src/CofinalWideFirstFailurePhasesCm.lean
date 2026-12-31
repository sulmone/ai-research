/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideFirstCoreCm
public import CofinalReachedPhaseClassifierCm
public import CofinalProductionPublicNegativeClockCm
public import Batteries.Tactic.OpenPrivate
public import CofinalWinningMixedDriverCm
import all CofinalWideFirstCoreCm
import all CofinalWideFirstMixedCm
import all CofinalWinningMixedDriverCm
import all CofinalNativeCoreCm
import all CofinalWinningDriverCm
import all CofinalMainSignedSchedulerCm
import all CofinalWideFirstMainFactorMountCm
import all CofinalClockedGuardCm

public section

/-! Resolve actual raw deadline controls and reached native terminal
tags of the corrected Wide-first production branch. -/
noncomputable section
namespace CofinalWideFirstFailurePhasesCm

open BitTape
open BatchStageTraceCm (Phase)
open CofinalWinningDriverCm (Tape canContinue finishPort)
open CofinalReachedPhaseClassifierCm (branch narrowActive)
open CofinalProductionPublicNegativeClockCm (Stop Ticks)
open CofinalWinningMixedDriverCm (resume)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 172000

def openingAt : CofinalNativeCoreCm.opening.PC → Phase
  | .inl _ => .setup
  | .inr _ => .cascade

def resumeAt : resume.PC → Phase
  | .inl _ => .sparse
  | .inr q => narrowActive q

def tailAt : CofinalWideFirstMixedCm.tail.PC → Phase
  | .inl _ => .auxiliary
  | .inr q => resumeAt q

def recoveryAt : CofinalWideFirstMixedCm.recover.PC → Phase
  | .inl _ => .auxiliary
  | .inr q => branch .auxiliary (fun _ => .auxiliary) tailAt q

def normalAt (narrow : Draw.Block Tape) : (CofinalWideFirstMixedCm.normal narrow).PC → Phase
  | .inl _ => .auxiliary
  | .inr q => recoveryAt q

def bodyAt (narrow : Draw.Block Tape) : (CofinalWideFirstMixedCm.body narrow).PC → Phase
  | .inl _ => .auxiliary
  | .inr q => branch .auxiliary (fun _ => .auxiliary) (normalAt narrow) q

def prepareAt (narrow : Draw.Block Tape) :
    (CofinalPrepareReceiptsCm.block.draw.seq (CofinalWideFirstMixedCm.body narrow)).PC → Phase
  | .inl _ => .auxiliary
  | .inr q => bodyAt narrow q

def afterMainAt (narrow : Draw.Block Tape) : (CofinalWideFirstCoreCm.afterMain narrow).PC → Phase
  | .inl _ => .cascade
  | .inr (.inl _) => .cascade
  | .inr (.inr (.inl q)) => branch .cascade (fun _ => .cascade) (prepareAt narrow) q
  | .inr (.inr (.inr _)) => .reconstruction

def insideAt (narrow : Draw.Block Tape) : (CofinalWideFirstCoreCm.inside narrow).PC → Phase
  | .inl (.inl q) => openingAt q
  | .inl (.inr q) => branch .cascade (afterMainAt narrow) (fun _ => .setup) q
  | .inr _ => .reconstruction

def active (narrow : Draw.Block Tape) : (CofinalWideFirstCoreCm.checked narrow).raw.PC → Phase
  | .inl (.inl (.inl (.inl _))) => .setup
  | .inl (.inl (.inl (.inr q))) => insideAt narrow q
  | _ => .reconstruction

@[expose] def terminalAt : Tape := finishPort CofinalNarrowWideStageCm.terminalAt

/-- Decode only the real status cells retained before the cleanup.
An absent or unknown tag still requires a reached branch receipt. -/
@[expose] def terminalPhase (opening final : Store Tape Cell) : Option Phase :=
  if canContinue (peek opening) then
    match (final terminalAt).head? with
    | some (.bit false) => some .auxiliary
    | some .mark => some .auxiliary
    | some .sep => some .sparse
    | some .last => some .reconstruction
    | _ => none
  else some .setup

theorem setup_rejected (opening final : Store Tape Cell) (stop : canContinue (peek opening)=false) :
    terminalPhase opening final = some .setup := by
  simp [terminalPhase,stop]

theorem narrow_rejected (opening final : Store Tape Cell) (live : canContinue (peek opening)=true)
    (tag : final terminalAt=[Cell.bit false]) : terminalPhase opening final = some .auxiliary := by
  simp [terminalPhase,live,tag]

theorem counted_short (opening final : Store Tape Cell) (live : canContinue (peek opening)=true)
    (tag : final terminalAt=[PrivateMixedDriverTailCm.Exit.short.tag]) :
    terminalPhase opening final = some .auxiliary := by
  simp [terminalPhase,live,tag,PrivateMixedDriverTailCm.Exit.tag]

theorem native_sparse (opening final : Store Tape Cell) (live : canContinue (peek opening)=true)
    (tag : final terminalAt=[PrivateMixedDriverTailCm.Exit.sparseFailed.tag]) :
    terminalPhase opening final = some .sparse := by
  simp [terminalPhase,live,tag,PrivateMixedDriverTailCm.Exit.tag]

theorem final_compare (opening final : Store Tape Cell) (live : canContinue (peek opening)=true)
    (answer : Option ℕ)
    (tag : final terminalAt=[(PrivateMixedDriverTailCm.Exit.recovered answer).tag]) :
    terminalPhase opening final = some .reconstruction := by
  simp [terminalPhase,live,tag,PrivateMixedDriverTailCm.Exit.tag]

@[expose] def Deadline (narrow : Draw.Block Tape)
    (land : CofinalPublicWinningTailCm.Landing (CofinalWideFirstCoreCm.checked narrow))
    (budget : ℕ) (bits : List Bool) (phase : Phase) : Prop :=
  let C := CofinalWideFirstCoreCm.checked narrow
  ∃ (q : _) (state : Store (CofinalPublicWinningTailCm.Full C) Cell) (used tail : List Bool),
    bits=used++tail ∧ q≠C.raw.done ∧
    Ticks C.raw.rule C.raw.done (land.pc,land.store) (q,state) used budget ∧ active narrow q=phase

theorem from_stop (narrow : Draw.Block Tape)
    (land : CofinalPublicWinningTailCm.Landing (CofinalWideFirstCoreCm.checked narrow))
    (budget : ℕ) {bits tail : List Bool}
    (stop : Stop (CofinalWideFirstCoreCm.checked narrow) land budget bits tail) :
    (∃ p, Deadline narrow land budget bits p) ∨
      ∃ state used work, bits=used++tail ∧ work ≤ budget ∧
        Draw.Runs (CofinalWideFirstCoreCm.checked narrow).raw.rule land.pc land.store
          (CofinalWideFirstCoreCm.checked narrow).raw.done state used work ∧
        state (.inl Compact.Stack.flag) ≠ [Cell.bit true] := by
  cases stop with
  | rejected state used work cut fits ran flag =>
    exact Or.inr ⟨state,used,work,cut,fits,ran,flag⟩
  | censored q state used cut live ran =>
    exact Or.inl ⟨active narrow q,q,state,used,tail,cut,live,ran,rfl⟩

end CofinalWideFirstFailurePhasesCm

#print axioms CofinalWideFirstFailurePhasesCm.active
#print axioms CofinalWideFirstFailurePhasesCm.from_stop
