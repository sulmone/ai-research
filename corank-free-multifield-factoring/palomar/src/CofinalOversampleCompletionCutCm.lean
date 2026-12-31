/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOversampleFailurePhasesCm
public import CofinalWideFirstCompletionCutCm
public import Batteries.Tactic.OpenPrivate
import all CompactCandidateGuardCm
public import CofinalOversampledWideFirstCoreCm
import all CofinalClockedGuardCm
import all CofinalOversampledWideFirstCoreCm
import all CompactCandidateBitsCm
import all CompactCheckedEpilogueCm
import all CompactFinalCheckCm

@[expose] public section

/-! Recover the actual opening and pre-sweep states from the completed
oversampled production suffix before scratch sweep. -/
noncomputable section
namespace CofinalOversampleCompletionCutCm

open BitTape
open DrawChainCutCm (read)
open CofinalWinningDriverCm (Tape keepPublic)
open CofinalWideFirstCompletionCutCm (Continued left_split left_part right_part hide_part sub_part)
open private main remember from CompactCandidateGuardCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8900000
set_option synthInstance.maxSize 175000

def openingCut (start : Store Compact.Stack Cell) (privateOut : Store PlannedPrivateEntryCm.Tape Cell) :=
  CofinalOversampleNativeOpeningCm.cut ScheduledPrivateOversampleEntryCm.block start privateOut

theorem completed_stores (narrow trim : Draw.Block Tape) (start : Store Compact.Stack Cell)
    (privateOut : Store PlannedPrivateEntryCm.Tape Cell)
    {out : Store (CofinalPublicWinningTailCm.Full (CofinalOversampledWideFirstCoreCm.checked narrow trim)) Cell}
    {bits : List Bool} {work : ℕ}
    (ran : Continued (CofinalOversampledWideFirstCoreCm.rawCut narrow trim start privateOut) out bits work) :
    ∃ (opened final : Store (Tape ⊕ (CofinalOversampledWideFirstCoreCm.beforeSweep narrow trim).Aux) Cell)
      (openBits middleBits afterBits : List Bool) (a b c : ℕ),
      Continued (openingCut start privateOut)
        (read (Block.left (B := (CofinalOversampledWideFirstCoreCm.rest narrow trim).Aux)) opened)
        openBits a ∧
      Draw.Runs (CofinalOversampledWideFirstCoreCm.rest narrow trim).rule
        (CofinalOversampledWideFirstCoreCm.rest narrow trim).start
        (read (Block.right (A := CofinalOversampleNativeOpeningCm.scheduled.Aux)) opened)
        (CofinalOversampledWideFirstCoreCm.rest narrow trim).done
        (read (Block.right (A := CofinalOversampleNativeOpeningCm.scheduled.Aux)) final) middleBits c ∧
      Continued ((openingCut start privateOut).left (CofinalOversampledWideFirstCoreCm.rest narrow trim))
        final (openBits ++ middleBits) b ∧
      bits = openBits ++ middleBits ++ afterBits ∧ a + 1 + c ≤ b ∧ b ≤ work := by
  let c0 := openingCut start privateOut
  let c1 := c0.left (CofinalOversampledWideFirstCoreCm.rest narrow trim)
  let c2 := c1.left (Sweep.program keepPublic).draw
  let c3 := c2.hide
  let base := CompactCandidateGuardCm.bank start (start .x)
  let c4 := c3.sub main base
  let c5 := c4.right remember.draw
  let c6 := c5.left CompactCandidateGuardCm.restore.draw
  let c7 := c6.hide
  let c8 := c7.left CompactCandidateBitsCm.block.draw
  have r9 : Continued (c8.left CompactFinalCheckCm.block.draw) out bits work := ran
  obtain ⟨m8, u8, t9, w8, r8, d9, p8⟩ := left_part c8 CompactFinalCheckCm.block.draw r9
  obtain ⟨m7, u7, t8, w7, r7, d8, p7⟩ := left_part c7 CompactCandidateBitsCm.block.draw r8
  have r6 := hide_part c6 r7
  obtain ⟨m5, u5, t6, w5, r5, d6, p5⟩ := left_part c5 CompactCandidateGuardCm.restore.draw r6
  have r4 := right_part c4 remember.draw r5
  have r3 := sub_part c3 main base r4
  have r2 := hide_part c2 r3
  obtain ⟨final, u1, t2, w1, r1, d2, p1⟩ := left_part c1 (Sweep.program keepPublic).draw r2
  obtain ⟨mid, openBits, middleBits, a, c, opened, resumed, d1, due⟩ :=
    left_split c0 (CofinalOversampledWideFirstCoreCm.rest narrow trim) r1
  refine ⟨mid, final, openBits, middleBits, t2 ++ t6 ++ t8 ++ t9, a, w1, c, opened, resumed,
    ?_, ?_, due, p1.trans (p5.trans (p7.trans p8))⟩
  · rw [← d1]
    exact r1
  · rw [d9, d8, d6, d2, d1]
    simp only [List.append_assoc]

end CofinalOversampleCompletionCutCm

#print axioms CofinalOversampleCompletionCutCm.completed_stores
