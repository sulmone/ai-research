/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideFirstHistoryCm
public import CofinalPostNarrowMultiRulesCm
public import CofinalWinningPostNarrowCm
public import CofinalWinningMixedDriverCm
public import CofinalWinningMixedCm
public import Batteries.Tactic.OpenPrivate

public section

/-! Preserve the original Main row inventory for the erasure mask.
The augmented history is local to Narrow demand generation. -/
noncomputable section
namespace CofinalWideFirstMixedCm

open BitTape
open CofinalWinningDriverCm (Tape receipt)
open CofinalWinningPostNarrowCm (wideRun)
open CofinalWinningMixedDriverCm (scan found)
open CofinalWideFirstHistoryCm (install)
open CofinalPostNarrowRulesCm (mirrorMain mirrorWide)
open CofinalWinningMixedDriverCm (resume)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9200000
set_option synthInstance.maxSize 175000

private def idle := (Order.Control.one (fun (_ : View Tape Cell) _=>.stay)).draw

@[expose] def installDemand := mirrorMain.seq install

@[expose] def mixed := (((CofinalPostNarrowMultiRulesCm.block.seq CofinalPostNarrowRecipeSlotsCm.block).seq
  mirrorWide).seq CofinalWinningMixedCm.block)

@[expose] def tail : Draw.Block Tape := mixed.draw.seq resume

def recover : Draw.Block Tape := scan.draw.seq (Draw.Block.choose found idle tail)

def normal (narrow : Draw.Block Tape) : Draw.Block Tape :=
  (installDemand.draw.seq narrow).seq recover

def body (narrow : Draw.Block Tape) : Draw.Block Tape :=
  (wideRun.seq scan.draw).seq (Draw.Block.choose found idle (normal narrow))

def continuation (prepare : Block Tape) (narrow : Draw.Block Tape) :=
  ((receipt.subcall CofinalMainReceiptMountCm.block).seq prepare).draw.seq (body narrow)

theorem continued {narrow : Draw.Block Tape} {a b c d e f g : Store Tape Cell}
    {front middle tailBits : List Bool} {w₁ w₂ w₃ w₄ w₅ w₆ : ℕ}
    (wide : wideRun.Exec a b front w₁) (test : scan.Exec b c w₂)
    (waiting : found (peek c)=false)
    (main : mirrorMain.Exec c d w₃) (demand : install.Exec d e w₄)
    (band : narrow.Exec e f middle w₅) (recovered : recover.Exec f g tailBits w₆) :
    (body narrow).Exec a g (front++middle++tailBits)
      ((w₁+1+w₂)+1+(((((w₃+1+w₄)+1+w₅)+1+w₆))+2)) := by
  have start : installDemand.Exec c e (w₃+1+w₄) := main.seq demand
  have go : (normal narrow).Exec c g (middle++tailBits) (((w₃+1+w₄)+1+w₅)+1+w₆) := by
    simpa only [normal,List.nil_append] using (start.draw.seq band).seq recovered
  have ran := (wide.seq test.draw).seq (Draw.Block.choose_no (P:=idle) (cond:=found) waiting go)
  simpa only [body,List.append_nil,List.append_assoc] using ran

end CofinalWideFirstMixedCm

#print axioms CofinalWideFirstMixedCm.continued
