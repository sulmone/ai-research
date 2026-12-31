/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainReceiptMountCm
public import BitTapePrivateRawPair
public import BitTapeSweep
import all BitTapePrivateRawPair
import all BitTapeSweep
import all PrivateThenSetupCm
import all CompletedChronologicalSparseCm
import all RelaxedTerminalReaderCm
import all CofinalMainReceiptMountCm
import all CofinalNarrowWideStageCm

public section

/-! A single raw candidate runs the reached Main stage, mounts its
receipts and runs the prepared narrow and wide continuation. -/
noncomputable section
namespace CofinalWinningDriverCm

open BitTape
open scoped Classical
open ExpandedRadixRecoveryCm (injection)

set_option maxRecDepth 38000
set_option maxHeartbeats 7800000
set_option synthInstance.maxSize 155000

abbrev Main := CofinalMainSignedSchedulerCm.Tape
abbrev Finish := CofinalNarrowWideStageCm.Tape
abbrev Aux := Main ⊕ Finish
abbrev Tape := Compact.Stack ⊕ Aux

def mainCompact (p : Compact.Stack) : Main :=
  .inl (.inl (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original p)))

private def publicOrPrivate {P : Type} (project : Compact.Stack→P) (other : P→Aux) (p : P) : Tape :=
  if hit : ∃ i,project i=p then .inl (Classical.choose hit) else .inr (other p)

private theorem maps_injectively {P : Type} (project : Compact.Stack→P) (other : P→Aux)
    (injective : Function.Injective other) : Function.Injective (publicOrPrivate project other) := by
  intro a b eq
  unfold publicOrPrivate at eq
  split_ifs at eq with first second
  · exact (Classical.choose_spec first).symm.trans
      ((congrArg project (Sum.inl.inj eq)).trans (Classical.choose_spec second))
  · exact injective (Sum.inr.inj eq)

private theorem maps_public {P : Type} (project : Compact.Stack→P) (other : P→Aux)
    (injective : Function.Injective project) (p : Compact.Stack) :
    publicOrPrivate project other (project p)=.inl p := by
  unfold publicOrPrivate
  let hit : ∃ i,project i=project p := ⟨p,rfl⟩
  rw [dite_eq_left hit,injective (Classical.choose_spec hit)]

def mainPort := publicOrPrivate mainCompact Sum.inl
def finishPort := publicOrPrivate CofinalNarrowWideStageCm.compactAt Sum.inr

def main := injection mainPort (maps_injectively mainCompact Sum.inl (fun _ _ h=>Sum.inl.inj h))
def finish := injection finishPort
  (maps_injectively CofinalNarrowWideStageCm.compactAt Sum.inr (fun _ _ h=>Sum.inr.inj h))
@[expose] def receipt := injection (J:=Tape) Sum.inr (fun _ _ h=>Sum.inr.inj h)

theorem inputPort (i : Compact.Stack) : mainPort (mainCompact i)=.inl i := by
  apply maps_public mainCompact Sum.inl _ i
  intro a b equal
  cases equal
  rfl

theorem outputPort (i : Compact.Stack) : finishPort (CofinalNarrowWideStageCm.compactAt i)=.inl i := by
  apply maps_public CofinalNarrowWideStageCm.compactAt Sum.inr _ i
  intro a b equal
  cases equal
  rfl

def opening (setup : Draw.Block PrivateThenSetupCm.Setup) (resident : Block Main) : Draw.Block Tape :=
  main.drawSub (CofinalMainSignedSchedulerCm.block setup resident)

def continuation (prepare : Block Tape) : Draw.Block Tape :=
  (((receipt.subcall CofinalMainReceiptMountCm.block).seq prepare).draw).seq
    (finish.drawSub CofinalNarrowWideStageCm.block)

def canContinue (view : View Tape Cell) : Bool :=
  CofinalMainSignedSchedulerCm.admitted (fun p=>view (mainPort p))

private def idle := (Order.Control.one (fun (_ : View Tape Cell) _=>.stay)).draw

def decideContinuation (prepare : Block Tape) :=
  Draw.Block.choose canContinue (continuation prepare) idle

@[expose] def keepPublic : Tape→Bool
  | .inl _=>true
  | .inr _=>false

def inner (setup : Draw.Block PrivateThenSetupCm.Setup) (resident : Block Main) (prepare : Block Tape) :=
  ((opening setup resident).seq (decideContinuation prepare)).seq (Sweep.program keepPublic).draw

def candidate (setup : Draw.Block PrivateThenSetupCm.Setup) (resident : Block Main) (prepare : Block Tape) :=
  BitTape.Private.hide (inner setup resident prepare)

theorem reached {setup : Draw.Block PrivateThenSetupCm.Setup} {resident : Block Main} {prepare : Block Tape}
    {initial final : Store Compact.Stack Cell} {a b c out : Store Tape Cell}
    {front back : List Bool} {x y z t room : ℕ}
    (opened : (opening setup resident).Exec (Block.fill Aux initial) a front x)
    (ready : canContinue (peek a)=true)
    (published : (receipt.subcall CofinalMainReceiptMountCm.block).Exec a b y)
    (prepared : prepare.Exec b c z)
    (ended : (finish.drawSub CofinalNarrowWideStageCm.block).Exec c out back t)
    (returns : ∀ i,out (.inl i)=final i) (space : ∀ i,(out (.inr i)).length≤room) :
    (candidate setup resident prepare).Exec initial final (front++back) ((x+1+(((y+1+z)+1+t)+2))+1+(room+1)) := by
  have after := (published.seq prepared).draw.seq ended
  rw [List.nil_append] at after
  have clear := Sweep.exec keepPublic out room (by
    rintro (p|p) lost
    · cases lost
    · exact space p)
  have same : Sweep.retain keepPublic out=Block.fill Aux final := by
    funext i
    rcases i with p|p
    · exact returns p
    · rfl
  rw [same] at clear
  have next := Draw.Block.choose_yes (D:=idle) (cond:=canContinue) ready after
  have all := (opened.seq next).seq clear.draw
  rw [List.append_nil] at all
  exact BitTape.Private.hide_exec (P:=inner setup resident prepare) all

theorem stopped {setup : Draw.Block PrivateThenSetupCm.Setup} {resident : Block Main} {prepare : Block Tape}
    {initial final : Store Compact.Stack Cell} {out : Store Tape Cell} {coins : List Bool} {work room : ℕ}
    (opened : (opening setup resident).Exec (Block.fill Aux initial) out coins work)
    (finished : canContinue (peek out)=false)
    (returns : ∀ i,out (.inl i)=final i) (space : ∀ i,(out (.inr i)).length≤room) :
    (candidate setup resident prepare).Exec initial final coins ((work+1+(1+2))+1+(room+1)) := by
  have stay : idle.Exec out out [] 1 := (Order.Control.exec _ _ _ (fun _=>rfl)).draw
  have shortcut := Draw.Block.choose_no (P:=continuation prepare) (cond:=canContinue) finished stay
  have clear := Sweep.exec keepPublic out room (by
    rintro (p|p) lost
    · cases lost
    · exact space p)
  have same : Sweep.retain keepPublic out=Block.fill Aux final := by
    funext i
    rcases i with p|p
    · exact returns p
    · rfl
  rw [same] at clear
  have all := (opened.seq shortcut).seq clear.draw
  simp only [List.append_nil] at all
  exact BitTape.Private.hide_exec (P:=inner setup resident prepare) all

end CofinalWinningDriverCm

#print axioms CofinalWinningDriverCm.inputPort
#print axioms CofinalWinningDriverCm.outputPort
#print axioms CofinalWinningDriverCm.reached
#print axioms CofinalWinningDriverCm.stopped
