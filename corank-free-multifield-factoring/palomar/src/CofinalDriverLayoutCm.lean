/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainReceiptMountCm
public import Wave3GNativeStagesCm
import all PrivateThenSetupCm
import all BandPointCm
import all CompletedChronologicalSparseCm
import all PrivateSeededPairedBandsCm
import all PrivateSeededRuntimeBandCm
import all PrivateSeededBandKeysCm
import all FirstNarrowMissCm
import all RelaxedTerminalReaderCm
import all CofinalMainReceiptMountCm
import all Wave3GNativeStagesCm
import all CofinalNarrowWideStageCm
import all CofinalMainSignedSchedulerCm
import all BoundedBatchCm
import all CofinalMainResidentReadCm
import all TaggedCensoredDrawCm
import all CompactFinalCheckCm
import all BulkMarkedReportBatchCm

public section

/-! Both reached stages operate on the original Compact input and output. -/
noncomputable section
namespace CofinalDriverLayoutCm

open BitTape BitXCode
open scoped Classical
open ExpandedRadixRecoveryCm (injection)
open BatchStageTraceCm (Phase)

set_option maxRecDepth 39000
set_option maxHeartbeats 7800000
set_option synthInstance.maxSize 165000

abbrev Main := CofinalMainSignedSchedulerCm.Tape
abbrev End := CofinalNarrowWideStageCm.Tape
abbrev Aux := Main ⊕ End
abbrev Tape := Compact.Stack ⊕ Aux

def mainCompact (p : Compact.Stack) : Main :=
  .inl (.inl (CofinalMainSignedMountCm.mainPort (FreshAuxAfterMainCm.original p)))

private def shared {P : Type} (project : Compact.Stack→P) (other : P→Aux) (p : P) : Tape :=
  if present : ∃ i,project i=p then .inl (Classical.choose present) else .inr (other p)

private theorem shared_injective {P : Type} (project : Compact.Stack→P) (other : P→Aux)
    (injective : Function.Injective other) : Function.Injective (shared project other) := by
  intro a b eq
  unfold shared at eq
  split_ifs at eq with h k
  · exact (Classical.choose_spec h).symm.trans
      ((congrArg project (Sum.inl.inj eq)).trans (Classical.choose_spec k))
  · exact injective (Sum.inr.inj eq)

private theorem at_public {P : Type} (project : Compact.Stack→P) (other : P→Aux)
    (injective : Function.Injective project) (p : Compact.Stack) : shared project other (project p)=.inl p := by
  unfold shared
  let hit : ∃ i,project i=project p := ⟨p,rfl⟩
  rw [dite_eq_left hit,injective (Classical.choose_spec hit)]

def mainPort := shared mainCompact Sum.inl
def finishPort := shared CofinalNarrowWideStageCm.compactAt Sum.inr

private def main := injection mainPort (shared_injective mainCompact Sum.inl (fun _ _ h=>Sum.inl.inj h))
private def finish := injection finishPort (shared_injective CofinalNarrowWideStageCm.compactAt Sum.inr
  (fun _ _ h=>Sum.inr.inj h))
private def receipt := injection (J:=Tape) Sum.inr (fun _ _ h=>Sum.inr.inj h)

theorem original (i : Compact.Stack) : mainPort (mainCompact i)=.inl i := by
  apply at_public mainCompact Sum.inl _ i
  intro a b equal
  cases equal
  rfl

theorem returnPort (i : Compact.Stack) : finishPort (CofinalNarrowWideStageCm.compactAt i)=.inl i := by
  apply at_public CofinalNarrowWideStageCm.compactAt Sum.inr _ i
  intro a b equal
  cases equal
  rfl

def first (setup : Draw.Block PrivateThenSetupCm.Setup) (resident : Block Main) : Draw.Block Tape :=
  main.drawSub (CofinalMainSignedSchedulerCm.block setup resident)

def rest (prepare : Block Tape) : Draw.Block Tape :=
  (((receipt.subcall CofinalMainReceiptMountCm.block).seq prepare).draw).seq
    (finish.drawSub CofinalNarrowWideStageCm.block)

def steps (setup : Draw.Block PrivateThenSetupCm.Setup) (resident : Block Main) (prepare : Block Tape) :
    List (Wave3GNativeStagesCm.Native Aux) :=
  [⟨.setup,first setup resident,(fun p=>match p with | .inl _=>.setup | .inr _=>.cascade),
    fun v=>CofinalMainSignedSchedulerCm.admitted (fun p=>v (mainPort p))⟩,
   ⟨.auxiliary,rest prepare,
    (fun p=>match p with | .inl _=>.auxiliary | .inr q=>CofinalNarrowWideStageCm.active q),fun _=>false⟩]

@[expose] def raw (setup : Draw.Block PrivateThenSetupCm.Setup) (resident : Block Main) (prepare : Block Tape) :=
  Wave3GNativeStagesCm.body (steps setup resident prepare)

@[expose] def workAt {setup : Draw.Block PrivateThenSetupCm.Setup} {resident : Block Main} {prepare : Block Tape} :
    Tape → BoundedBatchCm.Internal (raw setup resident prepare)
  | .inl p=>.inl p
  | .inr p=>.inr (.inl (.inl (.inr p)))

def terminal {setup : Draw.Block PrivateThenSetupCm.Setup} {resident : Block Main} {prepare : Block Tape}
    (v : View (BoundedBatchCm.Internal (raw setup resident prepare)) Cell) : Option Phase :=
  match v (workAt (finishPort CofinalNarrowWideStageCm.terminalAt)) with
  | some (.bit false)=>some .auxiliary
  | some .mark | some .sep=>some .sparse
  | some .last=>some .reconstruction
  | _=>none

def candidate (setup : Draw.Block PrivateThenSetupCm.Setup) (resident : Block Main) (prepare : Block Tape)
    (shape : ∀ N k,0<N → ∀ s coins work,
      let first := Wave3GNativeStagesCm.beforeCheck (steps setup resident prepare)
      Draw.Runs first.rule first.start (Block.fill first.Aux (BoundedBatchCm.input N k)) first.done s coins work →
      ∃ j f clock flag digits,∀ i,s (.inl i)=Compact.setup (Compact.bin N) j f clock (bits digits) flag i) :
    CompactCheckedEpilogueCm.Candidate := Wave3GNativeStagesCm.candidate (steps setup resident prepare) shape

theorem observer (setup : Draw.Block PrivateThenSetupCm.Setup) (resident : Block Main) (prepare : Block Tape)
    (c : CompactCheckedEpilogueCm.Candidate)
    (same : c.raw=Wave3GNativeStagesCm.beforeCheck (steps setup resident prepare)) :
    let C := CompactCheckedEpilogueCm.checked c
    let tags := Wave3GNativeStagesCm.tags (steps setup resident prepare) c same
      (terminal (setup:=setup) (resident:=resident) (prepare:=prepare))
    ∃ read,TaggedBoundedPhaseCm.agreesAtDone C tags read :=
  Wave3GNativeStagesCm.tag_read (steps setup resident prepare) c same
    (terminal (setup:=setup) (resident:=resident) (prepare:=prepare))

end CofinalDriverLayoutCm

#print axioms CofinalDriverLayoutCm.original
#print axioms CofinalDriverLayoutCm.returnPort
#print axioms CofinalDriverLayoutCm.observer
