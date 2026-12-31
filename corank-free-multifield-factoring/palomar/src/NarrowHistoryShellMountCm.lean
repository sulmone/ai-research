/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBandShellsCm
public import NarrowHistoryBulkInputCm
public import BitTapePrivateRawPair
import all BitTapePrivateRawPair

public section

/-! Mount the band runner on the reached setup and native bulk input ports. -/
noncomputable section
namespace NarrowHistoryShellMountCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open NarrowHistoryDensePortsCm (History historySetup historyWindows)
open NarrowHistoryDenseSearchCm (armed)
open NarrowHistoryBulkInputCm (Bulk sourceAt ordinaryAt numericAt)

set_option maxRecDepth 38000
set_option maxHeartbeats 7300000
set_option synthInstance.maxSize 155000

abbrev Core := NarrowHistoryDensePortsCm.Tape
abbrev Band := NarrowBandShellsCm.Tape
abbrev Tape := Core ⊕ Band
local instance : DecidableEq Tape := Classical.decEq _

@[expose] def fieldAt (p : FreshSetupEntryCm.Tape) : Band := .inl (.inl (.inl (.inl (.inl (.inl (.inl p))))))

@[expose] def port : Band → Tape
  | .inl (.inl (.inl (.inl (.inl (.inl (.inl p))))))=>.inl (.inl (historySetup p))
  | .inl (.inr .output)=>.inl ordinaryAt
  | .inr .source=>.inl sourceAt
  | p=>.inr p

@[expose] def select := injection port (by
  rintro (((((((a|b)|c)|d)|e)|f)|g)|h) (((((((i|j)|k)|l)|m)|n)|o)|p) eq
  all_goals try cases g
  all_goals try cases h
  all_goals try cases o
  all_goals try cases p
  all_goals simp [port,historySetup,NarrowBandWindowRequestMountCm.fromQueue,
    sourceAt,ordinaryAt,NarrowHistoryBulkInputCm.bulkAt] at eq ⊢
  all_goals exact eq)

@[expose] def access (i : History) : Prop := i=historyWindows ∨ ∃ p, i=historySetup p

theorem public_read (i : History) {p : Band} (seen : port p=.inl (.inl i)) : access i := by
  rcases p with (((((((a|b)|c)|d)|e)|f)|g)|h)
  · exact Or.inr ⟨a,(Sum.inl.inj (Sum.inl.inj seen)).symm⟩
  · cases seen
  · cases seen
  · cases seen
  · cases seen
  · cases seen
  · cases g <;> cases seen
  · cases h <;> cases seen

def planned := select.drawSub NarrowBandShellsCm.block
@[expose] def copyWindows := Block.copy (.inl (.inl historyWindows) : Tape)
  (port (.inl NarrowShellWindowQueueCm.windowsAt)) (by nofun)

theorem reached {before after : Store Band Cell} {m done : Store Tape Cell}
    {coins : List Bool} {work : ℕ}
    (ran : NarrowBandShellsCm.block.Exec before after coins work)
    (inputs : ∀ i,before i=m (port i)) (outputs : ∀ i,after i=done (port i))
    (aside : ∀ i,select.fromSlot i=none → m i=done i) : planned.Exec m done coins work :=
  select.drawRun ran inputs outputs aside

private def core := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def preserve : Tape → Bool := fun p=>p.isLeft

def prepare (load : Block Tape) := ((copyWindows.seq load).draw.seq planned).seq
  (((core.subcall NarrowHistoryBulkInputCm.block).seq (Sweep.program preserve)).draw)

def block (load : Block Tape) : Draw.Block Core := BitTape.Private.hide (prepare load)

theorem continued (load : Block Tape) {initial base next : Store Core Cell}
    {armed filled : Store Tape Cell} {work startWork ticketWork cap : ℕ} {coins : List Bool}
    (setup : (copyWindows.seq load).Exec (Block.fill Band initial) armed startWork)
    (screen : planned.Exec armed filled coins work)
    (tickets : NarrowHistoryBulkInputCm.block.Exec base next ticketWork)
    (stores : ∀ i,filled (.inl i)=base i)
    (room : ∀ i : Band,(filled (.inr i)).length≤cap) :
    ∃ paid, (block load).Exec initial next coins paid := by
  let scratch : Store Band Cell := fun p=>filled (.inr p)
  let installed : Store Tape Cell := Sum.elim next scratch
  have ready := core.subrun tickets (m:=filled) (s:=installed) (fun i=>(stores i).symm) (fun _=>rfl) (by
    rintro (i|_) off
    · cases (off.symm.trans (core.forward i (.inl i) rfl))
    · rfl)
  have wipe := Sweep.exec preserve installed cap (by
    rintro (_|i) off
    · cases off
    · exact room i)
  have shape : Sweep.retain preserve installed=Block.fill Band next := by
    funext i
    rcases i with i|i <;> rfl
  rw [shape] at wipe
  have all := (setup.draw.seq screen).seq (ready.seq wipe).draw
  exact ⟨_,BitTape.Private.hide_exec (by simpa only [prepare,List.nil_append,List.append_nil] using all)⟩

end NarrowHistoryShellMountCm

#print axioms NarrowHistoryShellMountCm.public_read
#print axioms NarrowHistoryShellMountCm.reached
#print axioms NarrowHistoryShellMountCm.continued
