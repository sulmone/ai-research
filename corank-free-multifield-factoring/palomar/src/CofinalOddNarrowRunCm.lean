/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddHistoryTwoPassCm
public import CofinalWinningDriverCm
import all CofinalWinningDriverCm

public section

/-! Mount the two reached odd-certificate passes on the native driver
and transfer their exact journals and latches to the four recovery ports. -/
noncomputable section
namespace CofinalOddNarrowRunCm

open BitTape
open CofinalWinningDriverCm (Tape finishPort)
open NarrowHistoryResultTransferCm (Item source target completed)
open ExpandedRadixRecoveryCm (injection)

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 179000

abbrev History := NarrowOddHistoryTwoPassCm.Tape
abbrev Transfer := NarrowHistoryResultTransferCm.Tape
abbrev Narrow := NarrowHistoryResultTransferCm.Narrow

@[expose] def historyPort (p : History) : Tape := finishPort (.inl p)
@[expose] def narrowPort (p : Narrow) : Tape := finishPort (.inr (CofinalNarrowWideStageCm.narrowAt p))

private theorem finishInjective : Function.Injective finishPort := by
  intro a b same
  have h := CofinalWinningDriverCm.finish.forward a (finishPort b) (congrArg some same)
  have j := CofinalWinningDriverCm.finish.forward b (finishPort b) rfl
  exact Option.some.inj (h.symm.trans j)

def history := injection historyPort (fun _ _ h=>Sum.inl.inj (finishInjective h))

@[expose] def transferPort : Transfer→Tape
  | .inl p => historyPort p
  | .inr p => narrowPort p

def transfer := injection transferPort (by
  rintro (a|a) (b|b) h
  all_goals have same := finishInjective h
  all_goals cases same
  all_goals rfl)

def block : Draw.Block Tape :=
  (history.drawSub NarrowOddHistoryTwoPassCm.block).seq
    (transfer.subcall NarrowHistoryResultTransferCm.block).draw

@[expose] def update {I : Type} (l : Link I Tape) (m : Store Tape Cell) (x : Store I Cell) : Store Tape Cell :=
  fun p=>match l.fromSlot p with | none=>m p | some i=>x i

private theorem updated {I : Type} (l : Link I Tape) (m : Store Tape Cell) (x : Store I Cell)
    {i : I} {j : Tape} (named : l.toSlot i=some j) :
    update l m x j=x i := by
  simp only [update,l.forward i j named]

def afterHistory (m : Store Tape Cell) (done : Store History Cell) := update history m done

@[expose] def resident (m : Store Tape Cell) : Store Narrow Cell := fun p=>m (narrowPort p)

def returned (m : Store Tape Cell) (done : Store History Cell) :=
  let after := afterHistory m done
  update transfer after (NarrowHistoryResultTransferCm.bank done (completed done (resident after)))

theorem reached (m : Store Tape Cell) {start done : Store History Cell} {coins : List Bool} {work : ℕ}
    (ran : NarrowOddHistoryTwoPassCm.block.Exec start done coins work)
    (ready : ∀ p,start p=m (historyPort p))
    (empty : ∀ i,resident (afterHistory m done) (target i)=[]) :
    ∃ cost,block.Exec m (returned m done) coins cost := by
  let middle := afterHistory m done
  have a := history.drawRun ran (m:=m) (s:=middle) ready
    (fun p=>(updated history m done (i:=p) (j:=historyPort p) rfl).symm)
    (by intro p off; simp only [middle,afterHistory,update,off])
  obtain ⟨_,sent⟩ := NarrowHistoryResultTransferCm.reached done (resident middle) empty
  let out := NarrowHistoryResultTransferCm.bank done (completed done (resident middle))
  have b := transfer.subrun sent (m:=middle) (s:=returned m done) (by
    rintro (p|p)
    · exact (updated history m done (i:=p) (j:=historyPort p) rfl).symm
    · rfl) (by
    intro p
    exact (updated transfer middle out (i:=p) (j:=transferPort p) rfl).symm)
    (by intro p off; simp only [returned,middle,update,off])
  exact ⟨_,by simpa only [block,List.append_nil] using a.seq b.draw⟩

theorem returned_on (m : Store Tape Cell) (done : Store History Cell) (i : Item) :
    returned m done (narrowPort (target i))=done (source i) := by
  let middle := afterHistory m done
  let out := NarrowHistoryResultTransferCm.bank done (completed done (resident middle))
  have wire := updated transfer middle out (i:=.inr (target i)) (j:=narrowPort (target i)) rfl
  exact wire.trans (NarrowHistoryResultTransferCm.actual done (resident middle) i)

theorem history_on (m : Store Tape Cell) (done : Store History Cell) (p : History) :
    returned m done (historyPort p)=done p :=
  updated transfer (afterHistory m done)
    (NarrowHistoryResultTransferCm.bank done (completed done (resident (afterHistory m done))))
    (i:=.inl p) (j:=historyPort p) rfl

end CofinalOddNarrowRunCm

#print axioms CofinalOddNarrowRunCm.reached
#print axioms CofinalOddNarrowRunCm.returned_on
#print axioms CofinalOddNarrowRunCm.history_on
