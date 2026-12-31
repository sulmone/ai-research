/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOddNarrowRunCm
public import Batteries.Tactic.OpenPrivate
import all CofinalOddNarrowRunCm
import all NarrowHistoryTwoPassCm

@[expose] public section

/-! Record exact replay work through the actual odd-certificate passes,
including the first-pass handoff and final four native copies. -/
noncomputable section
namespace CofinalOddNarrowCostCm

open BitTape Filter BitYBackend
open NarrowFirstResultHandoffCm (bank ready)
open CofinalOddNarrowRunCm (History Narrow history historyPort transfer transferPort update afterHistory resident returned)
open NarrowHistoryResultTransferCm (Item source target completed write)
open private preserve from NarrowHistoryTwoPassCm
open private updated from CofinalOddNarrowRunCm

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 8100000

def handoffFee (s : Store NarrowHistoryDensePortsCm.History Cell) :=
  4*(s (.inl PrivateSeededPairedBandsCm.laterKeyPort)).length+7+1+
    (4*(s (.inl PrivateSeededPairedBandsCm.failurePort)).length+7)

def copyFee (s : Store History Cell) (i : Item) := 3*(s (source i)).length+4

def finalFee (s : Store History Cell) :=
  ((copyFee s .firstKeys+1+copyFee s .firstMiss)+1+copyFee s .laterKeys)+1+copyFee s .laterMiss

def twoPassFee (opened : Store NarrowHistoryDensePortsCm.History Cell) (first later : ℕ) :=
  first+1+handoffFee opened+1+later

def price (opened : Store NarrowHistoryDensePortsCm.History Cell) (done : Store History Cell) (first later : ℕ) :=
  twoPassFee opened first later+1+finalFee done

theorem transferred (s : Store History Cell) (n : Store Narrow Cell) (vacant : ∀ i,n (target i)=[]) :
    NarrowHistoryResultTransferCm.block.Exec (NarrowHistoryResultTransferCm.bank s n)
      (NarrowHistoryResultTransferCm.bank s (completed s n)) (finalFee s) := by
  let a := write n .firstKeys (s (source .firstKeys))
  let b := write a .firstMiss (s (source .firstMiss))
  let c := write b .laterKeys (s (source .laterKeys))
  have first := NarrowHistoryResultTransferCm.one s n .firstKeys (vacant _)
  have marker := NarrowHistoryResultTransferCm.one s a .firstMiss (by
    simpa [a, write, target, NarrowTwoPassCommitCm.firstKeys, NarrowTwoPassCommitCm.firstMiss,
      NarrowTwoPassCommitCm.laterKeys, NarrowTwoPassCommitCm.laterMiss] using vacant .firstMiss)
  have second := NarrowHistoryResultTransferCm.one s b .laterKeys (by
    simpa [b, a, write, target, NarrowTwoPassCommitCm.firstKeys, NarrowTwoPassCommitCm.firstMiss,
      NarrowTwoPassCommitCm.laterKeys, NarrowTwoPassCommitCm.laterMiss] using vacant .laterKeys)
  have endMark := NarrowHistoryResultTransferCm.one s c .laterMiss (by
    simpa [c, b, a, write, target, NarrowTwoPassCommitCm.firstKeys, NarrowTwoPassCommitCm.firstMiss,
      NarrowTwoPassCommitCm.laterKeys, NarrowTwoPassCommitCm.laterMiss] using vacant .laterMiss)
  exact ((first.seq marker).seq second).seq endMark

theorem history_reached {initial opened done : Store NarrowHistoryDensePortsCm.History Cell}
    {first suffix : List Bool} {front tail : ℕ} {fair : Stream}
    (a : NarrowOddHistoryTwoPassCm.first.Exec initial opened first front) (aFair : Draw.Covers fair 0 first)
    (blank : opened (.inl PrivateSeededPairedBandsCm.firstKeyPort)=[])
    (b : NarrowOddHistoryTwoPassCm.later.Exec (ready opened) done suffix tail)
    (bFair : Draw.Covers (Fair.drop first.length fair) 0 suffix) :
    NarrowOddHistoryTwoPassCm.block.Exec (bank initial [])
      (bank done (opened (.inl PrivateSeededPairedBandsCm.failurePort))) (first++suffix) (twoPassFee opened front tail) ∧
      Draw.Covers fair 0 (first++suffix) := by
  let saved := opened (.inl PrivateSeededPairedBandsCm.failurePort)
  have began := preserve a []
  have mark := NarrowFirstResultHandoffCm.reached opened blank
  have after := preserve b saved
  have fairAfter : Draw.Covers fair (0+first.length) suffix := by
    simpa only [Nat.add_zero,Nat.zero_add] using ((Fair.covers_drop _ _ _ _).mp bFair)
  refine ⟨?_,Draw.covers_append.mpr ⟨aFair,fairAfter⟩⟩
  have h := (began.seq mark.draw).seq after
  simpa only [NarrowOddHistoryTwoPassCm.block,NarrowHistoryTwoPassCm.block,List.append_nil,
    twoPassFee,handoffFee] using h

theorem driver_reached (m : Store CofinalWinningDriverCm.Tape Cell) {start done : Store History Cell} {coins : List Bool} {work : ℕ}
    (ran : NarrowOddHistoryTwoPassCm.block.Exec start done coins work)
    (ready : ∀ p,start p=m (historyPort p))
    (empty : ∀ i,resident (afterHistory m done) (target i)=[]) :
    CofinalOddNarrowRunCm.block.Exec m (returned m done) coins (work+1+finalFee done) := by
  let middle := afterHistory m done
  have a := history.drawRun ran (m:=m) (s:=middle) ready
    (fun p=>(updated history m done (i:=p) (j:=historyPort p) rfl).symm)
    (by intro p off; simp only [middle,afterHistory,CofinalOddNarrowRunCm.update,off])
  have sent := transferred done (resident middle) empty
  let out := NarrowHistoryResultTransferCm.bank done (completed done (resident middle))
  have b := transfer.subrun sent (m:=middle) (s:=returned m done) (by
    rintro (p|p)
    · exact (updated history m done (i:=p) (j:=historyPort p) rfl).symm
    · rfl) (by
    intro p
    exact (updated transfer middle out (i:=p) (j:=transferPort p) rfl).symm)
    (by intro p off; simp only [returned,middle,CofinalOddNarrowRunCm.update,off])
  simpa only [CofinalOddNarrowRunCm.block,List.append_nil] using a.seq b.draw

theorem rate {X : ℕ → Type} {a : ℝ} (opened : ∀ N,X N→Store NarrowHistoryDensePortsCm.History Cell)
    (done : ∀ N,X N→Store History Cell) (first later : Cost X)
    (front : Rate a first) (tail : Rate a later)
    (handed : Rate a (fun N x=>handoffFee (opened N x)))
    (copied : Rate a (fun N x=>finalFee (done N x))) :
    Rate a (fun N x=>price (opened N x) (done N x) (first N x) (later N x)) := by
  have one : Rate a (fun _ _ => (1 : ℕ)) := (Rate.c (X := X) 1).widen front.sign
  exact ((((((front.add one).add handed).add one).add tail).add one).add copied)

end CofinalOddNarrowCostCm

#print axioms CofinalOddNarrowCostCm.history_reached
#print axioms CofinalOddNarrowCostCm.driver_reached
#print axioms CofinalOddNarrowCostCm.rate
