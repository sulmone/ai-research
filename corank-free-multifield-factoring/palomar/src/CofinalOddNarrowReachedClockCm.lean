/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowStrictWorkJoinCm
public import NarrowOddReentryCostCm

@[expose] public section

/-! Spend the exact two-pass Narrow work on the same clock and fair
suffix as the native continuation. -/
noncomputable section
namespace CofinalOddNarrowReachedClockCm

open Filter BitTape BitYBackend
open ScheduledNativeClockCm (cutoff gen)
open NarrowFirstResultHandoffCm (bank ready)
open CofinalWinningDriverCm (Tape)
open CofinalOddNarrowRunCm (resident historyPort afterHistory returned)
open NarrowHistoryResultTransferCm (target)

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 5900000

abbrev History := NarrowHistoryDensePortsCm.History

structure Reach where
  input : Store Tape Cell
  start : Store History Cell
  first : Store History Cell
  last : Store History Cell
  fair : Stream
  front : List Bool
  tail : List Bool
  frontWork : ℕ
  tailWork : ℕ
  began : NarrowOddHistoryTwoPassCm.first.Exec start first front frontWork
  more : NarrowOddHistoryTwoPassCm.later.Exec (ready first) last tail tailWork
  cover : Draw.Covers fair 0 front
  fresh : Draw.Covers (Fair.drop front.length fair) 0 tail
  firstBlank : first (.inl PrivateSeededPairedBandsCm.firstKeyPort)=[]
  startOn : ∀ p,bank start [] p=input (historyPort p)
  outputBlank : ∀ i,resident (afterHistory input (bank last (first (.inl PrivateSeededPairedBandsCm.failurePort)))) (target i)=[]

def done (r : Reach) := bank r.last (r.first (.inl PrivateSeededPairedBandsCm.failurePort))
def work (r : Reach) := CofinalOddNarrowCostCm.price r.first (done r) r.frontWork r.tailWork

theorem reached (r : Reach) :
    CofinalOddNarrowRunCm.block.Exec r.input (returned r.input (done r)) (r.front++r.tail) (work r) ∧
      Draw.Covers r.fair 0 (r.front++r.tail) := by
  obtain ⟨localRun,cover⟩ := CofinalOddNarrowCostCm.history_reached r.began r.cover r.firstBlank r.more r.fresh
  exact ⟨CofinalOddNarrowCostCm.driver_reached r.input localRun r.startOn r.outputBlank,cover⟩

theorem rate {X : ℕ → Type} {a : ℝ} (reaches : ∀ N,X N→Reach)
    (first : Rate a (fun N x=>(reaches N x).frontWork)) (later : Rate a (fun N x=>(reaches N x).tailWork))
    (handoff : Rate a (fun N x=>CofinalOddNarrowCostCm.handoffFee (reaches N x).first))
    (transfer : Rate a (fun N x=>CofinalOddNarrowCostCm.finalFee (done (reaches N x)))) :
    Rate a (fun N x=>work (reaches N x)) :=
  CofinalOddNarrowCostCm.rate (fun N x=>(reaches N x).first) (fun N x=>done (reaches N x))
    (fun N x=>(reaches N x).frontWork) (fun N x=>(reaches N x).tailWork) first later handoff transfer

theorem paying {X : ℕ → Type} {a : ℝ} (k : ℕ) (reaches : ∀ N,X N→Reach)
    (bound : Rate a (fun N x=>work (reaches N x)))
    (strict : a<(BitYCutoffCm.coefficient (gen k):ℝ)) :
    ∀ᶠ N : ℕ in atTop,∀ x : X N,
      let r := reaches N x
      CofinalOddNarrowRunCm.block.Exec r.input (returned r.input (done r)) (r.front++r.tail) (work r) ∧
      Draw.Covers r.fair 0 (r.front++r.tail) ∧
      work r ≤ cutoff k N/2 ∧ work r ≤ cutoff k N-cutoff k N/2 := by
  filter_upwards [NarrowStrictWorkJoinCm.same_cutoff k bound strict] with N paid
  intro x
  exact ⟨(reached (reaches N x)).1,(reached (reaches N x)).2,(paid x).1,(paid x).2⟩

end CofinalOddNarrowReachedClockCm

#print axioms CofinalOddNarrowReachedClockCm.reached
#print axioms CofinalOddNarrowReachedClockCm.paying
