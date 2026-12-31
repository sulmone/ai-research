/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalClockedGuardCm
public import CofinalClockedTransportCm
public import CofinalScheduledWorkCm
public import CompactCandidateGuardBillCm
public import Batteries.Tactic.OpenPrivate
import all CompactCheckedEpilogueCm
import all CofinalClockedGuardCm
import all CompactCandidateGuardCm

@[expose] public section

/-! A reached safe candidate becomes a winning trace at the exact
generated cutoff, including every scratch and verifier step. -/
noncomputable section
namespace CofinalScheduledCandidateCm

open BitTape BitYBackend
open ScheduledNativeClockCm (cutoff generator packedIndex generator_index)
open CofinalClockedGuardCm (checked)
open CofinalClockedTransportCm (Replay)
open private decoded_output from CompactCheckedEpilogueCm

set_option maxRecDepth 35000
set_option maxHeartbeats 6600000

theorem replay {P : Draw.Block Compact.Stack} {candidate : Store Compact.Stack Cell}
    {word used tail : List Bool} {N k d work : ℕ}
    (prefixEq : word=used++tail)
    (ran : P.Exec (CofinalClockedBoundedCm.input generator N k) candidate used work)
    (written : candidate .d=bits (BitXHeap.encode N.size d)) (safe : BitXHeap.Safe N d)
    (deadline : CompactCandidateGuardBillCm.bill N candidate work≤cutoff k N) :
    Replay generator (checked P) N k word := by
  let C := checked P
  let out := Block.fill C.raw.Aux (Compact.output N (some d))
  have finished := CompactCandidateGuardBillCm.winner (N:=N) rfl ran written safe
  have format : ∀ i,out (.inl i)=Compact.output N (some d) i := fun _=>rfl
  have value : C.value out=some d := decoded_output N _ out format (fun _ h=>Option.some.inj h ▸ safe)
  refine ⟨out,used,tail,_,prefixEq,deadline,?_,finished⟩
  rw [value]
  rfl

theorem paid_replay {X : ℕ→Type} {body : Cost X} {P : Draw.Block Compact.Stack}
    {candidate : Store Compact.Stack Cell}
    {word used tail : List Bool} {N k d work : ℕ} (witness : X N)
    (prefixEq : word=used++tail)
    (ran : P.Exec (CofinalClockedBoundedCm.input generator N k) candidate used work)
    (written : candidate .d=bits (BitXHeap.encode N.size d)) (safe : BitXHeap.Safe N d)
    (charged : work≤2*body N witness+2)
    (deadline : CofinalScheduledWorkCm.guardBound k body N witness≤cutoff k N) :
    Replay generator (checked P) N k word := by
  apply replay prefixEq ran written safe
  have plain : P.Exec (Compact.source N (packedIndex k N) (cutoff k N)) candidate used work := by
    simpa only [CofinalClockedBoundedCm.input,generator_index] using ran
  have bill := CompactCandidateGuardBillCm.source_bound plain
  apply bill.trans
  apply Nat.le_trans _ deadline
  unfold CofinalScheduledWorkCm.guardBound
  omega

end CofinalScheduledCandidateCm

#print axioms CofinalScheduledCandidateCm.replay
#print axioms CofinalScheduledCandidateCm.paid_replay
