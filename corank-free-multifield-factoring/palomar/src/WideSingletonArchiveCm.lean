/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideSetupReplyBoundCm
public import FreshAuxProbeMountCm
public import Batteries.Tactic.OpenPrivate
import all AddressPoolCm
import all LiveSharedPoolCm
import all FreshAuxProbeMountCm

@[expose] public section

/-! Keep the measured Wide row through the physical one-field archive
append and expose it at the actual fresh setup ledger port. -/
noncomputable section
namespace WideSingletonArchiveCm

open BitTape BitXCode BitYCost
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (InitR OutcomeR Strong baseForm)
open BitTape.ScanReader (waiting buffer)
open SharedRootDrawCm (slotRun slotBits)
open TreeIO (tape width)
open LiveSharedPoolCm (idle entry lapLimit stageFee)
open private flag stop from AddressPoolCm

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 5600000

abbrev W (N n Q r : ℕ) := WideSetupReplyBoundCm.room N n Q r

theorem pool {N n Q r A D K : ℕ} [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A) (right : Call m (num r) v D)
    (calls : ∀ i,Call v (num i.val) (integer (baseForm N n Q r i)) K)
    {bits tail : List Bool} {leaf : Accepted n}
    (hit : slotRun (N:=N) (baseForm N n) Q r bits=some (.row leaf,tail)) :
    let h := SharedSlotTapeCm.header N n Q r u
    ∃ used raw,bits=used++tail ∧ OutcomeR N (Strong n) (.row leaf) raw ∧ (entry raw).length≤W N n Q r ∧
      LiveSharedPoolCm.block.Exec (idle h 1 []) (idle h 0 (entry raw)) used
        (LiveSharedPoolCm.price N n Q r A D K (W N n Q r) 1 u) := by
  intro h
  obtain ⟨used,raw,split,taken,record,fits,read⟩ :=
    SharedSlotTapeCm.slot_exec init left right calls (WideSetupReplyBoundCm.replyFits left right calls) hit
  have actual : (entry raw).length≤W N n Q r := by simpa only [entry,TreeIO.tape_len] using fits
  have once := LiveSharedPoolCm.lap_exec h raw 0 used [] read
  rw [List.append_nil] at once
  have ready : idle h 1 [] (.inr none) ≠ [] := by simp [idle,LiveSharedPoolCm.stored,Arena.tally]
  have walk := once.travel (i:=.inr none) ready
  have paid : stageFee h raw used (SharedSlotTapeCm.price N n Q r A D K (W N n Q r) u)+2 ≤
      lapLimit h (W N n Q r) (slotBits N n) (SharedSlotTapeCm.price N n Q r A D K (W N n Q r) u) := by
    have exactBits : (BitTape.bits used.reverse).length=used.length := by simp [BitTape.bits]
    unfold stageFee lapLimit
    omega
  refine ⟨used,raw,split,record,actual,?_⟩
  have billed := (walk.mono paid).exit rfl
  simpa only [LiveSharedPoolCm.block,LiveSharedPoolCm.price,Nat.one_mul] using billed

theorem slot {N n M A D K Q r : ℕ} [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A) (right : Call m (num r) v D)
    (calls : ∀ i,Call v (num i.val) (integer (baseForm N n Q r i)) K)
    {bits rest tail : List Bool} {leaf : Accepted n}
    (chosen : (FreshAddressTapeCm.reader N M).read bits=some (.row (Q,r),rest))
    (hit : slotRun (N:=N) (baseForm N n) Q r rest=some (.row leaf,tail)) :
    ∃ address used raw,bits=(address++used)++tail ∧ OutcomeR N (Strong n) (.row leaf) raw ∧
      (entry raw).length≤W N n Q r ∧
      AddressPoolCm.block.Exec
        (AddressPoolCm.bank (waiting (FreshAddressTapeCm.header N M) []) (AddressPoolCm.seed N n u) 1 [])
        (idle (SharedSlotTapeCm.header N n Q r u) 0 (entry raw)) (address++used)
        (FreshAddressTapeCm.price N M+1+
          AddressPoolCm.preparePrice (FreshAddressTapeCm.answer (.row (Q,r) : Outcome N (ℕ×ℕ)))
            (AddressPoolCm.seed N n u) (buffer (SharedSlotTapeCm.header N n Q r u) []) true address+1+
          (3+1+LiveSharedPoolCm.price N n Q r A D K (W N n Q r) 1 u+2)) := by
  obtain ⟨address,split,_,addrRun⟩ := AddressPoolCm.mounted_address n 1 u chosen
  obtain ⟨used,raw,splitRest,record,fits,fieldRun⟩ := pool init left right calls hit
  let mid := AddressPoolCm.bank (Pair.setup [] [] [] (Compact.bin 1))
    (buffer (SharedSlotTapeCm.header N n Q r u) []) 1 []
  let blank := idle (SharedSlotTapeCm.header N n Q r u) 1 []
  have wipe := Block.clear_exec (.inl .second : LiveSharedPoolCm.Tape) (m:=mid) (s:=blank)
    (a:=Compact.bin 1) rfl rfl (by
      rintro (port|(_|b)) other
      · cases port <;> first | rfl | exact (other rfl).elim
      · rfl
      · cases b <;> rfl)
  have ahead := wipe.draw.seq fieldRun
  rw [List.nil_append] at ahead
  have next := Draw.Block.choose_yes (D:=stop) (cond:=flag) rfl ahead
  exact ⟨address,used,raw,by rw [split,splitRest,List.append_assoc],record,fits,addrRun.seq next⟩

theorem drawFields {N n M A D K Q r : ℕ} [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A) (right : Call m (num r) v D)
    (calls : ∀ i,Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (store : Store FreshAuxProbeMountCm.Base Cell) (fair : Stream)
    {bits rest tail : List Bool} {leaf : Accepted n}
    (cover : Draw.Covers fair 0 bits)
    (chosen : (FreshAddressTapeCm.reader N M).read bits=some (.row (Q,r),rest))
    (hit : slotRun (N:=N) (baseForm N n) Q r rest=some (.row leaf,tail))
    (header : store FreshAuxProbeMountCm.source=tape (buffer (FreshAddressTapeCm.header N M) []))
    (seed : store FreshAuxProbeMountCm.seed=tape (AddressPoolCm.seed N n u))
    (counter : store FreshAuxProbeMountCm.count=Arena.tally 1) (blank : store FreshAuxProbeMountCm.archive=[]) :
    ∃ used raw out bill,bits=used++tail ∧ OutcomeR N (Strong n) (.row leaf) raw ∧
      (entry raw).length≤W N n Q r ∧
      FreshAuxProbeMountCm.drawFields.Exec (FreshAuxProbeMountCm.start store) out used bill ∧
      Draw.Covers fair 0 used ∧ out (.inl FreshAuxProbeMountCm.archive)=entry raw := by
  obtain ⟨address,used,raw,split,record,fits,run⟩ := slot init left right calls chosen hit
  let h := tape (buffer (FreshAddressTapeCm.header N M) [])
  let config := tape (AddressPoolCm.seed N n u)
  let staged := idle (SharedSlotTapeCm.header N n Q r u) 0 (entry raw)
  let limit := (tape (buffer (SharedSlotTapeCm.header N n Q r u) [])).length+W N n Q r
  have fresh : Draw.Covers fair 0 (address++used) := by
    rw [split] at cover
    exact (Draw.covers_append.mp cover).1
  have bounded : ∀ it,(staged it).length≤limit := by
    rintro (i|i)
    · cases i <;> exact Nat.zero_le _
    · rcases i with (_|b)
      · exact Nat.zero_le _
      · cases b
        · exact Nat.le_add_right _ _
        · exact fits.trans (Nat.le_add_left _ _)
  rw [←FreshAuxPoolCm.active_address] at run
  have finish : FreshAuxPoolCm.Trace h config 0 (staged FreshAuxPoolCm.archive++[]) (entry raw)
      (Fair.drop (address++used).length fair) [] 0 := by
    change FreshAuxPoolCm.Trace h config 0 (entry raw++[]) (entry raw) _ [] 0
    rw [List.append_nil]
    exact .stop _ _
  have trace := FreshAuxPoolCm.Trace.step (n:=0) (rows:=[]) run bounded fresh finish
  simp only [List.append_nil] at trace
  obtain ⟨done,paid,saved,_⟩ := FreshAuxProbeMountCm.fields store header seed counter blank trace
  exact ⟨address++used,raw,_,_,split,record,fits,done,paid,saved⟩

end WideSingletonArchiveCm

#print axioms WideSingletonArchiveCm.pool
#print axioms WideSingletonArchiveCm.slot
#print axioms WideSingletonArchiveCm.drawFields
