/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupArchiveWidthCm
public import NarrowGroupedStripChronologyCm
public import NarrowAggregateFieldWidthCm
public import WideSetupArchiveWidthRateCm

@[expose] public section

/-! Retain the measured widths in the original grouped setup ledger,
then charge the complete serialized archive at the actual field count. -/
noncomputable section
namespace NarrowGroupedArchiveRateCm

open Filter BitTape BitXCode BitYCost BitYBackend
open TreeIO (width tape)
open NarrowGroupedStripChronologyCm (Receipt)
open NarrowGroupedStripRawArchiveCm (RawGroup)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR InitR baseForm allBits formBits)
open GroupedAuxFairCm (group Coefficients)

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6600000

def physicalRoom (N n : ℕ) := WideSetupReplyBoundCm.room N n N N

theorem room_mono {N n Q r : ℕ} (q : Q ≤ N) (s : r ≤ N) :
    WideSetupReplyBoundCm.room N n Q r ≤ physicalRoom N n := by
  have first := Nat.size_le_size q
  have second := Nat.size_le_size s
  unfold physicalRoom WideSetupReplyBoundCm.room WideSetupReplyBoundCm.coefficientRoom allBits formBits
    BitYDigit.bits BitYDigit.span
  gcongr

theorem room_rate {X : ℕ → Type} (n : Cost X) (steps : Rate 0 n) :
    Rate 0 (fun N x=>physicalRoom N (n N x)) :=
  (WideSetupArchiveWidthRateCm.rates n (fun N _=>N) (fun N _=>N) steps Rate.bits Rate.bits).2

structure Sized {N M n count : ℕ} [NeZero N] (header config : List Cell) where
  receipt : Receipt N M n count header config
  countBound : receipt.rows.length ≤ count
  widthBound : ∀ y∈receipt.rows,width y ≤ physicalRoom N n

theorem live {N M n count Q r A D K : ℕ} [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A) (right : Call m (num r) v D)
    (calls : ∀ i,Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (height : M ≤ N) {bits tail : List Bool} {xs : List Coefficients}
    (seen : (group N M n count).read bits=some (some ((Q,r),xs),tail)) :
    ∃ rec : @Sized N M n count _ (tape (ScanReader.buffer (FreshAddressTapeCm.header N M) []))
        (tape (AddressPoolCm.seed N n u)),
      rec.receipt.outcomes=xs.map (SharedRootDrawCm.result (N:=N) (baseForm N n) Q r) ∧
      bits=rec.receipt.coins++tail := by
  have fit := WideSetupReplyBoundCm.replyFits left right calls
  obtain ⟨address,coins,replies,cost,eq,relation,widths,reached⟩ :=
    NarrowGroupArchiveWidthCm.reached_row init left right calls fit seen
  obtain ⟨rest,chosen,drawn⟩ := GroupedAuxReachedLawCm.raw_row seen
  have addressBound := WideSetupArchiveWidthRateCm.accepted_addresses height chosen
  have pool := GroupedAuxReachedLawCm.pool Q r count drawn
  have full : replies.length=count := relation.length_eq.symm.trans (SharedRootDrawCm.pool_consumed pool).2
  let out := LiveSharedPoolCm.idle (SharedSlotTapeCm.header N n Q r u) 0 (LiveSharedPoolCm.archiveRows replies [])
  let room := (Finset.univ : Finset FreshAuxPoolCm.Slot).sup (fun i=>(out i).length)
  let actual : Receipt N M n count _ _ := ⟨_,replies,.live seen,relation,out,address++coins,cost,reached,rfl,room,
    fun i=>Finset.le_sup (f:=fun i=>(out i).length) (Finset.mem_univ i)⟩
  have measured (y : T) (h : y∈replies) : width y ≤ physicalRoom N n := by
    have w := widths y h
    simp only [LiveSharedPoolCm.entry,TreeIO.tape_len,TreeIO.pair_width,TreeIO.nil_width] at w
    exact (show width y ≤ WideSetupReplyBoundCm.room N n Q r by omega).trans (room_mono addressBound.1 addressBound.2)
  exact ⟨⟨actual,full.le,measured⟩,rfl,eq⟩

def rows {N M n count : ℕ} [NeZero N] {header config : List Cell}
    (xs : List (@Sized N M n count _ header config)) := (xs.flatMap fun r=>r.receipt.rows).reverse

theorem combined {N M n count : ℕ} [NeZero N] {header config : List Cell}
    (xs : List (@Sized N M n count _ header config)) :
    (rows xs).length ≤ xs.length*count ∧ ∀ y∈rows xs,width y ≤ physicalRoom N n := by
  constructor
  · unfold rows
    rw [List.length_reverse,List.length_flatMap]
    induction xs with
    | nil=>simp
    | cons x tail ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add x.countBound ih).trans_eq (Nat.add_comm _ _)
  · intro y member
    obtain ⟨r,_,found⟩ := List.mem_flatMap.mp (List.mem_reverse.mp member)
    exact r.widthBound y found

end NarrowGroupedArchiveRateCm

#print axioms NarrowGroupedArchiveRateCm.live
#print axioms NarrowGroupedArchiveRateCm.combined
#print axioms NarrowGroupedArchiveRateCm.room_rate
