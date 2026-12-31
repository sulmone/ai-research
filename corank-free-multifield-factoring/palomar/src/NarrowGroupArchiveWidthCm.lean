/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GroupedAuxReachedLawCm
public import Batteries.Tactic.OpenPrivate
import all AddressPoolCm
import all LiveSharedPoolCm
import all BandCandidateStreamCm

@[expose] public section

/-! Preserve each actual accepted-row width through the shared field
pool, its reached address, and the original grouped fair reader. -/
noncomputable section
namespace NarrowGroupArchiveWidthCm

open BitTape BitXCode BitYCost
open BitTape.ScanReader (state waiting buffer)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (InitR Strong OutcomeR baseForm)
open GroupedAuxFairCm (group Coefficients)
open SharedRootDrawCm (poolRun slotRun slotBits)
open LiveSharedPoolCm (Tape idle stored entry lap lap_exec stageFee archiveRows lapLimit price block)
open private flag stop from AddressPoolCm

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 7300000

private theorem pool_travel {N n Q r A D K W fields : ℕ} [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (width : SharedSlotTapeCm.ReplyFits N n Q r A D K u W) (archive : List Cell)
    {bits tail : List Bool} {outs : List (Outcome N (Accepted n))}
    (hit : poolRun (baseForm N n) Q r fields bits = some (outs, tail)) :
    ∃ used rows, bits = used ++ tail ∧ List.Forall₂ (OutcomeR N (Strong n)) outs rows ∧
      (∀ y∈rows,(entry y).length≤W) ∧
      let h := SharedSlotTapeCm.header N n Q r u
      lap.Travel (.inr none) (idle h fields archive) (idle h 0 (archiveRows rows archive)) used
        (fields * lapLimit h W (slotBits N n) (SharedSlotTapeCm.price N n Q r A D K W u)) := by
  induction fields generalizing archive outs bits with
  | zero =>
    cases hit
    refine ⟨[], [], rfl, .nil, by simp, ?_⟩
    simp only [archiveRows, List.reverse_nil, List.flatMap_nil, List.nil_append, Nat.zero_mul]
    exact Draw.Runs.refl _ _
  | succ fields ih =>
    simp only [poolRun] at hit
    cases first : slotRun (N := N) (baseForm N n) Q r bits with
    | none => simp [first] at hit
    | some result =>
      obtain ⟨o, rest⟩ := result
      cases remaining : poolRun (N := N) (baseForm N n) Q r fields rest with
      | none => simp [first, remaining] at hit
      | some results =>
        obtain ⟨os, last⟩ := results
        simp only [first, remaining, Option.bind_some, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hit
        obtain ⟨rfl, rfl⟩ := hit
        let h := SharedSlotTapeCm.header N n Q r u
        obtain ⟨head, y, split, taken, record, fits, read⟩ :=
          SharedSlotTapeCm.slot_exec init left right calls width first
        obtain ⟨other, rows, splitRest, records, widths, finished⟩ := ih (entry y ++ archive) remaining
        have firstLap := lap_exec h y fields head archive read
        have ready : idle h (fields + 1) archive (.inr none) ≠ [] := by
          simp [idle, stored, Arena.tally]
        have carry := (firstLap.travel (i := .inr none) ready).trans finished
        have paid : stageFee h y head (SharedSlotTapeCm.price N n Q r A D K W u) + 2 ≤
            lapLimit h W (slotBits N n) (SharedSlotTapeCm.price N n Q r A D K W u) := by
          have encoded : (entry y).length ≤ W := by simpa only [entry, TreeIO.tape_len] using fits
          have exactBits : (BitTape.bits head.reverse).length = head.length := by simp [BitTape.bits]
          unfold stageFee lapLimit
          omega
        have joined : archiveRows rows (entry y ++ archive) = archiveRows (y :: rows) archive := by
          simp [archiveRows, List.append_assoc]
        rw [joined] at carry
        have retained : ∀ a∈y::rows,(entry a).length≤W := by
          intro a inside
          rcases List.mem_cons.mp inside with here|later
          · subst a
            simpa only [entry,TreeIO.tape_len] using fits
          · exact widths a later
        refine ⟨head ++ other, y :: rows, by rw [split, splitRest, List.append_assoc], .cons record records, retained, ?_⟩
        dsimp only [h] at carry paid
        apply carry.mono
        rw [Nat.succ_mul]
        omega

theorem pool_exec {N n Q r A D K W fields : ℕ} [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (width : SharedSlotTapeCm.ReplyFits N n Q r A D K u W) (archive : List Cell)
    {bits tail : List Bool} {outs : List (Outcome N (Accepted n))}
    (hit : poolRun (baseForm N n) Q r fields bits = some (outs, tail)) :
    ∃ used rows, bits = used ++ tail ∧ List.Forall₂ (OutcomeR N (Strong n)) outs rows ∧
      (∀ y∈rows,(entry y).length≤W) ∧
      let h := SharedSlotTapeCm.header N n Q r u
      block.Exec (idle h fields archive) (idle h 0 (archiveRows rows archive)) used
        (price N n Q r A D K W fields u) := by
  obtain ⟨used, rows, split, records, widths, run⟩ := pool_travel init left right calls width archive hit
  exact ⟨used, rows, split, records, widths, run.exit rfl⟩

theorem row_exec {N n M A D K W fields Q r : ℕ} [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (fit : SharedSlotTapeCm.ReplyFits N n Q r A D K u W)
    {bits rest tail : List Bool} {outs : List (Outcome N (Accepted n))}
    (chosen : (FreshAddressTapeCm.reader N M).read bits = some (.row (Q,r), rest))
    (pool : SharedRootDrawCm.poolRun (baseForm N n) Q r fields rest = some (outs, tail)) :
    ∃ address coins vrows, bits = (address ++ coins) ++ tail ∧
      List.Forall₂ (OutcomeR N (Strong n)) outs vrows ∧
      (∀ y∈vrows,(entry y).length≤W) ∧
      AddressPoolCm.block.Exec (AddressPoolCm.bank (waiting (FreshAddressTapeCm.header N M) []) (AddressPoolCm.seed N n u) fields [])
        (LiveSharedPoolCm.idle (SharedSlotTapeCm.header N n Q r u) 0
          (LiveSharedPoolCm.archiveRows vrows [])) (address ++ coins)
        (FreshAddressTapeCm.price N M + 1 +
          AddressPoolCm.preparePrice (FreshAddressTapeCm.answer (Outcome.row (Q,r) : Outcome N (ℕ × ℕ)))
            (AddressPoolCm.seed N n u) (buffer (SharedSlotTapeCm.header N n Q r u) []) true address + 1 +
          (3 + 1 + LiveSharedPoolCm.price N n Q r A D K W fields u + 2)) := by
  obtain ⟨address, split, _, addrRun⟩ := AddressPoolCm.mounted_address n fields u chosen
  obtain ⟨coins, answers, exactPool, records, widths, fieldRun⟩ :=
    pool_exec init left right calls fit [] pool
  let mid := AddressPoolCm.bank (Pair.setup [] [] [] (Compact.bin 1))
    (buffer (SharedSlotTapeCm.header N n Q r u) []) fields []
  let blank := LiveSharedPoolCm.idle (SharedSlotTapeCm.header N n Q r u) fields []
  have wipe := Block.clear_exec (.inl .second : Tape) (m := mid) (s := blank)
    (a := Compact.bin 1) rfl rfl (by
      rintro (port | (_ | b)) other
      · cases port <;> first | rfl | exact (other rfl).elim
      · rfl
      · cases b <;> rfl)
  have ahead := wipe.draw.seq fieldRun
  rw [List.nil_append] at ahead
  have next := Draw.Block.choose_yes (D := stop) (cond := flag) rfl ahead
  have whole := addrRun.seq next
  exact ⟨address, coins, answers, by rw [split, exactPool, List.append_assoc], records, widths, whole⟩

theorem reached_row {N n M A D K W count Q r : ℕ} [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (fit : SharedSlotTapeCm.ReplyFits N n Q r A D K u W)
    {bits tail : List Bool} {xs : List Coefficients}
    (seen : (group N M n count).read bits=some (some ((Q,r),xs),tail)) :
    ∃ address coins replies cost, bits=(address++coins)++tail ∧
      List.Forall₂ (OutcomeR N (Strong n))
        (xs.map (SharedRootDrawCm.result (N:=N) (baseForm N n) Q r)) replies ∧
      (∀ y∈replies,(entry y).length≤W) ∧
      AddressPoolCm.block.Exec
        (GroupedAuxPoolCm.activated
          (TreeIO.tape (ScanReader.buffer (FreshAddressTapeCm.header N M) []))
          (TreeIO.tape (AddressPoolCm.seed N n u)) count)
        (LiveSharedPoolCm.idle (SharedSlotTapeCm.header N n Q r u) 0
          (LiveSharedPoolCm.archiveRows replies []))
        (address++coins) cost := by
  obtain ⟨_,chosen,draws⟩ := GroupedAuxReachedLawCm.raw_row seen
  obtain ⟨address,coins,replies,eq,relation,widths,run⟩ :=
    row_exec init left right calls fit chosen (GroupedAuxReachedLawCm.pool Q r count draws)
  rw [←GroupedAuxPoolCm.addressed] at run
  exact ⟨address,coins,replies,_,eq,relation,widths,run⟩

end NarrowGroupArchiveWidthCm

#print axioms NarrowGroupArchiveWidthCm.pool_exec
#print axioms NarrowGroupArchiveWidthCm.reached_row
