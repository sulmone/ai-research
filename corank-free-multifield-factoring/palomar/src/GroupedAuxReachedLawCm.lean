/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GroupedAuxFairCm
public import GroupedAuxPoolCm

@[expose] public section

/-! Interpret one actual group on the same reached fair prefix. Each
raw coefficient draw is evaluated once by the ordinary field guard. -/
noncomputable section
namespace GroupedAuxReachedLawCm

open BitTape BitXCode BitYCost
open FairStoppedSuffix.Reader
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (InitR Strong OutcomeR baseForm)
open GroupedAuxFairCm (words group Coefficients)

set_option maxRecDepth 31000
set_option maxHeartbeats 4900000

theorem pool {N n : ℕ} [NeZero N] (Q r count : ℕ)
    {bits rest : List Bool} {xs : List Coefficients}
    (draws : (FreshAuxPaidPoolCm.pool (words N n) count).read bits=some (xs,rest)) :
    SharedRootDrawCm.poolRun (N:=N) (baseForm N n) Q r count bits =
      some (xs.map (SharedRootDrawCm.result (N:=N) (baseForm N n) Q r),rest) := by
  induction count generalizing bits rest xs with
  | zero =>
    have pair : ([],bits)=(xs,rest) := Option.some.inj draws
    cases pair
    rfl
  | succ count ih =>
    rw [FreshAuxPaidPoolCm.pool,execute_bind] at draws
    cases first : (words N n).read bits with
    | none => simp [first] at draws
    | some pair =>
      obtain ⟨a,tail⟩ := pair
      rw [first] at draws
      simp only [execute_bind] at draws
      cases later : (FreshAuxPaidPoolCm.pool (words N n) count).read tail with
      | none => simp [later] at draws
      | some pair =>
        obtain ⟨ws,suffix⟩ := pair
        rw [later] at draws
        have shape : (a::ws,suffix)=(xs,rest) := Option.some.inj draws
        cases shape
        have value := ih later
        have firstRun : RoughDyadicCoefficientCursor.run (SharedRootDrawCm.noise N) N.size
            (n+2) bits=some (a,tail) := by
          simpa only [words,RoughDyadicCoefficientCursor.read_eq] using first
        simp [SharedRootDrawCm.poolRun,SharedRootDrawCm.slotRun,firstRun,value]

theorem raw_row {N M n count Q r : ℕ} [NeZero N]
    {bits tail : List Bool} {xs : List Coefficients}
    (seen : (group N M n count).read bits = some (some ((Q,r),xs),tail)) :
    ∃ rest, (FreshAddressTapeCm.reader N M).read bits=some (.row (Q,r),rest) ∧
      (FreshAuxPaidPoolCm.pool (words N n) count).read rest=some (xs,tail) := by
  rw [group,execute_bind] at seen
  cases address : (FreshAddressTapeCm.reader N M).read bits with
  | none => simp [address] at seen
  | some pair =>
    obtain ⟨out,rest⟩ := pair
    rw [address] at seen
    cases out with
    | failed => cases seen
    | factor d ok => cases seen
    | row a =>
      simp only [execute_bind] at seen
      cases read : (FreshAuxPaidPoolCm.pool (words N n) count).read rest with
      | none => simp [read] at seen
      | some pair =>
        obtain ⟨ws,last⟩ := pair
        rw [read] at seen
        have result : (some (a,ws),last)=(some ((Q,r),xs),tail) := Option.some.inj seen
        cases result
        exact ⟨rest,rfl,read⟩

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
      AddressPoolCm.block.Exec
        (GroupedAuxPoolCm.activated
          (TreeIO.tape (ScanReader.buffer (FreshAddressTapeCm.header N M) []))
          (TreeIO.tape (AddressPoolCm.seed N n u)) count)
        (LiveSharedPoolCm.idle (SharedSlotTapeCm.header N n Q r u) 0
          (LiveSharedPoolCm.archiveRows replies []))
        (address++coins) cost := by
  obtain ⟨_,chosen,draws⟩ := raw_row seen
  obtain ⟨address,coins,replies,eq,relation,run⟩ :=
    AddressPoolCm.row_exec init left right calls fit chosen (pool Q r count draws)
  rw [←GroupedAuxPoolCm.addressed] at run
  exact ⟨address,coins,replies,_,eq,relation,run⟩

end GroupedAuxReachedLawCm

#print axioms GroupedAuxReachedLawCm.reached_row
