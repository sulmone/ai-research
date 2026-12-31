module

public import RetimedMainNoiseSlotCm
public import LiveSharedPoolCm
public import Wave3GPrivateTenMainInputs
public import Batteries.Tactic.OpenPrivate
import all SharedSlotTapeCm
import all LiveSharedPoolCm
import all FreshAddressTapeCm

@[expose] public section

/-! Use the unchanged live field-pool machine with the Main coefficient
width in its actual header. Its reached archive reflects that same law. -/
noncomputable section
namespace RetimedMainNoisePoolCm

open BitTape BitXCode BitYCost
open BitYSetup.Field (InitR Strong OutcomeR baseForm)
open RoughInitializedSetupPacket (Accepted finish)
open MainInternalChildLoop (Outcome)
open RetimedMainNoiseSlotCm (slotRun slotBits)
open LiveSharedPoolCm (Tape idle archiveRows lapLimit stageFee entry lap)

set_option autoImplicit false
set_option maxRecDepth 25500
set_option maxHeartbeats 3100000

def poolRun {N n : ℕ} [NeZero N] (σ : ℕ) (base : ℕ → ℕ → FieldIncidences.Form (n+2))
    (Q r : ℕ) : ℕ → List Bool → Option (List (Outcome N (Accepted n)) × List Bool)
  | 0, bits => some ([],bits)
  | s+1, bits => (slotRun σ base Q r bits).bind fun (out,rest) =>
      (poolRun σ base Q r s rest).map fun (outs,tail) => (out::outs,tail)

theorem pool_rows {σ N n Q r s : ℕ} [NeZero N]
    {base : ℕ → ℕ → FieldIncidences.Form (n+2)}
    {outs : List (Outcome N (Accepted n))} {bits tail : List Bool}
    (hit : poolRun σ base Q r s bits = some (outs,tail)) :
    ∀ a, Outcome.row a ∈ outs → a.Q=Q ∧ a.r=r ∧
      PhysicalFieldSetup.ValidField (N:=N) Q r (base Q r) a.coefficients a.field := by
  induction s generalizing bits outs with
  | zero => cases hit; simp
  | succ s ih =>
    unfold poolRun at hit
    cases first : slotRun (N:=N) σ base Q r bits with
    | none => simp [first] at hit
    | some pair =>
      obtain ⟨out, rest⟩ := pair
      cases later : poolRun (N:=N) σ base Q r s rest with
      | none => simp [first,later] at hit
      | some pair =>
        obtain ⟨more,last⟩ := pair
        simp only [first, Option.bind_some, later, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        intro a present
        rcases List.mem_cons.mp present with here | there
        · subst out
          obtain ⟨xs, _, completed⟩ := RetimedMainNoiseSlotCm.slot_reached first
          unfold SharedRootDrawCm.result finish at completed
          cases actual : PhysicalFieldSetup.run (N:=N) Q r (base Q r) xs with
          | failed => simp [actual] at completed
          | factor p good => simp [actual] at completed
          | row F =>
            have eq : a = ⟨Q,r,xs,F⟩ := Outcome.row.inj (N:=N) (by simpa [actual] using completed)
            subst a
            exact ⟨rfl,rfl,PhysicalFieldSetup.returned _ _ _ _ _ actual⟩
        · exact ih later a there

theorem length_eq {σ N n Q r s : ℕ} [NeZero N]
    {base : ℕ → ℕ → FieldIncidences.Form (n+2)}
    {outs : List (Outcome N (Accepted n))} {bits tail : List Bool}
    (hit : poolRun σ base Q r s bits = some (outs,tail)) : outs.length=s := by
  induction s generalizing bits outs with
  | zero => cases hit; rfl
  | succ s ih =>
    unfold poolRun at hit
    cases first : slotRun (N:=N) σ base Q r bits with
    | none => simp [first] at hit
    | some pair =>
      obtain ⟨out, rest⟩ := pair
      cases later : poolRun (N:=N) σ base Q r s rest with
      | none => simp [first,later] at hit
      | some pair =>
        obtain ⟨more,last⟩ := pair
        simp only [first, Option.bind_some, later, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        rw [List.length_cons, ih later]

def price (σ N n Q r A D K W fields : ℕ) (u : T) :=
  fields * lapLimit (RetimedMainNoiseSlotCm.header σ N n Q r u) W (slotBits σ N n)
    (RetimedMainNoiseSlotCm.price σ N n Q r A D K W u) + 1

private theorem pool_travel {σ N n Q r A D K W fields : ℕ} [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (width : RetimedMainNoiseSlotCm.ReplyFits σ N n Q r A D K u W) (archive : List Cell)
    {bits tail : List Bool} {outs : List (Outcome N (Accepted n))}
    (hit : poolRun σ (baseForm N n) Q r fields bits = some (outs, tail)) :
    ∃ used rows, bits = used ++ tail ∧ List.Forall₂ (OutcomeR N (Strong n)) outs rows ∧
      let h := RetimedMainNoiseSlotCm.header σ N n Q r u
      lap.Travel (.inr none) (idle h fields archive) (idle h 0 (archiveRows rows archive)) used
        (fields * lapLimit h W (slotBits σ N n) (RetimedMainNoiseSlotCm.price σ N n Q r A D K W u)) := by
  induction fields generalizing archive outs bits with
  | zero =>
    cases hit
    refine ⟨[], [], rfl, .nil, ?_⟩
    simp only [archiveRows, List.reverse_nil, List.flatMap_nil, List.nil_append, Nat.zero_mul]
    exact Draw.Runs.refl _ _
  | succ fields ih =>
    simp only [poolRun] at hit
    cases first : slotRun (N := N) σ (baseForm N n) Q r bits with
    | none => simp [first] at hit
    | some result =>
      obtain ⟨o, rest⟩ := result
      cases remaining : poolRun (N := N) σ (baseForm N n) Q r fields rest with
      | none => simp [first, remaining] at hit
      | some results =>
        obtain ⟨os, last⟩ := results
        simp only [first, remaining, Option.bind_some, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hit
        obtain ⟨rfl, rfl⟩ := hit
        let h := RetimedMainNoiseSlotCm.header σ N n Q r u
        obtain ⟨head, y, split, taken, record, fits, read⟩ :=
          RetimedMainNoiseSlotCm.slot_exec init left right calls width first
        obtain ⟨other, rows, splitRest, records, finished⟩ := ih (entry y ++ archive) remaining
        have firstLap := LiveSharedPoolCm.lap_exec h y fields head archive read
        have ready : idle h (fields + 1) archive (.inr none) ≠ [] := by
          simp [idle, LiveSharedPoolCm.stored, Arena.tally]
        have carry := (firstLap.travel (i := .inr none) ready).trans finished
        have paid : stageFee h y head (RetimedMainNoiseSlotCm.price σ N n Q r A D K W u) + 2 ≤
            lapLimit h W (slotBits σ N n) (RetimedMainNoiseSlotCm.price σ N n Q r A D K W u) := by
          have encoded : (entry y).length ≤ W := by simpa only [entry, TreeIO.tape_len] using fits
          have exactBits : (BitTape.bits head.reverse).length = head.length := by simp [BitTape.bits]
          unfold stageFee lapLimit
          omega
        have joined : archiveRows rows (entry y ++ archive) = archiveRows (y :: rows) archive := by
          simp [archiveRows, List.append_assoc]
        rw [joined] at carry
        refine ⟨head ++ other, y :: rows, by rw [split, splitRest, List.append_assoc], .cons record records, ?_⟩
        dsimp only [h] at carry paid
        apply carry.mono
        rw [Nat.succ_mul]
        omega

theorem pool_exec {σ N n Q r A D K W fields : ℕ} [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (width : RetimedMainNoiseSlotCm.ReplyFits σ N n Q r A D K u W) (archive : List Cell)
    {bits tail : List Bool} {outs : List (Outcome N (Accepted n))}
    (hit : poolRun σ (baseForm N n) Q r fields bits = some (outs, tail)) :
    ∃ used rows, bits = used ++ tail ∧ List.Forall₂ (OutcomeR N (Strong n)) outs rows ∧
      let h := RetimedMainNoiseSlotCm.header σ N n Q r u
      LiveSharedPoolCm.block.Exec (idle h fields archive) (idle h 0 (archiveRows rows archive)) used
        (price σ N n Q r A D K W fields u) := by
  obtain ⟨used, rows, split, records, run⟩ := pool_travel init left right calls width archive hit
  exact ⟨used, rows, split, records, run.exit rfl⟩

end RetimedMainNoisePoolCm

#print axioms RetimedMainNoisePoolCm.pool_exec
