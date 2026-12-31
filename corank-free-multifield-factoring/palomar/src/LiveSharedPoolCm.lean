module

public import SharedSlotTapeCm
public import BitTapePackWire
import all BitTapePackWire

public section

/-! Run the live coefficient observer once per field counter mark.
Keep the same serialized header and store the replies newest first. -/
noncomputable section
namespace LiveSharedPoolCm

open BitTape BitXCode BitYCost
open BitTape.ScanReader (state waiting buffer)
open BitTape.Packing
open BitTape.Packing.Wire
open BitYSetup.Field (InitR Strong OutcomeR baseForm)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open SharedRootDrawCm (poolRun slotRun slotBits)

abbrev Tape := Pair.Port ⊕ Option Bool

@[expose] def stored (s : Store Pair.Port Cell) (header : T) (n : ℕ) (archive : List Cell) : Store Tape Cell
  | .inl i => s i
  | .inr none => Arena.tally n
  | .inr (some false) => TreeIO.tape (buffer header [])
  | .inr (some true) => archive

@[expose] def idle (header : T) (n : ℕ) (archive : List Cell) :=
  stored (fun _ => []) header n archive

private def copy := Block.copy (.inr (some false) : Tape) (.inl .x) (by decide)

private def arm := Order.Control.one (fun (_ : View Tape Cell) i =>
  match i with
  | .inr none => .pop
  | .inl .second => .push (.bit true)
  | _ => .stay)

private def slotLink : Link Pair.Port Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i port h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def archiveLink : Link Once.Port Tape where
  toSlot | .x => some (.inl .x) | .out => some (.inr (some true))
  fromSlot | .inl .x => some .x | .inr (some true) => some .out | _ => none
  forward := by intro i port h; cases i <;> cases h <;> rfl
  backward := by
    rintro (port | (_ | right)) i h
    · cases port <;> cases h; rfl
    · cases h
    · cases right <;> cases h; rfl

def lap :=
  ((copy.seq arm).draw.seq (slotLink.drawSub SharedSlotTapeCm.block)).seq
    (((archiveLink.subcall Cat.block).seq (Block.clear (.inl .arg))).draw)

def block := lap.again (.inr none)

@[expose] def entry (row : T) := TreeIO.tape (.pair row .nil)

@[expose] def stageFee (header row : T) (used : List Bool) (fee : ℕ) :=
  3 * (TreeIO.tape (buffer header [])).length + 4 + 1 + 1 + 1 + fee + 1 +
    (2 * (entry row).length + 2 + 1 + (bits used.reverse).length + 2)

theorem lap_exec (header row : T) (n : ℕ) (used : List Bool) (archive : List Cell) {fee : ℕ}
    (run : SharedSlotTapeCm.block.Exec (waiting header []) (state used (.pair row .nil) false) used fee) :
    lap.Exec (idle header (n + 1) archive) (idle header n (entry row ++ archive)) used
      (stageFee header row used fee) := by
  let init := Pair.setup (TreeIO.tape (buffer header [])) [] [] []
  have copied := Block.copy_exec (m := idle header (n + 1) archive)
    (s := stored init header (n + 1) archive) (a := TreeIO.tape (buffer header []))
    (.inr (some false) : Tape) (.inl .x) (by decide) rfl rfl rfl (by
      rintro (port | (_ | tag)) outside
      · cases port <;> first | rfl | exact (outside rfl).elim
      · rfl
      · cases tag <;> rfl)
  have armed : arm.Exec (stored init header (n + 1) archive) (stored (waiting header []) header n archive) 1 := by
    apply Order.Control.exec
    rintro (port | (gate | group))
    · cases port <;> rfl
    · rfl
    · cases group <;> rfl
  have draw := slotLink.drawRun run (m := stored (waiting header []) header n archive)
    (s := stored (state used (.pair row .nil) false) header n archive)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | tag)) h
      · cases h
      · rfl
      · cases tag <;> rfl)
  let joined := entry row ++ archive
  let clear := stored (Pair.setup [] (bits used.reverse) [] []) header n joined
  have appended := archiveLink.subrun (Cat.exec (entry row) archive)
    (m := stored (state used (.pair row .nil) false) header n archive) (s := clear)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (port | (_ | other)) h
      · cases port <;> first | rfl | cases h
      · rfl
      · cases other <;> first | rfl | cases h)
  have wiped := Block.clear_exec (.inl .arg : Tape) (m := clear)
    (s := idle header n joined) (a := bits used.reverse) rfl rfl (by
      rintro (port | (_ | tag)) h
      · cases port <;> first | rfl | exact (h rfl).elim
      · rfl
      · cases tag <;> rfl)
  have exactRun := ((copied.seq armed).draw.seq draw).seq (appended.seq wiped).draw
  rw [List.nil_append, List.append_nil] at exactRun
  exact exactRun.mono (by unfold stageFee; omega)

@[expose] def archiveRows (rows : List T) (prior : List Cell) :=
  rows.reverse.flatMap entry ++ prior

@[expose] def lapLimit (header : T) (W cap fee : ℕ) :=
  3 * (TreeIO.tape (buffer header [])).length + 2 * W + cap + fee + 30

@[expose] def price (N n Q r A D K W fields : ℕ) (u : T) :=
  fields * lapLimit (SharedSlotTapeCm.header N n Q r u) W (slotBits N n)
    (SharedSlotTapeCm.price N n Q r A D K W u) + 1

private theorem pool_travel {N n Q r A D K W fields : ℕ} [NeZero N] {u m v : T}
    (init : InitR n (baseForm N n) u) (left : Call u (num Q) m A)
    (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (width : SharedSlotTapeCm.ReplyFits N n Q r A D K u W) (archive : List Cell)
    {bits tail : List Bool} {outs : List (Outcome N (Accepted n))}
    (hit : poolRun (baseForm N n) Q r fields bits = some (outs, tail)) :
    ∃ used rows, bits = used ++ tail ∧ List.Forall₂ (OutcomeR N (Strong n)) outs rows ∧
      let h := SharedSlotTapeCm.header N n Q r u
      lap.Travel (.inr none) (idle h fields archive) (idle h 0 (archiveRows rows archive)) used
        (fields * lapLimit h W (slotBits N n) (SharedSlotTapeCm.price N n Q r A D K W u)) := by
  induction fields generalizing archive outs bits with
  | zero =>
    cases hit
    refine ⟨[], [], rfl, .nil, ?_⟩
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
        obtain ⟨other, rows, splitRest, records, finished⟩ := ih (entry y ++ archive) remaining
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
        refine ⟨head ++ other, y :: rows, by rw [split, splitRest, List.append_assoc], .cons record records, ?_⟩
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
      let h := SharedSlotTapeCm.header N n Q r u
      block.Exec (idle h fields archive) (idle h 0 (archiveRows rows archive)) used
        (price N n Q r A D K W fields u) := by
  obtain ⟨used, rows, split, records, run⟩ := pool_travel init left right calls width archive hit
  exact ⟨used, rows, split, records, run.exit rfl⟩

end LiveSharedPoolCm

#print axioms LiveSharedPoolCm.lap_exec
#print axioms LiveSharedPoolCm.pool_exec
