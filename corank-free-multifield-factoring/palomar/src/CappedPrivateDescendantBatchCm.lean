/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CappedPrivateDescendantWalkCm

public section

/-! Walk the actual capped augmented private ledger on a working
chronological copy. The original capped ledger is preserved. -/
noncomputable section
namespace CappedPrivateDescendantBatchCm

open BitTape BitXCode
open BitTape.Packing (batch)
open BitTape.Packing.Queue (Reg place)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantWalkCm (Trace context source)
open BitDirectPrivateSlots (Trial)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

abbrev Cap := PrivateArchiveCapMountCm.Tape
abbrev Port := Cap ⊕ (Reg ⊕ Unit)

local instance : DecidableEq Port := Classical.decEq _

@[expose] def bank (m : Store Cap Cell) (walk : Store Reg Cell) (rev : List Cell) : Store Port Cell
  | .inl i => m i
  | .inr (.inl i) => walk i
  | .inr (.inr ()) => rev

@[expose] def archivePort : Port := .inl (.inl PrivateArchiveCapMountCm.ledger)
@[expose] def orderedPort : Port := .inr (.inl .src)
@[expose] def descendantPort : Port := .inr (.inl .rev)

private def scratch : Port := .inr (.inr ())
private def copy := Block.copy archivePort scratch (by nofun)

private def rotateLink : Link Bool Port where
  toSlot | false => some scratch | true => some orderedPort
  fromSlot | .inr (.inr ()) => some false | .inr (.inl .src) => some true | _ => none
  forward := by
    intro i j h
    cases i with
    | false => cases h; rfl
    | true => cases h; rfl
  backward := by
    rintro (_ | (i | u)) b h
    · cases h
    · cases i <;> cases h; rfl
    · cases u; cases h; rfl

private def rotate := rotateLink.subcall PrivateRowChronologyCm.flush

private def walkLink : Link Reg Port where
  toSlot i := some (.inr (.inl i))
  fromSlot | .inr (.inl i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | (_ | _)) i h <;> cases h; rfl

@[expose] def input (m : Store Cap Cell) (N lo hi : ℕ) (ctx : T) (i : ℕ) (ledger : List Cell) : Store Port Cell :=
  bank m (place (context N lo hi ctx i) [] ledger) []

@[expose] def output (m : Store Cap Cell) (N lo hi : ℕ) (ctx : T) (i : ℕ)
    (ledger : List Cell) : Store Port Cell :=
  bank m (place (context N lo hi ctx i) [] ledger) []

def block (P : Draw.Block Pair.Port) (field : T) :=
  (copy.seq rotate).draw.seq (walkLink.drawSub (CappedPrivateDescendantWalkCm.block P field))

@[expose] def loadPrice {N : ℕ} (rows : List (Row N)) := 3 * (source rows).length + 4 + 1 + ((source rows).length + 1)

private theorem load {N : ℕ} (m : Store Cap Cell) (lo hi : ℕ) (ctx : T) (i : ℕ)
    (rows : List (Row N)) (ledger : List Cell)
    (saved : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rows.map fun row => FullPrivateParityCm.augmented row.retained)).reverse) :
    (copy.seq rotate).Exec (input m N lo hi ctx i ledger)
      (bank m (place (context N lo hi ctx i) (source rows) ledger) []) (loadPrice rows) := by
  let c := context N lo hi ctx i
  let before := input m N lo hi ctx i ledger
  let copied := bank m (place c [] ledger) (source rows).reverse
  let ready := bank m (place c (source rows) ledger) []
  have shape : PrivateArchiveCapCm.stream (rows.map fun row => FullPrivateParityCm.augmented row.retained) =
      source rows := by
    simp only [PrivateArchiveCapCm.stream, PrivateArchiveCapCm.encode, source, batch, List.flatMap_map,
      Row.archive, PrivateCompletionMaskCm.record]
  have pending : before archivePort = (source rows).reverse := saved.trans (congrArg _ shape)
  have transfer : copy.Exec before copied (3*(source rows).length+4) := by
    have x := Block.copy_exec archivePort scratch (by nofun) (m := before) (s := copied) pending rfl rfl
      (by
        rintro (_ | (j | u)) h
        · rfl
        · rfl
        · cases u
          exact (h rfl).elim)
    simpa only [copy, List.length_reverse] using x
  have ordered := rotateLink.subrun (PrivateRowChronologyCm.flush_exec (source rows) [])
    (m := copied) (s := ready)
    (by intro i; cases i <;> rfl)
    (by
      intro i
      cases i with
      | false => rfl
      | true => exact List.append_nil _)
    (by
      rintro (_ | (j | u)) h
      · rfl
      · cases j <;> first | rfl | cases h
      · cases u; cases h)
  exact transfer.seq ordered

/-- Run the actual short descendant callback on each preserved
full factor list. The tagged result ledger keeps the original ordinals. -/
theorem run {N : ℕ} {P : Draw.Block Pair.Port} {src : Trial N}
    (m : Store Cap Cell) (field ctx : T) (lo hi Q r C W : ℕ) (pos : 0 < N)
    (fieldRead : BitYCost.Call field ctx (.pair (num Q) (num r)) C)
    (serve : Private.Entry.Served P ctx N W src)
    {i : ℕ} {rows : List (Row N)} {receipts : List T} {coins tail : List Bool} {work : ℕ}
    (trace : Trace field ctx lo hi Q r C W src i rows receipts coins tail work) (ledger : List Cell)
    (saved : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rows.map fun row => FullPrivateParityCm.augmented row.retained)).reverse) :
    ∃ used, coins = used ++ tail ∧
      (block P field).Exec (input m N lo hi ctx i ledger)
        (output m N lo hi ctx (i+rows.length) ((batch id receipts).reverse ++ ledger)) used
        (loadPrice rows + 1 + (work+1)) := by
  have opened := load m lo hi ctx i rows ledger saved
  obtain ⟨used, suffix, walked⟩ :=
    CappedPrivateDescendantWalkCm.run field ctx lo hi Q r C W pos fieldRead serve trace ledger
  have run := walkLink.drawRun walked
    (m := bank m (place (context N lo hi ctx i) (source rows) ledger) [])
    (s := output m N lo hi ctx (i+rows.length) ((batch id receipts).reverse ++ ledger))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | u)) h
      · rfl
      · cases h
      · cases u; rfl)
  exact ⟨used, suffix, by simpa only [block, List.nil_append] using opened.draw.seq run⟩

end CappedPrivateDescendantBatchCm

#print axioms CappedPrivateDescendantBatchCm.run
