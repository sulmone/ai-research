/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CappedPrivateDescendantDemandCm

public section

/-! Feed the actual capped descendant ledger to the first-band
request Survey on a copy, retaining its original row receipts. -/
noncomputable section
namespace CappedPrivateFirstBandCm

open BitTape BitXCode
open BitTape.Packing
open TreeIO (width tape)
open BitDirectPrivateSlots (Trial)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantWalkCm (Trace)
open CappedPrivateDescendantDemandCm (Record frame info requests)

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2250000

abbrev Base := CappedPrivateDescendantBatchCm.Port
abbrev Port := Base ⊕ (Once.Port ⊕ Unit)

local instance : DecidableEq Port := Classical.decEq _

@[expose] def ledger : Port := .inl CappedPrivateDescendantBatchCm.descendantPort
private def scratch : Port := .inr (.inr ())
@[expose] def requestTape : Port := .inr (.inl .out)
@[expose] def headerTape : Port := .inr (.inl .x)

def bank (m : Store Base Cell) (survey : Store Once.Port Cell) (rev : List Cell) : Store Port Cell
  | .inl i => m i
  | .inr (.inl i) => survey i
  | .inr (.inr ()) => rev

@[expose] def header := tape (Survey.state .nil 0 0)

def input (m : Store Base Cell) : Store Port Cell := bank m (Once.bank header []) []

def output {N : ℕ} (m : Store Base Cell) (lo hi : ℕ) (tagged : List (Record N)) : Store Port Cell :=
  bank m (Once.bank (tape (info lo hi tagged).h) (Survey.records (requests lo hi tagged) 0)) []

theorem request_tape {N : ℕ} (m : Store Base Cell) (lo hi : ℕ) (tagged : List (Record N)) :
    output m lo hi tagged requestTape = Survey.records (requests lo hi tagged) 0 := by rfl

theorem header_tape {N : ℕ} (m : Store Base Cell) (lo hi : ℕ) (tagged : List (Record N)) :
    output m lo hi tagged headerTape = tape (info lo hi tagged).h := by rfl

private def rotateLink : Link Bool Port where
  toSlot | false => some scratch | true => some requestTape
  fromSlot | .inr (.inr ()) => some false | .inr (.inl .out) => some true | _ => none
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

private def surveyLink : Link Once.Port Port where
  toSlot i := some (.inr (.inl i))
  fromSlot | .inr (.inl i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | (_ | _)) i h <;> cases h; rfl

private def save := Block.copy ledger scratch (by nofun)
private def rotate := rotateLink.subcall PrivateRowChronologyCm.flush
private def survey := surveyLink.subcall CappedPrivateDescendantDemandCm.survey
def project := (save.seq rotate).seq survey

@[expose] def projectionPrice {N : ℕ} (lo hi limit : ℕ) (tagged : List (Record N)) :=
  3 * (batch (frame lo hi) tagged).length + 4 + 1 + ((batch (frame lo hi) tagged).length + 1) +
    1 + CappedPrivateDescendantDemandCm.price limit tagged

theorem project_run {N : ℕ} (m : Store Base Cell) (lo hi limit : ℕ) (tagged : List (Record N))
    (saved : m CappedPrivateDescendantBatchCm.descendantPort = (batch (frame lo hi) tagged).reverse)
    (room : 10 ≤ limit) (count : tagged.length.size ≤ limit)
    (fits : ∀ r ∈ tagged, width (frame lo hi r) ≤ limit ∧ Survey.wr (PrivateDescendantTagsCm.keys lo hi r.2) ≤ limit) :
    project.Exec (input m) (output m lo hi tagged) (projectionPrice lo hi limit tagged) := by
  let source := batch (frame lo hi) tagged
  let first := bank m (Once.bank header []) source.reverse
  let ordered := bank m (Once.bank header source) []
  have copied : save.Exec (input m) first (3*source.length+4) := by
    have run := Block.copy_exec ledger scratch (by nofun) (m := input m) (s := first)
      (a := source.reverse) saved rfl rfl (by
        rintro (_ | (_ | u)) h
        · rfl
        · rfl
        · cases u
          exact (h rfl).elim)
    simpa only [save, List.length_reverse] using run
  have flipped := rotateLink.subrun (PrivateRowChronologyCm.flush_exec source []) (m := first) (s := ordered)
    (by intro i; cases i <;> rfl) (by
      intro i
      cases i with
      | false => rfl
      | true => exact List.append_nil _) (by
      rintro (_ | (i | u)) h
      · rfl
      · cases i <;> first | rfl | cases h
      · cases u; cases h)
  have written := surveyLink.subrun (CappedPrivateDescendantDemandCm.run lo hi tagged limit room count fits)
    (m := ordered) (s := output m lo hi tagged) (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | u)) h
      · rfl
      · cases h
      · cases u; rfl)
  exact (copied.seq flipped).seq written

private def batchLink : Link Base Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

def block (P : Draw.Block Pair.Port) (field : T) : Draw.Block Port :=
  (batchLink.drawSub (CappedPrivateDescendantBatchCm.block P field)).seq project.draw

/-- The actual capped rows, checked descendants, and numbered
first-band demands are one reached physical stage. -/
theorem run {N : ℕ} {P : Draw.Block Pair.Port} {src : Trial N}
    (m : Store PrivateArchiveCapMountCm.Tape Cell) (field ctx : T) (lo hi Q r C W limit : ℕ)
    (pos : 0 < N) (read : BitYCost.Call field ctx (.pair (num Q) (num r)) C)
    (serve : Private.Entry.Served P ctx N W src)
    {rows : List (Row N)} {receipts : List T} {coins tail : List Bool} {work : ℕ}
    (trace : Trace field ctx lo hi Q r C W src 0 rows receipts coins tail work)
    (source : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rows.map fun row => FullPrivateParityCm.augmented row.retained)).reverse)
    (room : 10 ≤ limit) (count : receipts.length.size ≤ limit)
    (fits : ∀ r : Record N, frame lo hi r ∈ receipts →
      width (frame lo hi r) ≤ limit ∧ Survey.wr (PrivateDescendantTagsCm.keys lo hi r.2) ≤ limit) :
    let start := CappedPrivateDescendantBatchCm.input m N lo hi ctx 0 []
    let after := CappedPrivateDescendantBatchCm.output m N lo hi ctx rows.length (batch id receipts).reverse
    ∃ (tagged : List (Record N)) (used : List Bool),
      receipts = tagged.map (frame lo hi) ∧ tagged.map Prod.fst = List.range' 0 rows.length ∧
      coins = used ++ tail ∧
      (block P field).Exec (input start) (output after lo hi tagged) used
        (CappedPrivateDescendantBatchCm.loadPrice rows + 1 + (work+1) + 1 +
          projectionPrice lo hi limit tagged) := by
  intro start after
  obtain ⟨tagged, shape, ordinal⟩ := CappedPrivateDescendantDemandCm.recorded trace
  obtain ⟨used, suffix, stage⟩ :=
    CappedPrivateDescendantBatchCm.run m field ctx lo hi Q r C W pos read serve trace [] source
  have reached := batchLink.drawRun stage (m := input start) (s := input after)
    (fun _ => rfl) (by intro i; simp only [input, bank, Link.get, batchLink, after, Nat.zero_add, List.append_nil])
    (by
      rintro (_ | j) h
      · cases h
      · cases j <;> rfl)
  have saved : after CappedPrivateDescendantBatchCm.descendantPort = (batch (frame lo hi) tagged).reverse := by
    change (batch id receipts).reverse = (batch (frame lo hi) tagged).reverse
    rw [shape]
    simp only [batch, List.flatMap_map, id_eq]
  have len := congrArg List.length shape
  simp only [List.length_map] at len
  have fresh := project_run after lo hi limit tagged saved room (len ▸ count)
    (by intro r h; apply fits r; rw [shape]; exact List.mem_map_of_mem (f := frame lo hi) h)
  exact ⟨tagged, used, shape, ordinal, suffix, by simpa only [block, List.append_nil] using reached.seq fresh.draw⟩

end CappedPrivateFirstBandCm

#print axioms CappedPrivateFirstBandCm.run
