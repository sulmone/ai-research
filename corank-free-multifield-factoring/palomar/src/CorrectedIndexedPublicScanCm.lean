/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedShellLedgerCm
public import CompactIndexedShellScanCm
import all CompactIndexedSourceScanCm
import all CompactIndexedShellScanCm

public section

/-! Route a reached bounded occurrence scan into the corrected public
ledger. Keep the unread occurrence suffix and the installed setup. -/
noncomputable section
namespace CorrectedIndexedPublicScanCm

open BitTape BitXCode
open TreeIO (tape)
open CompactSourceTemplateCm (Window)
open CorrectedArchiveFrameCm (Request request)

set_option maxHeartbeats 2400000
set_option maxRecDepth 25000

abbrev ScanTape := CompactIndexedSourceScanCm.Port
abbrev Port := ScanTape ⊕ Unit

@[expose] def bank (scanned : Store ScanTape Cell) (ledger : List Cell) : Store Port Cell
  | .inl i => scanned i
  | .inr () => ledger

private def scanLink : Link ScanTape Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def appendLink : Link CorrectedArchiveLedgerAppendCm.Tape Port where
  toSlot | .inl i => some (.inl (.inl i)) | .inr u => some (.inr u)
  fromSlot | .inl (.inl i) => some (.inl i) | .inr u => some (.inr u) | _ => none
  forward := by rintro (_ | _) j h <;> cases h <;> rfl
  backward := by rintro ((_ | _) | _) j h <;> cases h <;> rfl

private def retained (v : View Port Cell) := (v (.inl (.inl (.inr .x)))).isSome
private def append := (appendLink.subcall CorrectedShellLedgerCm.block).draw
private def idle := (Order.Control.one (fun (_ : View Port Cell) _ => .stay)).draw

def block := (scanLink.drawSub CompactIndexedShellScanCm.block).seq (Draw.Block.choose retained append idle)

@[expose] def success (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (rest : List ℕ) (ledger : List Cell) :
    Store Port Cell :=
  bank (CompactIndexedSourceScanCm.store (CompactSourcePlanCm.bank s [] [] [] [.bit true])
    (CompactIndexedSourceScanCm.records rest) (tape w.tree) []) ledger

theorem hit (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (r : Request) (unread : T)
    (records : List CorrectedPrivateSurveyCm.Public) (bound : ℕ)
    (fit : ∀ pe ∈ Wave3GCRTParityRow.entries (request r),
      (Wave3GCRTParityLabels.code pe.1).size ≤ bound)
    (resident : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook r))
    {indices scanned rest : List ℕ} {coins : List Bool} {work : ℕ}
    (reached : CompactIndexedSourceScanCm.Reached CompactIndexedShellScanCm.attempt s w
      indices scanned rest (tape (.pair r.archive.tree unread)) coins work) :
    indices = scanned ++ rest ∧
    block.Exec (bank (CompactIndexedSourceScanCm.input s w indices)
      (CorrectedArchiveLedgerAppendCm.stream records).reverse)
      (success s w rest
        (CorrectedArchiveLedgerAppendCm.stream (records ++ [.archive (request r) bound fit])).reverse)
      coins (work + 1 + 1 + (CorrectedShellLedgerCm.fee s r unread + 2)) := by
  let ledger := (CorrectedArchiveLedgerAppendCm.stream records).reverse
  let after := bank (CompactIndexedSourceScanCm.final s w rest (tape (.pair r.archive.tree unread))) ledger
  obtain ⟨split, trace⟩ := CompactIndexedSourceScanCm.ran reached
  have run := scanLink.drawRun trace
    (m := bank (CompactIndexedSourceScanCm.input s w indices) ledger) (s := after)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | u) h
      · cases h
      · cases u
        rfl)
  have store := appendLink.subrun (CorrectedShellLedgerCm.appended s r unread records bound fit resident)
    (m := after)
    (s := success s w rest
      (CorrectedArchiveLedgerAppendCm.stream (records ++ [.archive (request r) bound fit])).reverse)
    (by rintro (_ | u); rfl; cases u; rfl)
    (by rintro (_ | u); rfl; cases u; rfl)
    (by
      rintro ((_ | e) | u) h
      · cases h
      · cases e <;> rfl
      · cases h)
  have yes := Draw.Block.choose_yes (D := idle) (show retained (peek after) = true from rfl) store.draw
  exact ⟨split, by simpa only [block, CompactIndexedShellScanCm.block, append, ledger,
    List.append_nil] using run.seq yes⟩

theorem exhausted (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (ledger : List Cell)
    {indices scanned rest : List ℕ} {coins : List Bool} {work : ℕ}
    (reached : CompactIndexedSourceScanCm.Reached CompactIndexedShellScanCm.attempt s w
      indices scanned rest [] coins work) :
    indices = scanned ++ rest ∧
    block.Exec (bank (CompactIndexedSourceScanCm.input s w indices) ledger)
      (bank (CompactIndexedSourceScanCm.final s w rest []) ledger) coins (work + 1 + 1 + (1 + 2)) := by
  let out := bank (CompactIndexedSourceScanCm.final s w rest []) ledger
  obtain ⟨split, trace⟩ := CompactIndexedSourceScanCm.ran reached
  have ran := scanLink.drawRun trace (m := bank (CompactIndexedSourceScanCm.input s w indices) ledger)
    (s := out) (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | u) h
      · cases h
      · cases u
        rfl)
  have stay : idle.Exec out out [] 1 := by
    apply Block.Exec.draw
    apply Order.Control.exec
    intro i
    rfl
  have skip := Draw.Block.choose_no (P := append) (show retained (peek out) = false from rfl) stay
  exact ⟨split, by simpa only [block, CompactIndexedShellScanCm.block, out, List.append_nil] using ran.seq skip⟩

end CorrectedIndexedPublicScanCm

#print axioms CorrectedIndexedPublicScanCm.hit
#print axioms CorrectedIndexedPublicScanCm.exhausted
