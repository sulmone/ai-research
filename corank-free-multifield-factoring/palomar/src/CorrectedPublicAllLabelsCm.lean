/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedIndexedPublicScanCm
public import CompactIndexedShellAllLabelsCm
public import Batteries.Tactic.OpenPrivate
import all CorrectedIndexedPublicScanCm
import all CompactIndexedShellAllLabelsCm
import all BandShellLabelQueueCm

public section

/-! Specialize the corrected occurrence scan to the shell runner
that visits every released label up to its first accepted bulk row. -/
noncomputable section
namespace CorrectedPublicAllLabelsCm

open BitTape BitXCode
open TreeIO (tape)
open CompactSourceTemplateCm (Window)
open CorrectedArchiveFrameCm (Request request)
open CorrectedIndexedPublicScanCm (Port bank success)
open private scanLink appendLink retained append idle from CorrectedIndexedPublicScanCm

set_option maxHeartbeats 2400000
set_option maxRecDepth 25000

def block := (scanLink.drawSub CompactIndexedShellAllLabelsCm.block).seq (Draw.Block.choose retained append idle)

theorem hit (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (r : Request) (unread : T)
    (records : List CorrectedPrivateSurveyCm.Public) (bound : ℕ)
    (fit : ∀ pe ∈ Wave3GCRTParityRow.entries (request r),
      (Wave3GCRTParityLabels.code pe.1).size ≤ bound)
    (resident : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook r))
    {indices scanned rest : List ℕ} {coins : List Bool} {work : ℕ}
    (reached : CompactIndexedSourceScanCm.Reached CompactIndexedShellAllLabelsCm.attempt s w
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
  exact ⟨split, by simpa only [block, CompactIndexedShellAllLabelsCm.block, append, ledger,
    List.append_nil] using run.seq yes⟩

theorem exhausted (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (ledger : List Cell)
    {indices scanned rest : List ℕ} {coins : List Bool} {work : ℕ}
    (reached : CompactIndexedSourceScanCm.Reached CompactIndexedShellAllLabelsCm.attempt s w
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
  exact ⟨split, by simpa only [block, CompactIndexedShellAllLabelsCm.block, out, List.append_nil] using ran.seq skip⟩

end CorrectedPublicAllLabelsCm

#print axioms CorrectedPublicAllLabelsCm.hit
#print axioms CorrectedPublicAllLabelsCm.exhausted
