/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedIndexedShellCm
public import PairedBandLedgerCm
public import CorrectedIndexedPublicScanCm
public import Batteries.Tactic.OpenPrivate
import all CorrectedIndexedPublicScanCm
import all PairedIndexedShellCm
import all PairedBandLedgerCm

public section

/-! One original rational target contributes both reached corrected
rows. The two rows stay in source-then-bulk order on the public ledger. -/
noncomputable section
namespace PairedPublicTargetCm

open BitTape BitXCode TreeIO
open CompactSourceTemplateCm (Window)
open CorrectedArchiveFrameCm (Request request)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open CorrectedIndexedPublicScanCm (success)
open private retained from CorrectedIndexedPublicScanCm

set_option maxHeartbeats 3100000
set_option maxRecDepth 30000

abbrev PublicTape := CorrectedIndexedPublicScanCm.Port
abbrev Port := PublicTape ⊕ Unit

@[expose] def bank (scan : Store PublicTape Cell) (spare : List Cell) : Store Port Cell :=
  Sum.elim scan (fun _ => spare)

private def scanLink : Link CompactIndexedSourceScanCm.Port Port where
  toSlot i := some (.inl (.inl i))
  fromSlot | .inl (.inl i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro ((_ | _) | _) i h <;> cases h; rfl

private def appendLink : Link PairedBandLedgerCm.Port Port where
  toSlot
    | .inl (.inl i) => some (.inl (.inl (.inl i)))
    | .inl (.inr u) => some (.inl (.inr u))
    | .inr u => some (.inr u)
  fromSlot
    | .inl (.inl (.inl i)) => some (.inl (.inl i))
    | .inl (.inr u) => some (.inl (.inr u))
    | .inr u => some (.inr u)
    | _ => none
  forward := by rintro ((_ | _) | _) j h <;> cases h <;> rfl
  backward := by rintro (((_ | _) | _) | _) j h <;> cases h <;> rfl

private def keep (view : View Port Cell) : Bool := retained (fun i => view (.inl i))
private def append := (appendLink.subcall PairedBandLedgerCm.block).draw
private def idle := (Order.Control.one (fun (_ : View Port Cell) _ => .stay)).draw

def block := (scanLink.drawSub PairedIndexedShellCm.block).seq (Draw.Block.choose keep append idle)

theorem hit (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (src bulk : Request) (unread : T)
    (old : List Public) (srcBound bulkBound : ℕ)
    (srcFit : ∀ pe ∈ Wave3GCRTParityRow.entries (request src),
      (Wave3GCRTParityLabels.code pe.1).size ≤ srcBound)
    (bulkFit : ∀ pe ∈ Wave3GCRTParityRow.entries (request bulk),
      (Wave3GCRTParityLabels.code pe.1).size ≤ bulkBound)
    (sourceBook : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook src))
    (bulkBook : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook bulk))
    {indices scanned rest : List ℕ} {coins : List Bool} {work : ℕ}
    (reached : CompactIndexedSourceScanCm.Reached PairedIndexedShellCm.attempt s w indices scanned rest
      (tape (PairedBandShellCm.pairReply src.archive.tree bulk.archive.tree unread)) coins work) :
    let added := old ++ [.archive (request src) srcBound srcFit, .archive (request bulk) bulkBound bulkFit]
    indices = scanned ++ rest ∧
    block.Exec (bank (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.input s w indices)
      (stream old).reverse) []) (bank (success s w rest (stream added).reverse) [])
      coins (work + 1 + 1 + (PairedBandLedgerCm.fee s src bulk unread + 2)) := by
  intro added
  let ledger := (stream old).reverse
  let payload := tape (PairedBandShellCm.pairReply src.archive.tree bulk.archive.tree unread)
  let start := bank (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.input s w indices) ledger) []
  let after := bank (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.final s w rest payload) ledger) []
  obtain ⟨split, trace⟩ := CompactIndexedSourceScanCm.ran reached
  have scanned := scanLink.drawRun trace (m := start) (s := after)
    (fun _ => rfl) (fun _ => rfl) (by rintro ((_ | u) | v) h; cases h; cases u; rfl; cases v; rfl)
  have wrote := appendLink.subrun (PairedBandLedgerCm.appended s src bulk unread old srcBound bulkBound
    srcFit bulkFit sourceBook bulkBook) (m := after) (s := bank (success s w rest (stream added).reverse) [])
    (by rintro ((_ | u) | v); rfl; cases u; rfl; cases v; rfl)
    (by rintro ((_ | u) | v); rfl; cases u; rfl; cases v; rfl)
    (by rintro (((_ | e) | u) | v) h; cases h; cases e <;> rfl; cases u; cases h; cases v; cases h)
  have routed := Draw.Block.choose_yes (D := idle) (show keep (peek after) = true from rfl) wrote.draw
  exact ⟨split, by simpa only [block, PairedIndexedShellCm.block, start, List.append_nil, append] using
    (scanned.seq routed)⟩

theorem exhausted (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (ledger : List Cell)
    {indices scanned rest : List ℕ} {coins : List Bool} {work : ℕ}
    (reached : CompactIndexedSourceScanCm.Reached PairedIndexedShellCm.attempt s w indices scanned rest [] coins work) :
    indices = scanned ++ rest ∧
    block.Exec (bank (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.input s w indices) ledger) [])
      (bank (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.final s w rest []) ledger) [])
      coins (work + 1 + 1 + (1 + 2)) := by
  let out := bank (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.final s w rest []) ledger) []
  obtain ⟨split, trace⟩ := CompactIndexedSourceScanCm.ran reached
  have scanned := scanLink.drawRun trace
    (m := bank (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.input s w indices) ledger) [])
    (s := out) (fun _ => rfl) (fun _ => rfl)
    (by rintro ((_ | u) | v) h; cases h; cases u; rfl; cases v; rfl)
  have stay : idle.Exec out out [] 1 := by
    apply Block.Exec.draw
    apply Order.Control.exec
    intro i
    rfl
  have skip := Draw.Block.choose_no (P := append) (show keep (peek out) = false from rfl) stay
  exact ⟨split, by simpa only [block, PairedIndexedShellCm.block, out, List.append_nil] using (scanned.seq skip)⟩

end PairedPublicTargetCm

#print axioms PairedPublicTargetCm.hit
#print axioms PairedPublicTargetCm.exhausted
