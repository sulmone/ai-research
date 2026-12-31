/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedPublicTargetCm
public import PairedBandKeyCm
public import Batteries.Tactic.OpenPrivate
import all PairedPublicTargetCm

public section

/-! Keep a success certificate only after the same indexed attempt
has returned both the source and the matched bulk archive. -/
noncomputable section
namespace PairedTargetReceiptCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open CompactSourceTemplateCm (Window)
open CorrectedArchiveFrameCm (Request request)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open CorrectedIndexedPublicScanCm (success)
open private scanLink appendLink keep from PairedPublicTargetCm

set_option maxHeartbeats 3500000
set_option maxRecDepth 32000

abbrev Local := PairedPublicTargetCm.Port
abbrev Port := Local ⊕ Unit

@[expose] def bank (scan : Store Local Cell) (certs : List Cell) : Store Port Cell :=
  Sum.elim scan (fun _ => certs)

/-- Both raw archives belong to the reached target. Descendant
completeness is a further condition for the completion dictionary. -/
inductive ReachedPair : ℕ → T → Prop
  | hit (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (src bulk : Request) (unread : T)
      (q : src.archive.parent = w.prime) (shell : BandShellRequestsCm.Request)
      (sameSource : shell.archive = src.archive) (matched : PairedBandShellCm.Match shell bulk.archive)
      {indices scanned rest : List ℕ} {coins : List Bool} {work : ℕ}
      (actual : CompactIndexedSourceScanCm.Reached PairedIndexedShellCm.attempt s w indices scanned rest
        (tape (PairedBandShellCm.pairReply src.archive.tree bulk.archive.tree unread)) coins work) :
      ReachedPair src.archive.parent (.pair src.archive.tree bulk.archive.tree)

abbrev Tag := PrivateCompletionDictionaryCm.ReachedTag ReachedPair

private def localLink : Link Local Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def keyLink : Link PairedBandKeyCm.Port Port where
  toSlot | .inl i => (appendLink.toSlot i).map Sum.inl | .inr () => some (.inr ())
  fromSlot | .inl i => (appendLink.fromSlot i).map Sum.inl | .inr () => some (.inr ())
  forward := by
    rintro (i | u) j h
    · cases found : appendLink.toSlot i with
      | none => simp [found] at h
      | some p =>
        simp only [found, Option.map_some, Option.some.injEq] at h
        subst j
        simp only [appendLink.forward i p found, Option.map_some]
    · cases u; cases h; rfl
  backward := by
    rintro (p | u) j h
    · cases found : appendLink.fromSlot p with
      | none => simp [found] at h
      | some i =>
        simp only [found, Option.map_some, Option.some.injEq] at h
        subst j
        simp only [appendLink.backward p i found, Option.map_some]
    · cases u; cases h; rfl

private def drawPair := localLink.drawSub (scanLink.drawSub PairedIndexedShellCm.block)
private def savePair := keyLink.subcall PairedBandKeyCm.block
private def appendBoth := localLink.subcall (appendLink.subcall PairedBandLedgerCm.block)
private def idle := (Order.Control.one (fun (_ : View Port Cell) _ => .stay)).draw
private def present (v : View Port Cell) := keep (fun p => v (.inl p))

def block := drawPair.seq (Draw.Block.choose present ((savePair.seq appendBoth).draw) idle)

theorem reached (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (src bulk : Request) (unread : T)
    (q : src.archive.parent = w.prime) (shell : BandShellRequestsCm.Request)
    (sameSource : shell.archive = src.archive) (matched : PairedBandShellCm.Match shell bulk.archive)
    (old : List Public) (srcBound bulkBound : ℕ)
    (srcFit : ∀ pe ∈ Wave3GCRTParityRow.entries (request src),
      (Wave3GCRTParityLabels.code pe.1).size ≤ srcBound)
    (bulkFit : ∀ pe ∈ Wave3GCRTParityRow.entries (request bulk),
      (Wave3GCRTParityLabels.code pe.1).size ≤ bulkBound)
    (sourceBook : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook src))
    (bulkBook : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook bulk))
    {indices scanned rest : List ℕ} {coins : List Bool} {work : ℕ}
    (actual : CompactIndexedSourceScanCm.Reached PairedIndexedShellCm.attempt s w indices scanned rest
      (tape (PairedBandShellCm.pairReply src.archive.tree bulk.archive.tree unread)) coins work)
    (certs : List Cell) :
    let added := old ++ [.archive (request src) srcBound srcFit, .archive (request bulk) bulkBound bulkFit]
    ∃ tag : Tag, tag.prime = w.prime ∧ tag.record = PairedBandLedgerCm.certificate src bulk ∧
      block.Exec (bank (PairedPublicTargetCm.bank (CorrectedIndexedPublicScanCm.bank
        (CompactIndexedSourceScanCm.input s w indices) (stream old).reverse) []) certs)
        (bank (PairedPublicTargetCm.bank (success s w rest (stream added).reverse) [])
          ((Packing.segment (PrivateCompletionDictionaryCm.record tag.record)).reverse ++ certs))
        coins (work + 1 + 1 + (PairedBandKeyCm.fee src bulk unread + 1 + PairedBandLedgerCm.fee s src bulk unread + 2)) := by
  intro added
  let ledger := (stream old).reverse
  let payload := tape (PairedBandShellCm.pairReply src.archive.tree bulk.archive.tree unread)
  let start := PairedPublicTargetCm.bank (CorrectedIndexedPublicScanCm.bank
    (CompactIndexedSourceScanCm.input s w indices) ledger) []
  let after := PairedPublicTargetCm.bank (CorrectedIndexedPublicScanCm.bank
    (CompactIndexedSourceScanCm.final s w rest payload) ledger) []
  let done := PairedPublicTargetCm.bank (success s w rest (stream added).reverse) []
  let tag : Tag := ⟨src.archive.parent, .pair src.archive.tree bulk.archive.tree,
    ReachedPair.hit s w src bulk unread q shell sameSource matched actual⟩
  let logged := (Packing.segment (PrivateCompletionDictionaryCm.record tag.record)).reverse ++ certs
  obtain ⟨_, scan⟩ := CompactIndexedSourceScanCm.ran actual
  have a := scanLink.drawRun scan (m := start) (s := after)
    (fun _ => rfl) (fun _ => rfl) (by rintro ((_ | u) | v) h; cases h; cases u; rfl; cases v; rfl)
  have draw := localLink.drawRun a (m := bank start certs) (s := bank after certs)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | u) h; cases h; cases u; rfl)
  have stamped := keyLink.subrun (PairedBandKeyCm.recorded s src bulk unread ledger certs)
    (m := bank after certs) (s := bank after logged)
    (by rintro (((_ | u) | v) | z); rfl; cases u; rfl; cases v; rfl; cases z; rfl)
    (by rintro (((_ | u) | v) | z); rfl; cases u; rfl; cases v; rfl; cases z; rfl)
    (by
      rintro ((((_ | e) | u) | v) | z) h
      · cases h
      · cases e <;> rfl
      · cases u; cases h
      · cases v; cases h
      · cases z; cases h)
  have appended := appendLink.subrun (PairedBandLedgerCm.appended s src bulk unread old srcBound bulkBound
    srcFit bulkFit sourceBook bulkBook) (m := after) (s := done)
    (by rintro ((_ | u) | v); rfl; cases u; rfl; cases v; rfl)
    (by rintro ((_ | u) | v); rfl; cases u; rfl; cases v; rfl)
    (by rintro (((_ | e) | u) | v) h; cases h; cases e <;> rfl; cases u; cases h; cases v; cases h)
  have b := localLink.subrun appended (m := bank after logged) (s := bank done logged)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | u) h; cases h; cases u; rfl)
  have yes := Draw.Block.choose_yes (D := idle) (show present (peek (bank after certs)) = true from rfl)
    ((stamped.seq b).draw)
  exact ⟨tag, q, rfl, by simpa only [block, drawPair, savePair, appendBoth, PairedIndexedShellCm.block,
    start, done, logged, List.append_nil] using (draw.seq yes)⟩

end PairedTargetReceiptCm

#print axioms PairedTargetReceiptCm.reached
