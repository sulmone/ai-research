/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedBandShellCm
public import CorrectedArchiveLedgerAppendCm
public import PrivateCompletionDictionaryCm
public import Batteries.Tactic.OpenPrivate
public import CompactSourcePlanCm
import all CompactSourcePlanCm

public section

/-! Write the two actual reached corrected frames in source-then-bulk
order. Keep the source target in the paired witness. -/
noncomputable section
namespace PairedBandLedgerCm

open BitTape BitXCode BitYCost
open TreeIO (state tape width)
open CorrectedArchiveFrameCm (Request request frame)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open private arm pairLink from CompactSourcePlanCm

set_option maxHeartbeats 3300000
set_option maxRecDepth 30000

abbrev Base := CorrectedArchiveLedgerAppendCm.Tape
abbrev Port := Base ⊕ Unit

local instance : DecidableEq Port := Classical.decEq _

@[expose] def bank (s : Store Base Cell) (spare : List Cell) : Store Port Cell := Sum.elim s (fun _ => spare)

@[expose] def certificate (source bulk : Request) : PrivateCompletionMaskCm.Certificate :=
  (source.archive.parent, .pair source.archive.tree bulk.archive.tree)

theorem cert_target (q : ℕ) (source bulk : Request) (target : source.archive.parent = q) :
    (certificate source bulk).1 = q := target

private def baseLink : Link Base Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def workLink : Link CompactSourcePlanCm.Tape Port where
  toSlot i := some (.inl (.inl i))
  fromSlot | .inl (.inl i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro ((_ | _) | _) i h <;> cases h; rfl

private def x : Port := .inl (.inl (.inr .x))
private def copy := Block.copy x (.inr ()) (by nofun)
private def load := Block.move (.inr ()) x (by nofun)

private def sourceCode : T := .pair (.mk T.arg.fst.fst (.literal (.bit false))) .nil
private def bulkCode : T := .pair (.mk T.arg.fst.snd (.literal (.bit false))) .nil

private def selectSource := (workLink.subcall arm).seq (workLink.subcall (pairLink.subcall (TreeIO.body sourceCode)))
private def selectBulk := workLink.subcall (pairLink.subcall (TreeIO.body bulkCode))
private def append := baseLink.subcall CorrectedArchiveLedgerAppendCm.block

def block := ((((copy.seq selectSource).seq append).seq load).seq selectBulk).seq append

def fee (s : Store FreshSetupEntryCm.Tape Cell) (source bulk : Request) (unread : T) :=
  let data := PairedBandShellCm.pairReply source.archive.tree bulk.archive.tree unread
  3 * width data + 4 + 1 + (1 + 1 + TreeIO.bill sourceCode data source.archive.tree false 6) + 1 +
    CorrectedArchiveLedgerAppendCm.fee s source + 1 + (4 * width data + 7) + 1 +
    TreeIO.bill bulkCode data bulk.archive.tree false 6 + 1 + CorrectedArchiveLedgerAppendCm.fee s bulk

private theorem source_call (source bulk unread : T) :
    Call sourceCode (PairedBandShellCm.pairReply source bulk unread) (.pair source (.bit false)) 6 :=
  Call.body (Within.arg.left.left.mk Within.literal)

private theorem bulk_call (source bulk unread : T) :
    Call bulkCode (PairedBandShellCm.pairReply source bulk unread) (.pair bulk (.bit false)) 6 :=
  Call.body (Within.arg.left.right.mk Within.literal)

theorem appended (s : Store FreshSetupEntryCm.Tape Cell) (src bulk : Request) (unread : T)
    (rows : List Public) (srcBound bulkBound : ℕ)
    (srcFit : ∀ pe ∈ Wave3GCRTParityRow.entries (request src),
      (Wave3GCRTParityLabels.code pe.1).size ≤ srcBound)
    (bulkFit : ∀ pe ∈ Wave3GCRTParityRow.entries (request bulk),
      (Wave3GCRTParityLabels.code pe.1).size ≤ bulkBound)
    (sourceBook : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook src))
    (bulkBook : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook bulk)) :
    let data := PairedBandShellCm.pairReply src.archive.tree bulk.archive.tree unread
    let m := CorrectedArchiveLedgerAppendCm.bank (CompactSourcePlanCm.bank s (tape data) [] [] [])
      (stream rows).reverse
    let added := rows ++ [.archive (request src) srcBound srcFit, .archive (request bulk) bulkBound bulkFit]
    block.Exec (bank m [])
      (bank (CorrectedArchiveLedgerAppendCm.bank (CompactSourcePlanCm.bank s [] [] [] [.bit true])
        (stream added).reverse) [])
      (fee s src bulk unread) := by
  intro data m added
  let prev := (stream rows).reverse
  let middleRows := rows ++ [.archive (request src) srcBound srcFit]
  let mid := (stream middleRows).reverse
  let stored := tape data
  let view (payload flag ledger spare : List Cell) :=
    bank (CorrectedArchiveLedgerAppendCm.bank (CompactSourcePlanCm.bank s payload [] [] flag) ledger) spare
  have a := Block.copy_exec x (.inr ()) (by nofun) (m := view stored [] prev []) (s := view stored [] prev stored)
    (a := stored) rfl rfl rfl (by rintro (_ | u) h; rfl; cases u; exact (h rfl).elim)
  have b : arm.Exec (CompactSourcePlanCm.bank s stored [] [] []) (CompactSourcePlanCm.bank s stored [] [] [.bit true]) 1 := by
    apply Order.Control.exec
    rintro (_ | p)
    · rfl
    · cases p <;> rfl
  have b₀ := workLink.subrun b (m := view stored [] prev stored) (s := view stored [.bit true] prev stored)
    (fun _ => rfl) (fun _ => rfl) (by rintro ((_ | u) | e) h; cases h; cases u; rfl; cases e; rfl)
  have selectedSource := pairLink.subrun (TreeIO.one (source_call src.archive.tree bulk.archive.tree unread))
    (m := CompactSourcePlanCm.bank s stored [] [] [.bit true])
    (s := CompactSourcePlanCm.bank s (tape src.archive.tree) [] [] [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  have b₁ := workLink.subrun selectedSource (m := view stored [.bit true] prev stored)
    (s := view (tape src.archive.tree) [] prev stored) (fun _ => rfl) (fun _ => rfl)
    (by rintro ((_ | u) | e) h; cases h; cases u; rfl; cases e; rfl)
  have c := baseLink.subrun (CorrectedArchiveLedgerAppendCm.appended_archive s src rows srcBound srcFit sourceBook)
    (m := view (tape src.archive.tree) [] prev stored) (s := view [] [.bit true] mid stored)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | u) h; cases h; cases u; rfl)
  have d := Block.move_exec (.inr ()) x (by nofun) (m := view [] [.bit true] mid stored)
    (s := view stored [.bit true] mid []) (a := stored) rfl rfl rfl rfl (by
      rintro (((i | p) | u) | e) h notX
      · rfl
      · cases p <;> first | rfl | exact (notX rfl).elim
      · cases u; rfl
      · cases e; exact (h rfl).elim)
  have selectedBulk := pairLink.subrun (TreeIO.one (bulk_call src.archive.tree bulk.archive.tree unread))
    (m := CompactSourcePlanCm.bank s stored [] [] [.bit true])
    (s := CompactSourcePlanCm.bank s (tape bulk.archive.tree) [] [] [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  have e := workLink.subrun selectedBulk (m := view stored [.bit true] mid [])
    (s := view (tape bulk.archive.tree) [] mid []) (fun _ => rfl) (fun _ => rfl)
    (by rintro ((_ | u) | v) h; cases h; cases u; rfl; cases v; rfl)
  have f := baseLink.subrun (CorrectedArchiveLedgerAppendCm.appended_archive s bulk middleRows bulkBound bulkFit bulkBook)
    (m := view (tape bulk.archive.tree) [] mid [])
    (s := view [] [.bit true] (stream (middleRows ++ [.archive (request bulk) bulkBound bulkFit])).reverse [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | u) h; cases h; cases u; rfl)
  simpa only [block, fee, copy, selectSource, append, load, selectBulk, stored, TreeIO.tape_len, m, view,
    prev, middleRows, added, List.append_assoc, List.singleton_append]
    using (((((a.seq (b₀.seq b₁)).seq c).seq d).seq e).seq f)

end PairedBandLedgerCm

#print axioms PairedBandLedgerCm.appended
