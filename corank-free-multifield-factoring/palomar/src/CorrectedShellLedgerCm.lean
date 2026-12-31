/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedArchiveLedgerAppendCm
public import Batteries.Tactic.OpenPrivate
import all CorrectedArchiveLedgerAppendCm
public import CompactSourcePlanCm
import all CompactSourcePlanCm

public section

/-! Extract the reached bulk archive from the shell reply and append
its corrected Survey frame. The unread shell-label tail stays out of
the public row. -/
noncomputable section
namespace CorrectedShellLedgerCm

open BitTape BitXCode BitYCost
open TreeIO (tape state)
open CorrectedArchiveLedgerAppendCm (bank Tape)
open CorrectedArchiveFrameCm (Request frame request)
open private arm pairLink from CompactSourcePlanCm
open private localLink from CorrectedArchiveLedgerAppendCm

private def project : T :=
  .pair (.mk T.arg.fst (.literal (.bit false))) .nil

private def unwrap := arm.seq (pairLink.subcall (TreeIO.body project))

private theorem extracted (s : Store FreshSetupEntryCm.Tape Cell) (archive unread : T) :
    unwrap.Exec (CompactSourcePlanCm.bank s (tape (.pair archive unread)) [] [] [])
      (CompactSourcePlanCm.bank s (tape archive) [] [] [])
      (1 + 1 + TreeIO.bill project (.pair archive unread) archive false 5) := by
  let old := tape (.pair archive unread)
  have set : arm.Exec (CompactSourcePlanCm.bank s old [] [] [])
      (CompactSourcePlanCm.bank s old [] [] [.bit true]) 1 := by
    apply Order.Control.exec
    rintro (_ | i)
    · rfl
    · cases i <;> rfl
  have code : Call project (.pair archive unread) (.pair archive (.bit false)) 5 :=
    Call.body (Within.arg.left.mk Within.literal)
  have ran := pairLink.subrun (TreeIO.one code) (m := CompactSourcePlanCm.bank s old [] [] [.bit true])
    (s := CompactSourcePlanCm.bank s (tape archive) [] [] [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  exact set.seq ran

def block : Block Tape := (localLink.subcall unwrap).seq CorrectedArchiveLedgerAppendCm.block

def fee (s : Store FreshSetupEntryCm.Tape Cell) (r : Request) (unread : T) :=
  1 + 1 + TreeIO.bill project (.pair r.archive.tree unread) r.archive.tree false 5 + 1 +
    CorrectedArchiveLedgerAppendCm.fee s r

theorem appended (s : Store FreshSetupEntryCm.Tape Cell) (r : Request) (unread : T)
    (records : List CorrectedPrivateSurveyCm.Public) (bound : ℕ)
    (fit : ∀ pe ∈ Wave3GCRTParityRow.entries (request r),
      (Wave3GCRTParityLabels.code pe.1).size ≤ bound)
    (resident : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook r)) :
    let ledger := (CorrectedArchiveLedgerAppendCm.stream records).reverse
    block.Exec (bank (CompactSourcePlanCm.bank s (tape (.pair r.archive.tree unread)) [] [] []) ledger)
      (bank (CompactSourcePlanCm.bank s [] [] [] [.bit true])
        (CorrectedArchiveLedgerAppendCm.stream (records ++ [.archive (request r) bound fit])).reverse)
      (fee s r unread) := by
  intro ledger
  have copied := localLink.subrun (extracted s r.archive.tree unread)
    (m := bank (CompactSourcePlanCm.bank s (tape (.pair r.archive.tree unread)) [] [] []) ledger)
    (s := bank (CompactSourcePlanCm.bank s (tape r.archive.tree) [] [] []) ledger)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | u) h
      · cases h
      · cases u
        rfl)
  exact copied.seq (CorrectedArchiveLedgerAppendCm.appended_archive s r records bound fit resident)

end CorrectedShellLedgerCm

#print axioms CorrectedShellLedgerCm.appended
