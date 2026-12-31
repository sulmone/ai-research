/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedBandLedgerCm
public import Batteries.Tactic.OpenPrivate
import all PairedBandLedgerCm
public import CompactSourcePlanCm
import all CompactSourcePlanCm
public import PrivateRowChronologyCm
import all PrivateRowChronologyCm

public section

/-! Copy the paired reached reply to a certificate frame keyed by the
source archive's marked rational parent. Restore the original reply
for the two public-row writes. -/
noncomputable section
namespace PairedBandKeyCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (tape width state)
open CorrectedArchiveFrameCm (Request)
open CorrectedArchiveLedgerAppendCm (stream)
open private x copy workLink from PairedBandLedgerCm
open private arm pairLink from CompactSourcePlanCm
open private transfer transferExec finish from PrivateRowChronologyCm

set_option maxHeartbeats 3100000
set_option maxRecDepth 31000

abbrev Base := PairedBandLedgerCm.Port
abbrev Port := Base ⊕ Unit

local instance : DecidableEq Base := Classical.decEq _

@[expose] def bank (s : Store Base Cell) (log : List Cell) : Store Port Cell := Sum.elim s (fun _ => log)

private def baseLink : Link Base Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) j h <;> cases h; rfl

private def logLink : Link Bool Port where
  toSlot | false => some (.inl x) | true => some (.inr ())
  fromSlot | .inl (.inl (.inl (.inr .x))) => some false | .inr () => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((((_ | p) | _) | _) | u) j h
    · cases h
    · cases p <;> cases h; rfl
    · cases h
    · cases h
    · cases u; cases h; rfl

private def extract : T :=
  let pair := T.arg.fst
  let q := pair.fst.fst.snd.snd.snd.fst
  .pair (.mk (.mk q pair) (.literal (.bit false))) .nil

private def select := (workLink.subcall arm).seq (workLink.subcall (pairLink.subcall (TreeIO.body extract)))
private def write := logLink.subcall (transfer (some .last))
private def restoreReply := Block.move (.inr () : Base) x (by nofun)

def block := (((baseLink.subcall copy).seq (baseLink.subcall select)).seq write).seq (baseLink.subcall restoreReply)

@[expose] def record (src bulk : Request) :=
  PrivateCompletionDictionaryCm.record (PairedBandLedgerCm.certificate src bulk)

def fee (src bulk : Request) (unread : T) :=
  let data := PairedBandShellCm.pairReply src.archive.tree bulk.archive.tree unread
  (3 * width data + 4) + 1 + (1 + 1 + TreeIO.bill extract data (record src bulk) false 24) + 1 +
    (width (record src bulk) + 1) + 1 + (4 * width data + 7)

private theorem counted (src bulk : Request) (unread : T) :
    Call extract (PairedBandShellCm.pairReply src.archive.tree bulk.archive.tree unread)
      (.pair (record src bulk) (.bit false)) 24 := by
  apply Call.body
  let data := PairedBandShellCm.pairReply src.archive.tree bulk.archive.tree unread
  have a : Within .arg (TreeIO.frame extract.left data .nil) data 2 := Within.arg
  exact ((a.left.left.left.right.right.right.left.mk a.left).mk Within.literal).mono (by decide)

/-- The log key is extracted from the reached source archive, and
both source and bulk archives remain the actual raw witness trees. -/
theorem recorded (s : Store FreshSetupEntryCm.Tape Cell) (src bulk : Request) (unread : T) (ledger log : List Cell) :
    let data := PairedBandShellCm.pairReply src.archive.tree bulk.archive.tree unread
    let initial := PairedBandLedgerCm.bank
      (CorrectedArchiveLedgerAppendCm.bank (CompactSourcePlanCm.bank s (tape data) [] [] []) ledger) []
    block.Exec (bank initial log) (bank initial ((Packing.segment (record src bulk)).reverse ++ log))
      (fee src bulk unread) := by
  intro data initial
  let tapeData := tape data
  let cert := record src bulk
  let view (payload flag spare : List Cell) := PairedBandLedgerCm.bank
    (CorrectedArchiveLedgerAppendCm.bank (CompactSourcePlanCm.bank s payload [] [] flag) ledger) spare
  have saved := Block.copy_exec x (.inr ()) (by nofun) (m := initial)
    (s := view tapeData [] tapeData) (a := tapeData) rfl rfl rfl (by
      rintro (_ | u) h; rfl; cases u; exact (h rfl).elim)
  have a := baseLink.subrun saved (m := bank initial log) (s := bank (view tapeData [] tapeData) log)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | u) h; cases h; cases u; rfl)
  have armed : arm.Exec (CompactSourcePlanCm.bank s tapeData [] [] [])
      (CompactSourcePlanCm.bank s tapeData [] [] [.bit true]) 1 := by
    apply Order.Control.exec
    rintro (_ | p)
    · rfl
    · cases p <;> rfl
  have b := workLink.subrun armed (m := view tapeData [] tapeData) (s := view tapeData [.bit true] tapeData)
    (fun _ => rfl) (fun _ => rfl) (by rintro ((_ | u) | e) h; cases h; cases u; rfl; cases e; rfl)
  have reduced := pairLink.subrun (TreeIO.one (counted src bulk unread))
    (m := CompactSourcePlanCm.bank s tapeData [] [] [.bit true]) (s := CompactSourcePlanCm.bank s (tape cert) [] [] [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  have c := workLink.subrun reduced (m := view tapeData [.bit true] tapeData) (s := view (tape cert) [] tapeData)
    (fun _ => rfl) (fun _ => rfl) (by rintro ((_ | u) | e) h; cases h; cases u; rfl; cases e; rfl)
  have d := baseLink.subrun (b.seq c) (m := bank (view tapeData [] tapeData) log)
    (s := bank (view (tape cert) [] tapeData) log)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | u) h; cases h; cases u; rfl)
  have reversed := transferExec (some .last) (tape cert) log
  have frame : finish (some .last) ((tape cert).reverse ++ log) = (Packing.segment cert).reverse ++ log := by
    rw [Packing.segment, List.reverse_append, List.reverse_singleton]
    rfl
  rw [frame, TreeIO.tape_len] at reversed
  let logged := (Packing.segment cert).reverse ++ log
  have e := logLink.subrun reversed (m := bank (view (tape cert) [] tapeData) log)
    (s := bank (view [] [] tapeData) logged)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((((_ | p) | u) | a) | b) h
      · rfl
      · cases p <;> first | rfl | cases h
      · cases u; rfl
      · cases a; rfl
      · cases b; cases h)
  have restored := Block.move_exec (.inr () : Base) x (by nofun) (m := view [] [] tapeData) (s := initial)
    (a := tapeData) rfl rfl rfl rfl (by
      rintro (((_ | p) | a) | u) h neq
      · rfl
      · cases p <;> first | rfl | exact (neq rfl).elim
      · cases a; rfl
      · cases u; exact (h rfl).elim)
  have f := baseLink.subrun restored (m := bank (view [] [] tapeData) logged) (s := bank initial logged)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | u) h; cases h; cases u; rfl)
  simpa only [block, copy, select, write, restoreReply, fee, tapeData, TreeIO.tape_len, cert, logged, data]
    using ((((a.seq d).seq e).seq f))

end PairedBandKeyCm

#print axioms PairedBandKeyCm.recorded
