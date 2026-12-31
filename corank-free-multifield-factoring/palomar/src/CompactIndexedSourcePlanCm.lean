/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactIndexedArchivePlanCm
public import CompactSourcePlanCm
public import Batteries.Tactic.OpenPrivate
import all CompactSourcePlanCm
public import FreshSetupPhaseCm
import all FreshSetupPhaseCm
import all CompactIndexedArchivePlanCm
import all CompactProbeArchiveCm

public section

/-! Mount the runtime index and the numerical window on the saved
setup tapes. The archive, common header, and compact book remain
resident on their original tapes. -/
noncomputable section
namespace CompactIndexedSourcePlanCm

open BitTape BitXCode BitYCost
open TreeIO (tape state)
open CompactSourceTemplateCm (Window)
open CompactIndexedArchivePlanCm (indexWindow)
open CompactSourcePlanCm (Tape bank archivePort headerPort bookPort decodeFee prepareFee installed)
open private readArchive addPart addWindow arm pairLink archive_run add_run window_run
  hasRows decline archive_exact from CompactSourcePlanCm

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

local instance : DecidableEq Tape := Classical.decEq _

private noncomputable def build :=
  ((((addPart bookPort).seq (addPart headerPort)).seq addWindow).seq arm).seq
    (pairLink.subcall CompactIndexedArchivePlanCm.block)

noncomputable def block := readArchive.seq (Rational.Branch.choose hasRows build decline)

private theorem build_exec (s : Store FreshSetupEntryCm.Tape Cell)
    (i : ℕ) (w : Window) (header book rows out : T) (ready : Bool) {cost : ℕ}
    (headerOnTape : s headerPort = tape header) (bookOnTape : s bookPort = tape book)
    (ran : CompactIndexedArchivePlanCm.block.Exec
      (state (CompactIndexedArchivePlanCm.input i w header book rows) true) (state out ready) cost) :
    build.Exec (bank s (tape rows) [] (tape (indexWindow i w)) [])
      (bank s (tape out) [] [] (Compact.bin ready.toNat)) (prepareFee s (tape (indexWindow i w)) cost) := by
  let withBook := Cell.bit false :: (s bookPort ++ tape rows)
  let withHeader := Cell.bit false :: (s headerPort ++ withBook)
  let withWindow := Cell.bit false :: (tape (indexWindow i w) ++ withHeader)
  have b := add_run s bookPort (tape rows) (tape (indexWindow i w))
  have h := add_run s headerPort withBook (tape (indexWindow i w))
  have win := window_run s withHeader (tape (indexWindow i w))
  have packed : withWindow = tape (CompactIndexedArchivePlanCm.input i w header book rows) := by
    simp [withWindow, withHeader, withBook, headerOnTape, bookOnTape, CompactIndexedArchivePlanCm.input,
      tape, TreeIO.word, bits]
  have start : arm.Exec (bank s withWindow [] [] []) (bank s withWindow [] [] [.bit true]) 1 := by
    apply Order.Control.exec
    rintro (_ | p)
    · rfl
    · cases p <;> rfl
  have done := pairLink.subrun ran (m := bank s withWindow [] [] [.bit true])
    (s := bank s (tape out) [] [] (Compact.bin ready.toNat))
    (by intro i; cases i <;> first | rfl | exact packed.symm)
    (by intro i; cases i <;> rfl)
    (by rintro (_ | _) e <;> first | rfl | cases e)
  exact (((b.seq h).seq win).seq start).seq done

theorem valid_archive (s : Store FreshSetupEntryCm.Tape Cell) (i : ℕ) (w : Window)
    (header book : T) (rows : List T) {out : T} {ready : Bool} {cost : ℕ}
    (archiveOnTape : s archivePort = FieldArchiveDecodeCm.archive rows)
    (headerOnTape : s headerPort = tape header) (bookOnTape : s bookPort = tape book)
    (project : CompactIndexedArchivePlanCm.block.Exec
      (state (CompactIndexedArchivePlanCm.input i w header book (FieldArchiveDecodeCm.listTree rows)) true)
      (state out ready) cost) :
    block.Exec (bank s [] [] (tape (indexWindow i w)) [])
      (bank s (tape out) [] [] (Compact.bin ready.toNat))
      (3 * (s archivePort).length + 4 + 1 + decodeFee rows + 1 +
        (prepareFee s (tape (indexWindow i w)) cost + 2)) := by
  have decodedRows := CompactSourcePlanCm.decode_valid rows
  rw [← archiveOnTape] at decodedRows
  have decoded := archive_run s (tape (indexWindow i w)) _ decodedRows
  have checked := build_exec s i w header book _ out ready headerOnTape bookOnTape project
  have present : hasRows (peek (bank s (tape (FieldArchiveDecodeCm.listTree rows)) []
      (tape (indexWindow i w)) [])) = true := by
    cases h : FieldArchiveDecodeCm.listTree rows <;> rfl
  exact decoded.seq (Rational.Branch.choose_yes (D := decline) present checked)

theorem malformed_archive (s : Store FreshSetupEntryCm.Tape Cell) (i : ℕ) (w : Window)
    {src pending rev : List Cell} {cost : ℕ}
    (bad : Runs FieldArchiveDecodeCm.rule .next
      (FieldArchiveDecodeCm.bank (s archivePort) [] [] [])
      .invalid (FieldArchiveDecodeCm.bank src pending rev []) cost) :
    block.Exec (bank s [] [] (tape (indexWindow i w)) []) (bank s [] [] [] [])
      (3 * (s archivePort).length + 4 + 1 + (cost + 1 + CompactSourcePlanCm.cleanupFee src pending rev) + 1 +
        ((tape (indexWindow i w)).length + 2 + 2)) := by
  have decoded := archive_run s (tape (indexWindow i w)) [] (CompactSourcePlanCm.decode_invalid bad)
  have rejected : decline.Exec (bank s [] [] (tape (indexWindow i w)) []) (bank s [] [] [] [])
      ((tape (indexWindow i w)).length + 2) :=
    Block.clear_exec (.inr .first : Tape)
      (m := bank s [] [] (tape (indexWindow i w)) []) (s := bank s [] [] [] [])
      (a := tape (indexWindow i w)) rfl rfl (by
        rintro (_ | j) different
        · rfl
        · cases j <;> first | rfl | exact (different rfl).elim)
  exact decoded.seq (Rational.Branch.choose_no (P := build) rfl rejected)

open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup (PricedRow)
open BitYSetup.Field (Strong OutcomeR)
open NativeMixedLedger (FieldSlot slotID)
open NativeInitializedField (Proposal)
open BitYProbeCount (access)
open private reverse_rows from FreshSetupPhaseCm

theorem ordinal_lt {m : ℕ} (i : FieldSlot m) : slotID i < m + 1 := by
  cases i with
  | none => exact Nat.succ_pos _
  | some j => exact Nat.succ_lt_succ j.isLt

/-- The physical planner selects the precise accepted occurrence and
probe ordinal from the same runtime index. The book and archive are
the original saved setup tapes. -/
theorem installed_ready {N n m Q r cap : ℕ} (P : FieldSlot m → Proposal N n)
    (seed : T) (book : LateUniformProbeFamily.Tuple P) (probeBits : List Bool)
    (publicState : Store Compact.Stack Cell) (middle count : List Cell)
    (i : FieldSlot m) (w : Window) {outs : List (Outcome N (Accepted n))} {rows : List T}
    (rowMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (size : rows.length ≤ cap)
    (room : (AcceptedFieldArchiveCm.accepted outs.reverse).length = m + 1)
    (knownPrime : NativeLiteralPrimeTest.test w.prime = true) (unit : Q.Coprime w.prime) :
    let s := installed (Q := Q) (r := r) P seed (some book) probeBits rows publicState middle count
    let ix := slotID i
    let accepted := AcceptedFieldArchiveCm.accepted outs.reverse
    let a := accepted[ix]'(room.symm ▸ ordinal_lt i)
    ∃ selectedTree price, let f := CompactSourceArchivePlanCm.field w N n Q r selectedTree
      PricedRow n (access (n + 3) + 20) a selectedTree ∧
      block.Exec (bank s [] [] (tape (indexWindow ix w)) [])
        (bank s (tape (CompactIndexedArchivePlanCm.packet ix f)) [] [] [.bit true]) price := by
  intro s ix accepted a
  let encoded := Wave3GCompactProbeMount.encoded P (some book)
  let header := CompactSourceArchivePlanCm.savedHeader N n Q r seed
  have fullBook : CompactProbeSlotGuardCm.slot ix encoded =
      some (BitTape.Probe.Cache.vec (fun j => BitTape.Probe.Cache.item (book i j))) :=
    CompactProbeSlotGuardCm.slot_bank (fun k => BitTape.Probe.Cache.vec
      (fun j => BitTape.Probe.Cache.item (book k j))) i
  have inside : ix < accepted.length := room.symm ▸ ordinal_lt i
  obtain ⟨selectedTree, priced, projected⟩ := CompactIndexedArchivePlanCm.selected
    (Q := Q) (r := r) ix w seed encoded (reverse_rows rowMatch)
      (by simpa only [List.length_reverse] using size) inside
  let f := CompactSourceArchivePlanCm.field w N n Q r selectedTree
  have arithmetic : CompactSourceTemplateCm.allowed f := ⟨knownPrime, unit⟩
  change Call CompactIndexedArchivePlanCm.program
    (CompactIndexedArchivePlanCm.input ix w header encoded (AcceptedFieldArchiveCm.cells rows.reverse))
    (if (CompactProbeSlotGuardCm.slot ix encoded).isSome then CompactIndexedArchivePlanCm.result ix f
      else .pair .nil (.bit false)) _ at projected
  rw [fullBook, Option.isSome_some, ite_eq_left (show true = true from rfl), CompactIndexedArchivePlanCm.result,
    ite_eq_left arithmetic] at projected
  exact ⟨selectedTree, _, priced,
    valid_archive s ix w header encoded (rows.reverse.map fun y => .pair y .nil)
      (archive_exact P seed (some book) probeBits rows publicState middle count) rfl rfl (TreeIO.one projected)⟩

end CompactIndexedSourcePlanCm

#print axioms CompactIndexedSourcePlanCm.malformed_archive
#print axioms CompactIndexedSourcePlanCm.installed_ready
