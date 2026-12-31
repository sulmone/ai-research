/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactIndexedArchivePlanCm
public import NarrowIndexedArchivePlanCm
public import CompactSourcePlanCm
public import CompactIndexedSourcePlanCm
public import Batteries.Tactic.OpenPrivate
import all CompactSourcePlanCm
import all NarrowIndexedArchivePlanCm
import all CompactIndexedArchivePlanCm

public section

/-! Read the actual grouped field address in the normal compact plan mount. -/
noncomputable section
namespace NarrowIndexedSourcePlanCm

open BitTape BitXCode BitYCost
open TreeIO (tape state)
open CompactSourceTemplateCm (Window)
open CompactIndexedArchivePlanCm (indexWindow)
open CompactSourcePlanCm (Tape bank archivePort headerPort bookPort decodeFee prepareFee)
open private readArchive addPart addWindow arm pairLink archive_run add_run window_run
  hasRows decline from CompactSourcePlanCm

set_option maxHeartbeats 4600000
set_option maxRecDepth 26000

local instance : DecidableEq Tape := Classical.decEq _

private noncomputable def build :=
  ((((addPart bookPort).seq (addPart headerPort)).seq addWindow).seq arm).seq
    (pairLink.subcall NarrowIndexedArchivePlanCm.block)

noncomputable def block := readArchive.seq (Rational.Branch.choose hasRows build decline)

private theorem build_exec (s : Store FreshSetupEntryCm.Tape Cell)
    (i : ℕ) (w : Window) (header book rows out : T) (ready : Bool) {cost : ℕ}
    (headerOnTape : s headerPort = tape header) (bookOnTape : s bookPort = tape book)
    (ran : NarrowIndexedArchivePlanCm.block.Exec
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
    (project : NarrowIndexedArchivePlanCm.block.Exec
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

open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup (PricedRow)
open BitYSetup.Field (Strong OutcomeR)
open NativeMixedLedger (FieldSlot slotID)
open NativeInitializedField (Proposal)
open BitYProbeCount (access)

theorem selected_ready {N n m Q r cap : ℕ} (P : FieldSlot m→Proposal N n)
    (s : Store FreshSetupEntryCm.Tape Cell) (seed : T) (book : LateUniformProbeFamily.Tuple P)
    (slot : FieldSlot m) (w : Window) {outs : List (Outcome N (Accepted n))} {rows : List T}
    (rowsMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (size : rows.length≤cap)
    (room : (AcceptedFieldArchiveCm.accepted outs).length=m+1)
    (raw : s archivePort=FieldArchiveDecodeCm.archive (rows.map (fun y=>T.pair y .nil)))
    (head : s headerPort=tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed))
    (live : s bookPort=tape (Wave3GCompactProbeMount.encoded P (some book)))
    (prime : NativeLiteralPrimeTest.test w.prime=true)
    (unit : ∀ a∈AcceptedFieldArchiveCm.accepted outs,a.Q.Coprime w.prime) :
    let i := slotID slot
    let a := (AcceptedFieldArchiveCm.accepted outs)[i]'(room.symm ▸ CompactIndexedSourcePlanCm.ordinal_lt slot)
    ∃ node work, let f := CompactSourceArchivePlanCm.field w N n a.Q a.r node
      PricedRow n (access (n+3)+20) a node ∧
      block.Exec (bank s [] [] (tape (indexWindow i w)) [])
        (bank s (tape (CompactIndexedArchivePlanCm.packet (i+2) f)) [] [] [.bit true]) work := by
  intro i a
  let encoded := Wave3GCompactProbeMount.encoded P (some book)
  let header := CompactSourceArchivePlanCm.savedHeader N n Q r seed
  have fullBook : CompactProbeSlotGuardCm.slot i encoded =
      some (BitTape.Probe.Cache.vec (fun j=>BitTape.Probe.Cache.item (book slot j))) :=
    CompactProbeSlotGuardCm.slot_bank (fun k=>BitTape.Probe.Cache.vec
      (fun j=>BitTape.Probe.Cache.item (book k j))) slot
  have inside : i<(AcceptedFieldArchiveCm.accepted outs).length :=
    room.symm ▸ CompactIndexedSourcePlanCm.ordinal_lt slot
  obtain ⟨node,priced,projected⟩ := NarrowIndexedArchivePlanCm.selected (Q:=Q) (r:=r)
    i w seed encoded rowsMatch size inside
  let f := CompactSourceArchivePlanCm.field w N n a.Q a.r node
  have allow : CompactSourceTemplateCm.allowed f := ⟨prime,unit a (List.getElem_mem inside)⟩
  change Call NarrowIndexedArchivePlanCm.program
    (CompactIndexedArchivePlanCm.input i w header encoded (AcceptedFieldArchiveCm.cells rows))
    (if (CompactProbeSlotGuardCm.slot i encoded).isSome then CompactIndexedArchivePlanCm.result (i+2) f
      else .pair .nil (.bit false)) _ at projected
  rw [fullBook,Option.isSome_some,ite_eq_left (show true=true from rfl),CompactIndexedArchivePlanCm.result,ite_eq_left allow] at projected
  exact ⟨node,_,priced,valid_archive s i w header encoded (rows.map fun y=>.pair y .nil)
    raw head live (TreeIO.one projected)⟩

end NarrowIndexedSourcePlanCm

#print axioms NarrowIndexedSourcePlanCm.valid_archive
#print axioms NarrowIndexedSourcePlanCm.selected_ready
