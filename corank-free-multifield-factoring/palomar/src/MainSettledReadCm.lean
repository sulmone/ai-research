module

public import MainSettledFieldCm
public import CompactSourcePlanCm
public import Batteries.Tactic.OpenPrivate
import all CompactSourcePlanCm
import all MainSettledFieldCm
import all FreshSetupEntryCm

public section

/-! Copy the real settled setup ports and extract the first verified
Main field and the count of its resident probe vector. -/
noncomputable section
namespace MainSettledReadCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (state tape)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR)
open NativeInitializedField (Proposal)
open NativeMixedLedger (FieldSlot)
open CompactSourcePlanCm (Tape bank archivePort bookPort headerPort decode_valid decodeFee prepareFee)
open private readArchive archive_run addPart add_run addWindow window_run arm pairLink from CompactSourcePlanCm

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

private def build :=
  ((((addPart bookPort).seq (addPart headerPort)).seq addWindow).seq arm).seq
    (pairLink.subcall MainSettledFieldCm.block)

def block := readArchive.seq build

private theorem build_run (s : Store FreshSetupEntryCm.Tape Cell) (extra header book rows out : T)
    {cost : ℕ} (headerOnTape : s headerPort = tape header) (bookOnTape : s bookPort = tape book)
    (ran : MainSettledFieldCm.block.Exec (state (MainSettledFieldCm.input extra header book rows) true)
      (state out true) cost) :
    build.Exec (bank s (tape rows) [] (tape extra) []) (bank s (tape out) [] [] [.bit true])
      (prepareFee s (tape extra) cost) := by
  set withBook := Cell.bit false :: (s bookPort ++ tape rows)
  set withHeader := Cell.bit false :: (s headerPort ++ withBook)
  set withExtra := Cell.bit false :: (tape extra ++ withHeader)
  have b := add_run s bookPort (tape rows) (tape extra)
  have h := add_run s headerPort withBook (tape extra)
  have extraRun := window_run s withHeader (tape extra)
  have packed : withExtra = tape (MainSettledFieldCm.input extra header book rows) := by
    simp [withExtra, withHeader, withBook, headerOnTape, bookOnTape, MainSettledFieldCm.input,
      tape, TreeIO.word, bits]
  have start : arm.Exec (bank s withExtra [] [] []) (bank s withExtra [] [] [.bit true]) 1 := by
    apply Order.Control.exec
    rintro (_ | i)
    · rfl
    · cases i <;> rfl
  have done := pairLink.subrun ran (m := bank s withExtra [] [] [.bit true])
    (s := bank s (tape out) [] [] [.bit true])
    (by intro i; cases i <;> first | rfl | exact packed.symm)
    (by intro i; cases i <;> rfl)
    (by rintro (_ | _) e <;> first | rfl | cases e)
  exact (((b.seq h).seq extraRun).seq start).seq done

variable {N n m Q r cap : ℕ} {d : FieldSlot m → ℕ}
variable (P : ∀ i, Proposal N (d i)) (x : LateUniformProbeFamily.Tuple P)

@[expose] def fee (s : Store FreshSetupEntryCm.Tape Cell) (extra : T) (frames : List T) (cap count : ℕ)
    (out : T) (input : T) :=
  3 * (s archivePort).length + 4 + 1 + decodeFee frames + 1 +
    prepareFee s (tape extra) (TreeIO.bill MainSettledFieldCm.program input out true
      (MainSettledFieldCm.fee frames.length cap count))

theorem run (s : Store FreshSetupEntryCm.Tape Cell) (extra seed : T)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    {leaf : Accepted n} {rest : List (Accepted n)}
    (rowMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (size : rows.length ≤ cap)
    (nonempty : AcceptedFieldArchiveCm.accepted outs = leaf :: rest)
    (archive : s archivePort = FieldArchiveDecodeCm.archive (rows.map fun y => .pair y .nil))
    (header : s headerPort = tape (MainSettledFieldCm.header N n Q r seed))
    (book : s bookPort = tape (MainSettledProbeCountCm.raw P x)) :
    ∃ first, Strong n leaf first ∧
      let out := MainSettledFieldCm.packet N n extra seed first
        (MainSettledProbeCountCm.countPacket (MainSettledProbeCountCm.raw P x) (MainSettledProbeCountCm.count P))
      let input := MainSettledFieldCm.input extra (MainSettledFieldCm.header N n Q r seed)
        (MainSettledProbeCountCm.raw P x) (AcceptedFieldArchiveCm.cells rows)
      block.Exec (bank s [] [] (tape extra) []) (bank s (tape out) [] [] [.bit true])
        (fee s extra (rows.map fun y => .pair y .nil) cap (MainSettledProbeCountCm.count P) out input) := by
  obtain ⟨first, real, counted⟩ :=
    MainSettledFieldCm.counted (Q:=Q) (r:=r) P x extra seed rowMatch size nonempty
  refine ⟨first, real, ?_⟩
  have decodedRows := decode_valid (rows.map fun y => .pair y .nil)
  rw [←archive] at decodedRows
  have decoded := archive_run s (tape extra) _ decodedRows
  have physical := build_run s extra _ _ _ _ header book (TreeIO.one counted)
  simpa only [block, fee, List.length_map] using decoded.seq physical

end MainSettledReadCm

#print axioms MainSettledReadCm.run
