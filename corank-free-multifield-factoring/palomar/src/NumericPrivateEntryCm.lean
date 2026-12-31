/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivatePlanMountCm
public import PrivateStationFromPortsCm
public import PrivateArchiveCapMountCm
import all ScheduledPrivateTraceCm
import all PrivateStationMountCm

public section

/-! Initialize and run the actual private array from the decoded plan,
then cap its chronological archive while retaining the minimum quota. -/
noncomputable section
namespace NumericPrivateEntryCm

open BitTape BitXCode
open PrivateArrayQuotaMountCm (Query raw)
open KalaiClassLaw (Reduced)

set_option maxRecDepth 33000
set_option maxHeartbeats 5600000

abbrev Core := PrivateStationMountCm.Tape
abbrev Tape := Core ⊕ PrivateArchiveCapMountCm.Extra

@[expose] def bank (core : Store Core Cell) (extras : Store PrivateArchiveCapMountCm.Extra Cell) : Store Tape Cell :=
  Sum.elim core extras

private def station : Link Core Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def acquire : Link PrivatePlanMountCm.Tape Tape where
  toSlot i := some (.inl (.inl i))
  fromSlot | .inl (.inl i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro ((_ | _) | _) i h <;> cases h; rfl

private def cap : Link PrivateArchiveCapMountCm.Tape Tape where
  toSlot | .inl i => some (.inl (.inl (.inl i))) | .inr i => some (.inr i)
  fromSlot | .inl (.inl (.inl i)) => some (.inl i) | .inr i => some (.inr i) | _ => none
  forward := by rintro (_ | _) j h <;> cases h <;> rfl
  backward := by rintro (((_ | _) | _) | _) i h <;> cases h <;> rfl

@[expose] def completed (view : View Tape Cell) :=
  (view (.inl (.inl (.inl PrivatePlanMountCm.sharedFlag)))).isSome &&
    !(view (.inl (.inl PrivateStationMountCm.slotPort)) == some (.bit false))

private def idle := (Order.Control.one (fun (_ : View Tape Cell) _ => .stay)).draw

def block :=
  ((station.subcall PrivateStationMountCm.block).draw.seq
    (acquire.drawSub NumericPrivatePlanMountCm.acquire)).seq
    (Draw.Block.choose completed (cap.subcall PrivateArchiveCapMountCm.block).draw idle)

@[expose] def start (q : Query) (knobs probe rest : T) (publicState : Store Compact.Stack Cell) :=
  bank (PrivateStationMountCm.bank (PrivateStationMountCm.clearInput
    (NumericPrivatePlanMountCm.literal q knobs probe rest)) publicState) (fun _ => [])

theorem reached (q : Query) (knobs probe rest : T) (publicState : Store Compact.Stack Cell)
    (input : publicState .x = Compact.bin q.N)
    (I : Reduced q.N) (last : Bool) (rows : List TenScreenPrivateParityCm.Row)
    {coins : List Bool} {collectWork : ℕ}
    (collected : NumericFullPrivateAcquisitionCm.block.Exec
      (NumericFullPrivateAcquisitionCm.start q (raw q) (PrivatePlanInputCm.context (raw q)) PrivatePlanInputCm.caps)
      (NumericFullPrivateAcquisitionCm.finish q (PrivatePlanInputCm.context (raw q)) PrivatePlanInputCm.caps I last rows)
      coins collectWork) :
    let capped := rows.take (PrivateArrayQuotaMountCm.target q)
    let archive := NumericFullPrivateAcquisitionCm.finish q (PrivatePlanInputCm.context (raw q))
      PrivatePlanInputCm.caps I last rows
    let ready := PrivateArchiveCapMountCm.live archive (TreeIO.tape (PrivateQuotaPortsCm.quotas q))
      (PrivateArchiveCapCm.stream capped).reverse
    let common := TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest)
    ∃ work, block.Exec (start q knobs probe rest publicState)
      (bank (PrivateStationMountCm.bank (PrivatePlanMountCm.bank ready (Pair.setup common [] [] [])) publicState)
        (fun i => PrivateArchiveCapMountCm.bank ready (Compact.bin (PrivateArrayQuotaMountCm.target q))
          (Compact.bin (PrivateQuotaPortsCm.retained q))
          (Arena.tally (PrivateArrayQuotaMountCm.target q - rows.length))
          (PrivateArchiveCapCm.stream (rows.drop (PrivateArrayQuotaMountCm.target q))) (.inr i))) coins work := by
  intro capped archive ready common
  let initial := NumericPrivatePlanMountCm.literal q knobs probe rest
  let empty : Store PrivateArchiveCapMountCm.Extra Cell := fun _ => []
  let prepared := bank (PrivateStationMountCm.bank initial publicState) empty
  let saved := Pair.setup common [] [] []
  let current := bank (PrivateStationMountCm.bank (PrivatePlanMountCm.bank archive saved) publicState) empty
  let extra := fun i => PrivateArchiveCapMountCm.bank ready (Compact.bin (PrivateArrayQuotaMountCm.target q))
      (Compact.bin (PrivateQuotaPortsCm.retained q))
      (Arena.tally (PrivateArrayQuotaMountCm.target q - rows.length))
      (PrivateArchiveCapCm.stream (rows.drop (PrivateArrayQuotaMountCm.target q))) (.inr i)
  let final := bank (PrivateStationMountCm.bank (PrivatePlanMountCm.bank ready saved) publicState) extra
  obtain ⟨_, initialized⟩ := PrivateStationFromPortsCm.install q.N initial publicState input rfl rfl rfl rfl
  have boot := station.subrun initialized (m := start q knobs probe rest publicState) (s := prepared)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  obtain ⟨_, actual⟩ := NumericPrivatePlanMountCm.reached q knobs probe rest collected
  have slot := acquire.drawRun actual (m := prepared) (s := current)
    (fun _ => rfl) (fun _ => rfl) (by rintro ((_ | _) | _) h <;> first | rfl | cases h)
  have asked : archive PrivateArchiveCapMountCm.numerical = TreeIO.tape (PrivateArrayQuotaMountCm.output q) := rfl
  have stores : archive PrivateArchiveCapMountCm.ledger = (PrivateArchiveCapCm.stream rows).reverse := by
    change (ChronologicalPrivateSlotCm.privateStream rows).reverse = _
    simp [ChronologicalPrivateSlotCm.privateStream, PrivateArchiveCapCm.stream,
      PrivateArchiveCapCm.encode, BitTape.Packing.batch, List.flatMap_map]
  obtain ⟨_, trimmed⟩ := PrivateArchiveCapMountCm.exec archive q rows asked stores
  have erase := cap.subrun trimmed (m := current) (s := final)
    (by rintro (_ | i); rfl; cases i <;> rfl) (by rintro (_ | i); rfl; cases i <;> rfl)
    (by
      rintro (((_ | b) | _) | _) h
      · cases h
      · cases b <;> rfl
      · rfl
      · cases h)
  have yes : completed (peek current) = true := by cases last <;> rfl
  have kept := Draw.Block.choose_yes (D := idle) (cond := completed) yes erase.draw
  exact ⟨_, by simpa only [block, List.nil_append, List.append_nil] using (boot.draw.seq slot).seq kept⟩

end NumericPrivateEntryCm

#print axioms NumericPrivateEntryCm.reached
