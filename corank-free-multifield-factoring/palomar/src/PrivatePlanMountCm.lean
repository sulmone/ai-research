/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivatePlanInputCm
public import FullPrivateAcquisitionCm

public section

/-! Route the two decoded private frames into the collector's original
inputs and preserve the common numerical plan on its own tape. -/
noncomputable section
namespace PrivatePlanMountCm

open BitTape BitXCode
open PrivateArrayQuotaMountCm (Query)

abbrev Acquisition := PrivateAcquisitionCm.Tape
abbrev Tape := Acquisition ⊕ Pair.Port

@[expose] def bank (m : Store Acquisition Cell) (kept : Store Pair.Port Cell) : Store Tape Cell
  | .inl i => m i
  | .inr .first | .inr .second => []
  | .inr i => kept i

@[expose] def shared : Acquisition := .inl (.inl .boot)
@[expose] def quotas : Acquisition := .inl (.inr .x)
@[expose] def sharedFlag : Acquisition := .inr (.inl .second)
@[expose] def quotaFlag : Acquisition := .inl (.inr .second)

private def decode : Link Pair.Port Tape where
  toSlot
    | .x => some (.inr .x) | .arg => some (.inr .arg)
    | .first => some (.inl shared) | .second => some (.inl quotas)
  fromSlot
    | .inr .x => some .x | .inr .arg => some .arg
    | .inl (.inl (.inl .boot)) => some .first
    | .inl (.inl (.inr .x)) => some .second
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (((a | b) | _) | r) i h
    · cases a <;> cases h
      rfl
    · cases b <;> cases h
      rfl
    · cases h
    · cases r <;> cases h <;> rfl

private def arm (_ : View Tape Cell) : Tape → Cmd Cell
  | .inl (.inr (.inl .second)) | .inl (.inl (.inr .second)) => .push (.bit true)
  | _ => .stay

def block := (decode.subcall PrivatePlanInputCm.block).seq (Order.Control.one arm)

@[expose] def pre (q : Query) (x y : List Cell) (live : Bool) : Store Acquisition Cell :=
  PrivateAcquisitionCm.bank
    (PrivateBootPreparationCm.bank (PrivateBootArrayCm.bank x [] [] [] [])
      (Pair.setup y [] [] (Compact.bin live.toNat)))
    (Pair.setup [] [] [] (Compact.bin live.toNat)) (PrivateAcquisitionCm.startTrace q.N [])

@[expose] def literal (q : Query) (knobs probe rest : T) (k limit : ℕ) :=
  bank (pre q [] [] false)
    (Pair.setup (TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest))
      (Compact.bin (BitYBatch.pack k limit)) [] [])

theorem ready (q : Query) (knobs probe rest : T) (k limit : ℕ) :
    let original := TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest)
    let ctx := PrivatePlanInputCm.context k
    let caps := PrivatePlanInputCm.caps
    ∃ work, block.Exec (literal q knobs probe rest k limit)
      (bank (FullPrivateAcquisitionCm.start q k ctx caps) (Pair.setup original [] [] [])) work := by
  intro original ctx caps
  let x := TreeIO.tape (PrivateSharedBootCm.input q.N k ctx caps)
  let y := TreeIO.tape (PrivateArrayQuotaMountCm.input q)
  let mid := bank (pre q x y false) (Pair.setup original [] [] [])
  let done := bank (FullPrivateAcquisitionCm.start q k ctx caps) (Pair.setup original [] [] [])
  obtain ⟨_, installed⟩ := PrivatePlanInputCm.exec q knobs probe rest k limit
  have former := decode.subrun installed (m := literal q knobs probe rest k limit) (s := mid)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (((a | b) | (i | c)) | d) h
      · cases a <;> first | rfl | cases h
      · cases b <;> first | rfl | cases h
      · cases i <;> rfl
      · rcases c with (_ | flag)
        · rfl
        · cases flag <;> rfl
      · cases d <;> first | rfl | cases h)
  have armed := Order.Control.exec arm mid done (by
    rintro (((a | b) | (i | (_ | flag))) | d)
    · cases a <;> rfl
    · cases b <;> rfl
    · cases i <;> rfl
    · rfl
    · cases flag <;> rfl
    · cases d <;> rfl)
  exact ⟨_, former.seq armed⟩

private def collector : Link Acquisition Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

def acquire := block.draw.seq (collector.drawSub FullPrivateAcquisitionCm.block)

theorem reached (q : Query) (knobs probe rest : T) (k limit : ℕ)
    {out : Store Acquisition Cell} {coins : List Bool} {work : ℕ}
    (actual : FullPrivateAcquisitionCm.block.Exec
      (FullPrivateAcquisitionCm.start q k (PrivatePlanInputCm.context k) PrivatePlanInputCm.caps) out coins work) :
    ∃ paid, acquire.Exec (literal q knobs probe rest k limit)
      (bank out (Pair.setup (TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest)) [] [] [])) coins paid := by
  obtain ⟨prepare, prepared⟩ := ready q knobs probe rest k limit
  let saved := Pair.setup (TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest)) [] [] []
  have mounted := collector.drawRun actual
    (m := bank (FullPrivateAcquisitionCm.start q k (PrivatePlanInputCm.context k) PrivatePlanInputCm.caps) saved)
    (s := bank out saved)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | d) h; cases h; cases d <;> rfl)
  exact ⟨prepare+1+work, by simpa only [acquire, List.nil_append] using prepared.draw.seq mounted⟩

end PrivatePlanMountCm

#print axioms PrivatePlanMountCm.ready
#print axioms PrivatePlanMountCm.reached
