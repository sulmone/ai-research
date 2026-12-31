/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivatePlanMountCm
public import NumericPrivatePlanInputCm
public import NumericFullPrivateAcquisitionCm
public import Batteries.Tactic.OpenPrivate
import all PrivatePlanMountCm

public section

/-! Mount the actual raw-horizon frames on the same chronological
private tapes. No separate class precision input is supplied. -/
noncomputable section
namespace NumericPrivatePlanMountCm

open BitTape BitXCode
open PrivateArrayQuotaMountCm (Query)
open PrivatePlanMountCm (Acquisition Tape bank pre)
open private decode arm collector from PrivatePlanMountCm

def block := (decode.subcall NumericPrivatePlanInputCm.block).seq (Order.Control.one arm)

@[expose] def literal (q : Query) (knobs probe rest : T) :=
  bank (pre q [] [] false)
    (Pair.setup (TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest))
      [] [] [])

theorem ready (q : Query) (knobs probe rest : T) :
    let original := TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest)
    let ctx := PrivatePlanInputCm.context (PrivateArrayQuotaMountCm.raw q)
    let caps := PrivatePlanInputCm.caps
    ∃ work, block.Exec (literal q knobs probe rest)
      (bank (NumericFullPrivateAcquisitionCm.start q (PrivateArrayQuotaMountCm.raw q) ctx caps) (Pair.setup original [] [] [])) work := by
  intro original ctx caps
  let x := TreeIO.tape (NumericPrivatePlanInputCm.request q)
  let y := TreeIO.tape (PrivateArrayQuotaMountCm.input q)
  let mid := bank (pre q x y false) (Pair.setup original [] [] [])
  let done := bank (NumericFullPrivateAcquisitionCm.start q (PrivateArrayQuotaMountCm.raw q) ctx caps) (Pair.setup original [] [] [])
  obtain ⟨_, installed⟩ := NumericPrivatePlanInputCm.exec q knobs probe rest
  have former := decode.subrun installed (m := literal q knobs probe rest) (s := mid)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (((a | b) | (i | c)) | d) h
      · cases a <;> first | rfl | cases h
      · cases b <;> first | rfl | cases h
      · cases i <;> rfl
      · rcases c with (_ | flag)
        · rfl
        · cases flag <;> rfl
      · cases d <;> rfl)
  have armed := Order.Control.exec arm mid done (by
    rintro (((a | b) | (i | (_ | flag))) | d)
    · cases a <;> rfl
    · cases b <;> rfl
    · cases i <;> rfl
    · rfl
    · cases flag <;> rfl
    · cases d <;> rfl)
  exact ⟨_, former.seq armed⟩

def acquire := block.draw.seq (collector.drawSub NumericFullPrivateAcquisitionCm.block)

theorem reached (q : Query) (knobs probe rest : T)
    {out : Store Acquisition Cell} {coins : List Bool} {work : ℕ}
    (actual : NumericFullPrivateAcquisitionCm.block.Exec
      (NumericFullPrivateAcquisitionCm.start q (PrivateArrayQuotaMountCm.raw q) (PrivatePlanInputCm.context (PrivateArrayQuotaMountCm.raw q)) PrivatePlanInputCm.caps) out coins work) :
    ∃ paid, acquire.Exec (literal q knobs probe rest)
      (bank out (Pair.setup (TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest)) [] [] [])) coins paid := by
  obtain ⟨prepare, prepared⟩ := ready q knobs probe rest
  let saved := Pair.setup (TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest)) [] [] []
  have mounted := collector.drawRun actual
    (m := bank (NumericFullPrivateAcquisitionCm.start q (PrivateArrayQuotaMountCm.raw q) (PrivatePlanInputCm.context (PrivateArrayQuotaMountCm.raw q)) PrivatePlanInputCm.caps) saved)
    (s := bank out saved)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | d) h; cases h; cases d <;> rfl)
  exact ⟨prepare+1+work, by simpa only [acquire, List.nil_append] using prepared.draw.seq mounted⟩

end NumericPrivatePlanMountCm

#print axioms NumericPrivatePlanMountCm.ready
#print axioms NumericPrivatePlanMountCm.reached
