/- SPDX-License-Identifier: Apache-2.0 -/
module

public import OriginalScheduledPrivateCm
public import Batteries.Tactic.OpenPrivate
import all PrivatePlanMountCm
import all PlannedPrivateEntryCm
import all NumericPrivatePlanMountCm
import all NumericPrivatePlanInputCm

@[expose] public section

/-! Bill the actual packed plan decoder and the numerical private query
reader while retaining the original public modulus, index, and cutoff. -/
noncomputable section
namespace NumericPrivatePlanBillCm

open BitTape BitXCode
open PrivateArrayQuotaMountCm (Query raw)
open NumericPrivatePlanMountCm (literal)
open PrivatePlanMountCm (Acquisition bank pre)
open private decode arm collector from PrivatePlanMountCm

set_option maxRecDepth 33000
set_option maxHeartbeats 5700000

def inputPrice (q : Query) (knobs probe rest : T) : ℕ :=
  let saved := PrivatePlanInputCm.saved q knobs probe rest
  Pair.cost (TreeIO.token saved) 0
    (BitZGate.fuel NumericPrivatePlanInputCm.code (TreeIO.token saved) 0
      (NumericPrivatePlanInputCm.visits q knobs probe rest))
    (TreeIO.token (NumericPrivatePlanInputCm.request q)) (TreeIO.token (PrivateArrayQuotaMountCm.input q))

def readyPrice (q : Query) (knobs probe rest : T) : ℕ := inputPrice q knobs probe rest+2

theorem input (q : Query) (knobs probe rest : T) :
    let x := TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest)
    NumericPrivatePlanInputCm.block.Exec (Pair.setup x [] [] [])
      (Pair.setup x [] (TreeIO.tape (NumericPrivatePlanInputCm.request q))
        (TreeIO.tape (PrivateArrayQuotaMountCm.input q))) (inputPrice q knobs probe rest) := by
  intro x
  have actual := Pair.exec (NumericPrivatePlanInputCm.counted q knobs probe rest)
  have zero : Compact.bin 0 = [] :=
    List.length_eq_zero_iff.mp ((Compact.bin_len 0).trans (by decide))
  simpa only [NumericPrivatePlanInputCm.block,inputPrice,Pair.input,Pair.output,TreeIO.bin_token,x,zero] using actual

theorem ready (q : Query) (knobs probe rest : T) :
    let original := TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest)
    let ctx := PrivatePlanInputCm.context (PrivateArrayQuotaMountCm.raw q)
    let caps := PrivatePlanInputCm.caps
    NumericPrivatePlanMountCm.block.Exec (literal q knobs probe rest)
      (bank (NumericFullPrivateAcquisitionCm.start q (PrivateArrayQuotaMountCm.raw q) ctx caps) (Pair.setup original [] [] [])) (readyPrice q knobs probe rest) := by
  intro original ctx caps
  let x := TreeIO.tape (NumericPrivatePlanInputCm.request q)
  let y := TreeIO.tape (PrivateArrayQuotaMountCm.input q)
  let mid := bank (pre q x y false) (Pair.setup original [] [] [])
  let done := bank (NumericFullPrivateAcquisitionCm.start q (PrivateArrayQuotaMountCm.raw q) ctx caps) (Pair.setup original [] [] [])
  have installed := input q knobs probe rest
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
  simpa only [NumericPrivatePlanMountCm.block,readyPrice] using former.seq armed

theorem reached (q : Query) (knobs probe rest : T)
    {out : Store Acquisition Cell} {coins : List Bool} {work : ℕ}
    (actual : NumericFullPrivateAcquisitionCm.block.Exec
      (NumericFullPrivateAcquisitionCm.start q (PrivateArrayQuotaMountCm.raw q) (PrivatePlanInputCm.context (PrivateArrayQuotaMountCm.raw q)) PrivatePlanInputCm.caps) out coins work) :
    NumericPrivatePlanMountCm.acquire.Exec (literal q knobs probe rest)
      (bank out (Pair.setup (TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest)) [] [] [])) coins (readyPrice q knobs probe rest+1+work) := by
  have prepared := ready q knobs probe rest
  let saved := Pair.setup (TreeIO.tape (PrivatePlanInputCm.saved q knobs probe rest)) [] [] []
  have mounted := collector.drawRun actual
    (m := bank (NumericFullPrivateAcquisitionCm.start q (PrivateArrayQuotaMountCm.raw q) (PrivatePlanInputCm.context (PrivateArrayQuotaMountCm.raw q)) PrivatePlanInputCm.caps) saved)
    (s := bank out saved)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | d) h; cases h; cases d <;> rfl)
  simpa only [NumericPrivatePlanMountCm.acquire,List.nil_append] using prepared.draw.seq mounted

namespace Decode

open PlannedPrivateEntryCm (Tape compactPort savedPlan clearSaved)
open private wire copy scratch preparedInput preparedOutput publicSlots from PlannedPrivateEntryCm

local instance : DecidableEq Tape := Classical.decEq _

def packedIndex (p : T) (padding limit : ℕ) : ℕ :=
  BitYBatch.pack (EnumeratedScheduleCm.index p padding) limit

def pairPrice (N : ℕ) (p : T) (padding limit : ℕ) : ℕ :=
  let k := packedIndex p padding limit
  Pair.cost N k (BitZGate.fuel EnumeratedScheduleCm.code N k (EnumeratedScheduleCm.visits N p padding))
    (TreeIO.token (EnumeratedScheduleCm.packet N p)) 1

def price (N : ℕ) (p : T) (padding limit : ℕ) : ℕ :=
  (3*(packedIndex p padding limit).size+4+1+pairPrice N p padding limit)+1+
    ((Compact.bin 1).length+2)

private theorem prepare_from_pair (target : Store Tape Cell) (j : List Cell) (fee : ℕ)
    (publicIndex : target (compactPort .j) = j)
    (emptyArg : target (.inr .argument) = []) (emptySeal : target (.inr .ceiling) = [])
    (body : (Pair.block EnumeratedScheduleCm.code).Exec
      (preparedInput target j) (preparedOutput target) fee) :
    PlannedPrivateEntryCm.prepare.Exec (clearSaved target) target
      ((3*j.length+4+1+fee)+1+((Compact.bin 1).length+2)) := by
  let loaded := scratch (clearSaved target) j []
  let decoded := scratch target [] (Compact.bin 1)
  have tapeInput : clearSaved target (compactPort .j) = j := publicIndex
  have copyRun : copy.Exec (clearSaved target) loaded (3 * j.length + 4) :=
    Block.copy_exec _ _ _ tapeInput emptyArg rfl (by
      rintro (_ | i) h
      · rfl
      · cases i <;> first | rfl | exact (h rfl).elim | exact emptySeal)
  have actual := wire.subrun body (m := loaded) (s := decoded)
    (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl)
    (by
      rintro (((a | b) | c) | extra) h
      · rfl
      · cases b <;> first | rfl | cases h
      · rfl
      · cases extra <;> first | rfl | cases h)
  have cleared : (Block.clear (.inr .ceiling)).Exec decoded target ((Compact.bin 1).length + 2) :=
    Block.clear_exec _ rfl emptySeal (by
      rintro (_ | i) h
      · rfl
      · cases i <;> first | rfl | exact emptyArg.symm | exact (h rfl).elim)
  simpa only [PlannedPrivateEntryCm.prepare] using (copyRun.seq actual).seq cleared

theorem prepare_exec (N : ℕ) (p : T) (padding limit cutoff : ℕ)
    (target : Store Tape Cell)
    (publicState : ∀ i, target (compactPort i) = Compact.source N
      (BitYBatch.pack (EnumeratedScheduleCm.index p padding) limit) cutoff i)
    (wanted : target savedPlan = TreeIO.tape (EnumeratedScheduleCm.packet N p))
    (emptyArg : target (.inr .argument) = []) (emptySeal : target (.inr .ceiling) = []) :
    PlannedPrivateEntryCm.prepare.Exec (clearSaved target) target (price N p padding limit) := by
  let k := BitYBatch.pack (EnumeratedScheduleCm.index p padding) limit
  have inputEq : target (compactPort .x) = Compact.bin N :=
    (publicState .x).trans (publicSlots N k cutoff).1
  have indexEq : target (compactPort .j) = Compact.bin k :=
    (publicState .j).trans (publicSlots N k cutoff).2
  have body := Pair.exec (EnumeratedScheduleCm.counted N p padding limit)
  let fee := Pair.cost N k
    (BitZGate.fuel EnumeratedScheduleCm.code N k (EnumeratedScheduleCm.visits N p padding))
    (TreeIO.token (EnumeratedScheduleCm.packet N p)) 1
  have ready : (Pair.block EnumeratedScheduleCm.code).Exec
      (preparedInput target (Compact.bin k)) (preparedOutput target) fee := by
    simpa only [preparedInput, preparedOutput, inputEq, wanted, Pair.input, Pair.output,
      TreeIO.bin_token, k, fee] using body
  simpa only [price,pairPrice,packedIndex,k,fee,Compact.bin_len] using
    prepare_from_pair target _ _ indexEq emptyArg emptySeal ready

end Decode
end NumericPrivatePlanBillCm

#print axioms NumericPrivatePlanBillCm.input
#print axioms NumericPrivatePlanBillCm.reached
#print axioms NumericPrivatePlanBillCm.Decode.prepare_exec
