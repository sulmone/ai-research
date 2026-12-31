/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideMainDemandCm
public import BitTapePackQueueLap
import all BitTapePackQueueLap

public section

/-! Read the next generated wide source key and pair it with the
resident auxiliary field and the current disjoint ordinal. -/
noncomputable section
namespace WideAuxJobInputCm

open BitTape BitXCode BitYCost BitTape.Packing
open BitTape.Packing.Queue (Reg place invoke callback)
open TreeIO (tape width)
open RelaxedTerminalQueueCm (label records)

set_option maxRecDepth 31000
set_option maxHeartbeats 2900000

@[expose] def context (ordinal : ℕ) (field : T) := T.pair (num ordinal) field
@[expose] def input (ordinal p : ℕ) (field : T) := T.pair (.pair (num ordinal) (num p)) field

private def addressLink : Link RelaxedTerminalQueueCm.Header.Tape Reg where
  toSlot | .pending => some .src | .address => some .digits | .reverse => none
  fromSlot | .src => some .pending | .digits => some .address | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

private def addressRead :=
  addressLink.call RelaxedTerminalQueueCm.Header.rule .take .done RelaxedTerminalQueueCm.Header.stopped
private def clearAddress := Block.clear Reg.digits

@[expose] def code : T :=
  .pair ((T.arg.fst.fst.mk T.arg.snd.fst).mk T.arg.fst.snd |>.mk (.literal (.bit true))) .nil

private def format := callback.subcall (TreeIO.body code)

def prepare := ((BitTape.Packing.Queue.Read.block.seq addressRead).seq clearAddress).seq format

theorem counted (i p : ℕ) (field : T) :
    Call code (.pair (context i field) (label p)) (.pair (input i p field) (.bit true)) 18 := by
  apply Call.body
  let env := TreeIO.frame code.left (.pair (context i field) (label p)) .nil
  have x : Within .arg env (.pair (context i field) (label p)) 2 := .arg
  exact (((x.left.left.mk x.right.left).mk x.left.right).mk Within.literal).mono (by decide)

private theorem take_address (a rest ctx log flag arg : List Cell) (clean : Cell.last ∉ a) :
    addressRead.Exec (BitTape.Packing.Queue.mem (a++[.last]++rest) ctx [] log flag arg [])
      (BitTape.Packing.Queue.mem rest ctx a log flag arg []) (2*a.length+2) := by
  have first := RelaxedTerminalQueueCm.Header.take a rest [] clean
  have second := RelaxedTerminalQueueCm.Header.back rest [] a.reverse
  rw [List.append_nil] at first
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at second
  have run := (first.trans second).mono (show _ ≤ 2*a.length+2 by omega)
  simpa only [addressRead, List.append_assoc, List.singleton_append] using
    addressLink.invoke RelaxedTerminalQueueCm.Header.stopped run
      (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
      (by intro i h; cases i <;> first | rfl | cases h)

@[expose] def fee (w i p : ℕ) (field : T) :=
  let a := (RelaxedTerminalQueueCm.records w [p]).length - ((segment (label p)).length+1)
  (2*width (label p)+2*width (context i field)+4) + 1 + (2*a+2) + 1 + (a+2) + 1 +
    TreeIO.bill code (.pair (context i field) (label p)) (input i p field) true 18

theorem load (w i p : ℕ) (ps : List ℕ) (field : T) (log : List Cell) :
    prepare.Exec (place (context i field) (records w (p::ps)) log)
      (invoke (context i field) (records w ps) log (input i p field) true) (fee w i p field) := by
  let ctx := context i field
  let pending := records w ps
  let address := TerminalLedgerCm.address w p
  let work := BitTape.Packing.Queue.mem (A:=List Cell)
  have initial : records w (p::ps) = segment (label p) ++ (address++[.last]++pending) := by
    simp [records, address, pending, List.append_assoc]
  have length : (records w [p]).length - ((segment (label p)).length+1) = address.length := by
    simp [records, address, List.length_append]
    omega
  have a := BitTape.Packing.Queue.Read.exec ctx (label p) (address++[.last]++pending) log
  rw [← initial] at a
  have clean : Cell.last ∉ address := by simp [address, TerminalLedgerCm.address, bits]
  have b := take_address address pending (tape ctx) log [Cell.bit true] (tape (.pair ctx (label p))) clean
  have c := Block.clear_exec Reg.digits
    (m:=work pending (tape ctx) address log [Cell.bit true] (tape (.pair ctx (label p))) [])
    (s:=invoke ctx pending log (.pair ctx (label p)) true)
    (a:=address) rfl rfl (by intro j h; cases j <;> first | rfl | exact (h rfl).elim)
  have d := callback.subrun (TreeIO.one (counted i p field))
    (m:=invoke ctx pending log (.pair ctx (label p)) true)
    (s:=invoke ctx pending log (input i p field) true)
    (by intro j; cases j <;> rfl) (by intro j; cases j <;> rfl)
    (by intro j h; cases j <;> first | rfl | cases h)
  simpa only [fee, length, prepare, format, addressRead, clearAddress] using ((a.seq b).seq c).seq d

@[expose] def origin (privateCount narrowTop : ℕ) := privateCount + 2*narrowTop

theorem disjoint (privateCount narrowTop narrowOrdinal widePosition : ℕ)
    (narrow : narrowOrdinal < origin privateCount narrowTop) :
    narrowOrdinal < origin privateCount narrowTop + widePosition :=
  narrow.trans_le (Nat.le_add_right _ _)

end WideAuxJobInputCm

#print axioms WideAuxJobInputCm.load
