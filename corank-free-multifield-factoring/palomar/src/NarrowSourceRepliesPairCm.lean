/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BulkMatchedSelectCm
public import PairedBandShellCm
public import TreeTapePairCm
public import Batteries.Tactic.OpenPrivate
public import PrivateRowChronologyCm
import all PrivateRowChronologyCm

public section

/-! Emit one exact paired reply for the current source. The local tree
call sees only that source and its one selected bulk witness. -/
noncomputable section
namespace NarrowSourceRepliesPairCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (width tape)
open ExpandedRadixRecoveryCm (injection)
open private transfer transferExec finish from PrivateRowChronologyCm

set_option maxRecDepth 35000
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 100000

abbrev Tape := BulkMatchedSelectCm.Tape ⊕ (Pair.Port ⊕ Unit)
local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (fence replies hit chosen scratch src flag ledger : List Cell) : Store Tape Cell :=
  Sum.elim (BulkMatchedSelectCm.bank fence replies hit chosen scratch)
    (Sum.elim (Pair.setup src [] [] flag) (fun _=>ledger))

@[expose] def repliesAt : Tape := .inl BulkMatchedSelectCm.repliesAt
@[expose] def fencesAt : Tape := .inl BulkMatchedSelectCm.fenceAt
@[expose] def ledgerAt : Tape := .inr (.inr ())
private def bulkAt : Tape := .inl BulkMatchedSelectCm.chosenAt
private def sourceAt : Tape := .inr (.inl .x)
private def flagAt : Tape := .inr (.inl .second)

private def payloadPort : BulkMatchedPayloadCm.Tape→Tape
  | .source=>fencesAt
  | .scratch=>.inl BulkMatchedSelectCm.scratchAt
  | .output=>sourceAt
private def payload := injection payloadPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)

private def pairPort : Once.Port→Tape | .x=>sourceAt | .out=>bulkAt
private def pair := injection pairPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)

private def workPort : Pair.Port→Tape
  | .x=>bulkAt
  | p=>.inr (.inl p)
private def evaluator := injection workPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)

private def sealPort : Bool→Tape | false=>bulkAt | true=>ledgerAt
private def ledgerLink := injection sealPort (by rintro (_|_) (_|_) h <;> cases h <;> rfl)

private def fill (v : View Tape Cell) : Tape→Cmd Cell
  | .inl (.inr true) => if (v bulkAt).isNone then .push (.bit true) else .stay
  | _ => .stay
private def seed := Order.Control.one fill
private def arm := Order.Control.one (fun (_ : View Tape Cell) p => match p with
  | .inr (.inl .second)=>.push (.bit true)
  | _=>.stay)

@[expose] def reply (source : T) : Option T→T
  | none=>.nil
  | some bulk=>PairedBandShellCm.pairReply source bulk .nil

private def treeBody : T :=
  let combined := (T.arg.fst.mk T.arg.snd).mk (.literal .nil)
  (T.branch T.arg.snd (.literal .nil) combined).mk (.literal (.bit false))
def program := T.pair treeBody .nil

theorem called (src : T) (bulk : Option T) (present : ∀ b∈bulk.toList,b≠.nil) :
    Call program (.pair src (bulk.getD .nil)) (.pair (reply src bulk) (.bit false)) 22 := by
  apply Call.body
  cases bulk with
  | none => exact ((Within.arg.right.no Within.literal).mk Within.literal).mono (by decide)
  | some b =>
    cases b with
    | nil => exact (present .nil (by simp) rfl).elim
    | pair b c =>
      exact ((Within.arg.right.yes ((Within.arg.left.mk Within.arg.right).mk Within.literal)).mk
        Within.literal).mono (by decide)

def block :=
  (((((payload.subcall (BulkMatchedPayloadCm.block true)).seq seed).seq
    (pair.subcall TreeTapePairCm.block)).seq arm).seq (evaluator.subcall (TreeIO.body program))).seq
    (ledgerLink.subcall (transfer (some .last)))

def fee (w : ℕ) (src : T) (bulk : Option T) :=
  BulkMatchedPayloadCm.fee true w (TreeIO.word src)+1+1+1+TreeTapePairCm.fee src+1+1+1+
    TreeIO.bill program (.pair src (bulk.getD .nil)) (reply src bulk) false 22+1+width (reply src bulk)+1

private theorem unmapped {I : Type} (l : Link I Tape) (p : Tape) (h : l.fromSlot p=none)
    (i : I) (on : l.toSlot i=some p) : False := by
  rw [l.forward i p on] at h
  cases h

theorem reached (w i : ℕ) (src : T) (bulk : Option T) (rest replies ledger : List Cell)
    (present : ∀ x∈bulk.toList,x≠.nil) :
    block.Exec (bank (BitTape.ready w (i,TreeIO.word src)++rest) replies []
      (bulk.elim [] tape) [] [] [] ledger)
      (bank rest replies [] [] [] [] [] ((segment (reply src bulk)).reverse++ledger))
      (fee w src bulk) := by
  let chosen := bulk.elim [] tape
  let row := bulk.getD .nil
  let x := BitTape.ready w (i,TreeIO.word src)++rest
  let stage (f b work flag log : List Cell) := bank f replies [] b [] work flag log
  have first := payload.subrun (BulkMatchedPayloadCm.reached true w i (TreeIO.word src) rest [])
    (m:=stage x chosen [] [] ledger) (s:=stage rest chosen (tape src) [] ledger)
    (by intro p; cases p <;> rfl)
    (by
      intro p
      cases p
      · rfl
      · rfl
      · exact List.append_nil _)
    (by
      rintro ((p|b)|(q|u)) h
      · cases p <;> first | rfl | exact (unmapped payload _ h .source rfl).elim
      · cases b <;> rfl
      · cases q <;> first | rfl | exact (unmapped payload _ h .output rfl).elim
      · cases u; rfl)
  have prepared : seed.Exec (stage rest chosen (tape src) [] ledger) (stage rest (tape row) (tape src) [] ledger) 1 := by
    apply Order.Control.exec
    rintro ((p|b)|(q|u))
    · rfl
    · cases b
      · rfl
      · cases bulk with
        | none => rfl
        | some z =>
          have occupied : (tape z).head?.isNone=false := by cases z <;> rfl
          change (if (tape z).head?.isNone then Cmd.push (.bit true) else .stay).act (tape z)=tape z
          rw [occupied]
          rfl
    · cases q <;> rfl
    · cases u; rfl
  have packed := pair.subrun (TreeTapePairCm.exec src row)
    (m:=stage rest (tape row) (tape src) [] ledger) (s:=stage rest (tape (.pair src row)) [] [] ledger)
    (by intro p; cases p <;> rfl) (by intro p; cases p <;> rfl) (by
      rintro ((p|b)|(q|u)) h
      · rfl
      · cases b <;> first | rfl | exact (unmapped pair _ h .out rfl).elim
      · cases q <;> first | rfl | exact (unmapped pair _ h .x rfl).elim
      · cases u; rfl)
  have armed : arm.Exec (stage rest (tape (.pair src row)) [] [] ledger)
      (stage rest (tape (.pair src row)) [] [.bit true] ledger) 1 := by
    apply Order.Control.exec
    rintro ((p|b)|(q|u))
    · rfl
    · cases b <;> rfl
    · cases q <;> rfl
    · cases u; rfl
  have built := evaluator.subrun (TreeIO.one (called src bulk present))
    (m:=stage rest (tape (.pair src row)) [] [.bit true] ledger)
    (s:=stage rest (tape (reply src bulk)) [] [] ledger)
    (by intro q; cases q <;> rfl) (by intro q; cases q <;> rfl) (by
      rintro ((p|b)|(q|u)) h
      · rfl
      · cases b <;> first | rfl | exact (unmapped evaluator _ h .x rfl).elim
      · cases q
        · rfl
        · exact (unmapped evaluator _ h .arg rfl).elim
        · exact (unmapped evaluator _ h .first rfl).elim
        · exact (unmapped evaluator _ h .second rfl).elim
      · cases u; rfl)
  have done := ledgerLink.subrun (transferExec (some .last) (tape (reply src bulk)) ledger)
    (m:=stage rest (tape (reply src bulk)) [] [] ledger)
    (s:=stage rest [] [] [] ((segment (reply src bulk)).reverse++ledger))
    (by intro q; cases q <;> rfl)
    (by
      intro q
      cases q
      · rfl
      · change finish (some .last) ((tape (reply src bulk)).reverse++ledger) =
          (segment (reply src bulk)).reverse++ledger
        simp [Packing.segment,finish,List.reverse_append])
    (by
      rintro ((p|b)|(q|u)) h
      · rfl
      · cases b <;> first | rfl | exact (unmapped ledgerLink _ h false rfl).elim
      · cases q <;> rfl
      · cases u
        exact (unmapped ledgerLink _ h true rfl).elim)
  simpa only [block,fee,row,TreeIO.tape_len,Nat.add_assoc] using (((((first.seq prepared).seq packed).seq armed).seq built).seq done)

end NarrowSourceRepliesPairCm

#print axioms NarrowSourceRepliesPairCm.reached
