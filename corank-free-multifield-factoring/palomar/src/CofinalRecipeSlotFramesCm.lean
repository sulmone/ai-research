/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowAcceptedOrdinalCm
public import Batteries.Tactic.OpenPrivate
public import BulkMarkedReportBatchCm
import all BulkMarkedReportBatchCm

public section

/-! Number accepted narrow fields in their reached archive order and
serialize their mixed-family slot keys. -/
noncomputable section
namespace CofinalRecipeSlotFramesCm

open BitTape BitXCode BitYCost BitTape.Packing
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)
open NarrowAcceptedOrdinalCm (raw keep)
open private append appended from BulkMarkedReportBatchCm

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 5500000

@[expose] def slot (i : ℕ) : T := .pair (num i) .nil

@[expose] def slots (i n : ℕ) := (List.range' i n).flatMap (fun j=>Packing.segment (slot j))
@[expose] def leading : List Cell := Packing.segment T.nil++Packing.segment (slot 0)

private def serialized := T.app (.literal (.pair TreeIO.write .nil))
  ((T.arg.snd.mk (.literal .nil)).mk (.literal .nil))
private def emit := ((append serialized (.literal (Walk.cells [.last]))).mk
  (succCode.app T.arg.snd)).mk (.literal (.bit false))
private def skip := ((T.literal .nil).mk T.arg.snd).mk (.literal (.bit false))
private def body := T.branch T.arg.fst.fst.fst skip (T.branch T.arg.fst.fst.fst.snd emit skip)

def program : T := .pair body .nil
def block := Walk.block program

@[expose] def fee (i : ℕ) := 100*(TreeIO.width (slot i)+i.size+1)+200

theorem counted {N n : ℕ} {o : Outcome N (Accepted n)} {y : T}
    (valid : OutcomeR N (Strong n) o y) (i : ℕ) :
    Call program (.pair (raw y) (num i))
      (.pair (.pair (Walk.cells (if keep o then Packing.segment (slot i) else []))
        (num (i + (keep o).toNat))) (.bit false)) (fee i) := by
  apply Call.body
  let e := TreeIO.frame body (.pair (raw y) (num i)) .nil
  have arg : Within .arg e (.pair (raw y) (num i)) 2 := .arg
  have tag := arg.left.left.fst
  have no := ((Within.literal (y:=T.nil)).mk arg.right).mk (Within.literal (y:=T.bit false))
  have enc := TreeIO.writes (slot i) [] .nil
  rw [List.append_nil] at enc
  have shape : T.bits (TreeIO.word (slot i))=Walk.cells (TreeIO.tape (slot i)) := by
    rw [TreeIO.tape,Walk.cells_bits]
  rw [shape] at enc
  have data := Within.app Within.literal ((arg.right.mk (Within.literal (y:=T.nil))).mk
    (Within.literal (y:=T.nil))) enc
  have serialized : Within serialized e (Walk.cells (TreeIO.tape (slot i))) _ := data
  have made := appended serialized (Within.literal (y:=Walk.cells [.last]))
  have yes := (made.mk (BitYPre.succ_apply arg.right)).mk (Within.literal (y:=T.bit false))
  cases o with
  | failed =>
    rw [valid.1] at tag
    simpa only [e,TreeIO.frame,body,skip,keep,ite_false,Bool.false_eq_true,Bool.toNat_false,Nat.add_zero,Walk.cells]
      using (tag.no no).mono (j:=fee i) (by unfold fee; omega)
  | factor d ok =>
    rw [valid.1] at tag
    simpa only [e,TreeIO.frame,body,skip,keep,ite_false,Bool.false_eq_true,Bool.toNat_false,Nat.add_zero,Walk.cells]
      using (tag.yes (tag.right.yes no)).mono (j:=fee i) (by unfold fee; omega)
  | row a =>
    rw [valid.1] at tag
    simpa only [e,TreeIO.frame,body,emit,keep,ite_true,Bool.toNat_true,Packing.segment]
      using (tag.yes (tag.right.no yes)).mono (j:=fee i) (by rw [TreeIO.tape_len]; unfold fee; omega)

@[expose] def numeric (M i : ℕ) := fee i ≤ M ∧ TreeIO.width (num i) ≤ M ∧
  TreeIO.width (num (i+1)) ≤ M ∧ (Packing.segment (slot i)).length ≤ M

theorem numbered {N n : ℕ} {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (i M : ℕ)
    (wide : ∀ r∈rows,TreeIO.width (raw r) ≤ M)
    (fits : ∀ j,i ≤ j → j ≤ i + (AcceptedFieldArchiveCm.accepted outs).length → numeric M j) :
    let count := (AcceptedFieldArchiveCm.accepted outs).length
    block.Exec (Walk.place (batch raw rows) (num i) []) (Walk.place (slots i count) (num (i + count)) [])
      (Walk.price program M rows.length) := by
  intro count
  apply Walk.Rounds.exec
  induction valid generalizing i with
  | nil=>exact .stop _
  | @cons o y os ys relation tail ih =>
    let j := i + (keep o).toNat
    let accepted := (AcceptedFieldArchiveCm.accepted os).length
    have length : (AcceptedFieldArchiveCm.accepted (o::os)).length=(keep o).toNat+accepted := by
      cases o <;> simp [AcceptedFieldArchiveCm.accepted,keep,accepted,Nat.add_comm]
    obtain ⟨room,before,after,written⟩ := fits i le_rfl (Nat.le_add_right _ _)
    have room' : TreeIO.width (num j) ≤ M := by
      cases flag : keep o
      · simpa only [j,flag,Bool.toNat_false,Nat.add_zero] using before
      · simpa only [j,flag,Bool.toNat_true] using after
    have frameFits : (if keep o then Packing.segment (slot i) else []).length ≤ M := by
      cases keep o <;> simp [written]
    have one : Walk.Step program M (raw y) (num i) (if keep o then Packing.segment (slot i) else []) (num j) :=
      ⟨_,counted relation i,room,wide _ List.mem_cons_self,before,room',frameFits⟩
    have advance : i + (AcceptedFieldArchiveCm.accepted (o::os)).length=j + accepted := by
      rw [length]; exact (Nat.add_assoc _ _ _).symm
    have rest := ih j (fun r h=>wide r (List.mem_cons_of_mem _ h)) (by
      intro q lower upper
      exact fits q ((Nat.le_add_right _ _).trans lower) (advance.symm ▸ upper))
    have numbers : slots i ((keep o).toNat+accepted)=
        (if keep o then Packing.segment (slot i) else [])++slots j accepted := by
      cases flag : keep o
      · simp [flag,j]
      · rw [Bool.toNat_true,Nat.add_comm 1 accepted,slots,List.range'_succ]
        simp [slots,j,flag]
    change Walk.Rounds program M (batch raw (y::ys)) (num i)
      (slots i (AcceptedFieldArchiveCm.accepted (o::os)).length)
      (num (i + (AcceptedFieldArchiveCm.accepted (o::os)).length)) (y::ys).length
    rw [advance,length,numbers]
    exact .step one rest

end CofinalRecipeSlotFramesCm

#print axioms CofinalRecipeSlotFramesCm.counted
#print axioms CofinalRecipeSlotFramesCm.numbered
