/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompactIndexedSourceScanCm
public import NarrowCarrierArchiveFramesCm
public import BulkMarkedReportBatchCm
public import Batteries.Tactic.OpenPrivate
import all BulkMarkedReportBatchCm

public section

/-! Number the actual reached archive from its physical head. -/
noncomputable section
namespace NarrowArchiveOrdinalCm

open BitTape BitXCode BitYCost BitTape.Packing
open BitYPre (succ_apply)
open private append appended from BulkMarkedReportBatchCm

set_option maxRecDepth 32000
set_option maxHeartbeats 4200000

private def serialized := T.app (.literal (.pair TreeIO.write .nil))
  (T.arg.snd.mk (.literal .nil))
private def body := ((append serialized (.literal (Walk.cells [.last]))).mk
  (succCode.app T.arg.snd)).mk (.literal (.bit false))

def program : T := .pair body .nil
def block := Walk.block program
@[expose] def visits (i : ℕ) := 100*(TreeIO.width (num i)+i.size+1)+150

theorem counted (r : T) (i : ℕ) :
    Call program (.pair r (num i))
      (.pair (.pair (Walk.cells (segment (num i))) (num (i+1))) (.bit false)) (visits i) := by
  apply Call.body
  let e := TreeIO.frame body (.pair r (num i)) .nil
  have arg : Within .arg e (.pair r (num i)) 2 := .arg
  have enc := TreeIO.writes (num i) [] .nil
  rw [List.append_nil] at enc
  have shape : T.bits (TreeIO.word (num i))=Walk.cells (TreeIO.tape (num i)) := by
    rw [TreeIO.tape,Walk.cells_bits]
  rw [shape] at enc
  have first := Within.app Within.literal (arg.right.mk (Within.literal (y:=T.nil))) enc
  have made := appended first (Within.literal (y:=Walk.cells [.last]))
  have whole := (made.mk (succ_apply arg.right)).mk (Within.literal (y:=T.bit false))
  simpa only [Packing.segment,e,TreeIO.frame,body,serialized] using whole.mono (j:=visits i) (by
    rw [TreeIO.tape_len]; unfold visits; omega)

theorem numbered (rows : List T) (i M : ℕ) (wide : ∀ r∈rows,TreeIO.width r≤M)
    (fits : ∀ j∈List.range' i rows.length,
      visits j≤M ∧ TreeIO.width (num j)≤M ∧ TreeIO.width (num (j+1))≤M ∧
      (segment (num j)).length≤M) :
    block.Exec (Walk.place (batch id rows) (num i) [])
      (Walk.place (CompactIndexedSourceScanCm.records (List.range' i rows.length)) (num (i+rows.length)) [])
      (Walk.price program M rows.length) := by
  apply Walk.Rounds.exec
  induction rows generalizing i with
  | nil => exact .stop _
  | cons row rs ih =>
    have here : i∈List.range' i (row::rs).length := by simp [List.range'_succ]
    obtain ⟨v,ctx,next,data⟩ := fits i here
    have front : Walk.Step program M row (num i) (segment (num i)) (num (i+1)) :=
      ⟨_,counted row i,v,wide _ List.mem_cons_self,ctx,next,data⟩
    have rest := ih (i+1) (fun r h=>wide r (List.mem_cons_of_mem _ h)) (by
      intro j h
      apply fits j
      simpa only [List.length_cons,List.range'_succ,List.mem_cons] using Or.inr h)
    simpa only [List.length_cons,batch,List.flatMap_cons,id_eq,CompactIndexedSourceScanCm.records,
      List.range'_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Walk.Rounds.step front rest

end NarrowArchiveOrdinalCm

#print axioms NarrowArchiveOrdinalCm.numbered
