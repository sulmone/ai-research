/- SPDX-License-Identifier: Apache-2.0 -/
module

public import InitialMainSignedLedgerCm
public import HistoryDemandSurveyCm
public import BulkMarkedReportBatchCm
public import Batteries.Tactic.OpenPrivate
import all BulkMarkedReportBatchCm

public section

/-! Project the numbered Main receipts from the actual signed archive.
The bulk and history demand readers use the same reverse receipt stream. -/
noncomputable section
namespace MainReceiptProjectionCm

open BitTape BitXCode BitYCost BitTape.Packing
open InitialMainSignedLedgerCm (ReachedRow)
open ExpandedRadixRecoveryCm (injection)
open private append appended from BulkMarkedReportBatchCm

set_option maxRecDepth 34000
set_option maxHeartbeats 6200000

private def serialize := T.app (.literal (.pair TreeIO.write .nil))
  (T.arg.fst.fst.snd.mk (.literal .nil))
private def body := ((append serialize (.literal (Walk.cells [.last]))).mk T.arg.snd).mk
  (.literal (.bit false))
def program : T := .pair body .nil
@[expose] def visit (receipt : T) := 120*(TreeIO.width receipt+1)+50

theorem counted {N : ℕ} (lo hi : ℕ) (r : ReachedRow N) :
    Call program (.pair (r.output 0 lo hi) .nil)
      (.pair (.pair (Walk.cells (segment (r.receipt lo hi))) .nil) (.bit false))
      (visit (r.receipt lo hi)) := by
  apply Call.body
  let env := TreeIO.frame body (.pair (r.output 0 lo hi) .nil) .nil
  have a : Within .arg env (.pair (r.output 0 lo hi) .nil) 2 := .arg
  let result := r.receipt lo hi
  have cell : Within T.arg.fst.fst.snd env result 5 := a.left.left.right
  have code := TreeIO.writes result [] .nil
  rw [List.append_nil] at code
  have word : T.bits (TreeIO.word result)=Walk.cells (TreeIO.tape result) := by
    rw [TreeIO.tape,Walk.cells_bits]
  rw [word] at code
  have raw := Within.app Within.literal (cell.mk (Within.literal (y:=T.nil))) code
  have packed := appended raw (Within.literal (y:=Walk.cells [.last]))
  simpa only [env,TreeIO.frame,body,serialize,Packing.segment,result] using
    ((packed.mk a.right).mk (Within.literal (y:=T.bit false))).mono (by
      unfold visit
      rw [TreeIO.tape_len]
      dsimp only [result]
      omega)

def scan := (Walk.once program).loop .src

@[expose] def fits {N : ℕ} (lo hi M : ℕ) (rs : List (ReachedRow N)) :=
  ∀ r∈rs, visit (r.receipt lo hi)≤M ∧ TreeIO.width (r.output 0 lo hi)≤M ∧
    TreeIO.width T.nil≤M ∧ (segment (r.receipt lo hi)).length≤M

theorem scanned {N : ℕ} (lo hi M : ℕ) (rs : List (ReachedRow N)) (prior : List Cell)
    (fit : fits lo hi M rs) :
    scan.Exec (Walk.place (batch (ReachedRow.output 0 lo hi) rs) .nil prior)
      (Walk.place [] .nil ((batch (ReachedRow.receipt lo hi) rs).reverse++prior))
      (rs.length*(Walk.unit program M+2)+1) := by
  apply Walk.Rounds.loop
  apply Walk.all
  intro r h
  obtain ⟨paid,input,small,out⟩ := fit r h
  exact ⟨_,counted lo hi r,paid,input,small,small,out⟩

end MainReceiptProjectionCm

#print axioms MainReceiptProjectionCm.scanned
