/- SPDX-License-Identifier: Apache-2.0 -/
module

public import DescendantExpandedSparseCm
import all SuccessfulDescendantMaskCm

@[expose] public section

/-! The reached expanded private prefix follows the same ordered mask
whose measured count drives the sparse solver. -/
noncomputable section
namespace DescendantSparseUseCm

open BitTape BitXCode BitTape.Packing
open ExpandedLedgerSurveyCm (Record rows frame row cost)
open DescendantExpandedSparseCm (Frames bank selected sparseCoins sparseAnswer answerAt statusAt)

set_option maxRecDepth 29000
set_option maxHeartbeats 2500000

structure Order (original : List T) (decisions : List Bool) where
  privateFrames : List Record
  publicFrames : List Record
  origin : T → T
  aligned : privateFrames.map (fun r=>origin r.expanded.original) = selected original decisions
  marked : ∀ r ∈ privateFrames, r.expanded.retained = true
  unmarked : ∀ r ∈ publicFrames, r.expanded.retained = false

def Order.frames {original decisions} (order : Order original decisions) :=
  order.privateFrames ++ order.publicFrames

theorem prefix_count {original decisions} (order : Order original decisions)
    (positions : original.length = decisions.length) :
    order.privateFrames.length = decisions.count true := by
  have length := congrArg List.length order.aligned
  rw [List.length_map, DescendantExpandedSparseCm.selected_count _ _ positions] at length
  exact length

theorem count_fit {original decisions} (order : Order original decisions)
    (positions : original.length = decisions.length) :
    decisions.count true ≤ (rows order.frames).length := by
  rw [← prefix_count order positions]
  simp only [rows, Order.frames, List.length_map, List.length_append]
  omega

theorem solve {original decisions} (order : Order original decisions)
    (live : Store SuccessfulDescendantMaskCm.Live Cell) (frames : Store Frames Cell)
    (positions : original.length=decisions.length)
    (stored : frames DescendantExpandedSparseCm.frameSource =
      (ExpandedSignedLedgerAppendCm.stream order.frames).reverse)
    {q : ℕ} (positive : 0<q) (quota : q≤decisions.count true)
    (limit : ℕ) (context : 0<limit) (count : order.frames.length.size≤limit)
    (fits : ∀ r ∈ order.frames, TreeIO.width (frame r)≤limit ∧ Survey.wr (row r)≤limit ∧ cost r≤limit)
    (fair : Stream) (cursor : ℕ) :
    let entry := SuccessfulDescendantMaskCm.result live decisions
    let n := decisions.count true
    let bits := sparseCoins order.frames n fair cursor
    let ans := sparseAnswer order.frames (Nat.lt_of_lt_of_le positive quota) (count_fit order positions) fair cursor
    ∃ after, DescendantExpandedSparseCm.block.Exec
        (bank entry frames (ExpandedSparseCm.start [] 0) (Compact.bin q) [] [])
        (bank entry frames after [] [.bit true] []) bits
        (DescendantExpandedSparseCm.gateFee n q+1+
          (DescendantExpandedSparseCm.frameFee order.frames+1+ExpandedSparseCm.price order.frames n limit+2)) ∧
      Draw.Covers fair cursor bits ∧
      after answerAt = Validate.binary (MaterializedRecordEncoder.width (rows order.frames)) ans ∧
      after statusAt = [.bit ans.isSome] :=
  DescendantExpandedSparseCm.solve (SuccessfulDescendantMaskCm.result live decisions) frames order.frames
    positive quota (count_fit order positions) rfl stored limit context count fits fair cursor

end DescendantSparseUseCm

#print axioms DescendantSparseUseCm.solve
