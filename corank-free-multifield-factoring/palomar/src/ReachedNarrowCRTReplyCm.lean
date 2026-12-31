/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowDriverCm

@[expose] public section

/-! The actual solver reply is invariant when the reached parity rows,
retained count and fair cursor are unchanged. -/
noncomputable section
namespace ReachedNarrowCRTReplyCm

open BitTape BitTape.PreHit.Main
open BitSparseCost (canonical)
open SparseSolverField (width)
open ExpandedLedgerSurveyCm (Record rows sortedRows)
open DescendantExpandedSparseCm (sparseAnswer sparsePacket)
open SparseSequentialProducts (coordinates)
open scoped Classical

set_option maxRecDepth 38000
set_option maxHeartbeats 5400000

private def answer (A : List (List ℕ)) (sorted : ∀ row ∈ A, row.Pairwise (· < ·))
    {n : ℕ} (positive : 0<n) (fit : n ≤ A.length) (fair : Stream) (cursor : ℕ) : Pick.Answer :=
  let r := Fintype.card (Fin A.length)
  let c := Fintype.card (Fin (LatePublicSparseErasure.keys id A).length)
  let packet := Packet.sample n.log2 r c (width r) fair cursor
  let pattern := LedgerWiedemannCm.rowPattern A sorted
  let mark := PrivatePrefixSparseCm.mark pattern positive fit packet.1
  let seed := AutoField.seed mark
  let vectors := Law.seeds seed pattern ((),packet.2)
  (canonical seed pattern mark vectors).reply

theorem same_rows (left right : List Record) (h : rows left=rows right) {n : ℕ}
    (positive : 0<n) (fitLeft : n ≤ (rows left).length) (fitRight : n ≤ (rows right).length)
    (fair : Stream) (cursor : ℕ) :
    sparseAnswer left positive fitLeft fair cursor=sparseAnswer right positive fitRight fair cursor := by
  change answer (rows left) (sortedRows left) positive fitLeft fair cursor =
    answer (rows right) (sortedRows right) positive fitRight fair cursor
  generalize sortedRows left = sortLeft
  generalize sortedRows right = sortRight
  generalize rows left = L at *
  generalize rows right = R at *
  subst R
  rfl

end ReachedNarrowCRTReplyCm

#print axioms ReachedNarrowCRTReplyCm.same_rows
