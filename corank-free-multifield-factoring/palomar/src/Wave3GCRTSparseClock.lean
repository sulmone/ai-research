/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ChronologicalSparseCm
public import BitTapePipelineRate
public import BitTapeFieldSearchRate
import all BitTapePipelineRate
import all BitTapeFieldSearchRate

@[expose] public section

noncomputable section

namespace Wave3GCRTSparseClock

open BitTape BitTape.Packing BitTape.PreHit.Main
open BitYBackend (Rate Cost)
open CorrectedPrivateSurveyCm (table rows sortedRows info)
open Filter

set_option maxRecDepth 26000

theorem emitted_count (matrix : List (List ℕ)) (first : ℕ) :
    (Emit.pairs matrix first).length=(matrix.map List.length).sum := by
  induction matrix generalizing first with
  | nil => rfl
  | cons row rest ih => simp [Emit.pairs_cons,ih]

theorem actual_weight (matrix : List (List ℕ))
    (sorted : ∀ row ∈ matrix, row.Pairwise (· < ·)) :
    Pass.weight (BitSparseCost.front (LedgerWiedemannCm.rowPattern matrix sorted)) =
      (matrix.map List.length).sum := by
  have h := congrArg List.length (LedgerWiedemannCm.rowPattern_edges matrix sorted)
  simp only [List.length_map,Rank.withRank,emitted_count] at h
  exact h.symm

/-- The mark and field-preparation clocks use the realized incidence count
and the actual serialized key width. -/
theorem mark_rate {X : ℕ → Type} {a : ℝ} {b m n w j : Cost X}
    (inc : Rate a b) (rowsRate : Rate a m) (colsRate : Rate a n)
    (width : Rate 0 w) (index : Rate 0 j) :
    Rate (2*a) (fun N x => Mark.ticks (b N x) (m N x) (n N x) (w N x) (j N x)) := by
  have cap := Rates.repeated rowsRate ((inc.add rowsRate).add colsRate) width
    (BitYSparseCore.width_rate rowsRate) 11000000 4
  have run : Rate (2*a)
      (fun N x => Pipeline.ticks (b N x) (m N x) (n N x) (w N x) (SparseSolverField.width (m N x))) :=
    cap.mono (Eventually.of_forall fun N x => by
      have h := Pipeline.priced (b N x) (m N x) (n N x) (w N x) (SparseSolverField.width (m N x))
      unfold Pipeline.cap at h
      omega)
  have dial := ((Rate.c 2).left index).add (((Rate.c 2).left width).add (Rate.c 5))
  have search := FieldSearch.rate rowsRate
  exact (((dial.widen rowsRate.double.sign).add search).add
    ((Rate.c 1).widen rowsRate.double.sign)).add run |>.mono (Eventually.of_forall fun _ _ => by
      unfold Mark.ticks Mark.price AutoField.ticks
      omega)

/-- Separate the actual row survey, sparse layout mount, and input expansion
from the solver clock on the same ledger. -/
theorem sparse_exact (ps : List TenScreenPrivateParityCm.Row)
    (qs : List CorrectedPrivateSurveyCm.Public) (limit : ℕ) :
    let rs := table ps qs
    let matrix := rows rs
    let w := MaterializedRecordEncoder.width matrix
    let cols := (LatePublicSparseErasure.keys id matrix).length
    let edges := (matrix.map List.length).sum
    ChronologicalSparseCm.price ps qs limit =
      (ChronologicalPrivateSlotCm.privateStream ps).length +
        CorrectedPrivateSurveyCm.price rs limit + SparseDimensionMountCm.price (info rs) cols +
        ps.length.size + edges*(7*w+11) + 10 +
        Mark.ticks edges matrix.length cols w ps.length.log2 := by
  simp only [ChronologicalSparseCm.price, Fintype.card_fin, actual_weight, Rank.withRank,
    List.length_map, emitted_count]
  omega

end Wave3GCRTSparseClock

#print axioms Wave3GCRTSparseClock.emitted_count
#print axioms Wave3GCRTSparseClock.actual_weight
#print axioms Wave3GCRTSparseClock.mark_rate
#print axioms Wave3GCRTSparseClock.sparse_exact
