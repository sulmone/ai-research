module

public import BitTapeLink
public import BitTapeMerge
public import BitTapeOrder
public import BitTapeRadix
public import Link4LazyPeelingTMGlue
import all BitTapeLink
import all BitTapeMerge
import all BitTapeOrder
import all BitTapeRadix

public section

namespace CrossBandAnchorCascade

open BitTape
open scoped BigOperators

private def onEdgeTape : Link StableRadix.Stack Merge.Stack where
  toSlot
    | .src => some .edges
    | _ => none
  fromSlot
    | .edges => some .src
    | _ => none
  forward := by intro i j; cases i <;> cases j <;> simp
  backward := by intro j i; cases j <;> cases i <;> simp

private def mergeLink : Link Merge.Stack Merge.Stack where
  toSlot := some
  fromSlot := some
  forward := by intro _ _ h; cases h; rfl
  backward := by intro _ _ h; cases h; rfl

/-- Sort the request tape in place, then join it with the ordered
table of already selected anchor rows. -/
def sortAndJoin : Block Merge.Stack :=
  (onEdgeTape.call StableRadix.rule .start .done StableRadix.stopped).seq
    (mergeLink.call Merge.rule .start .done Merge.stopped)

@[expose] def requestRows (w : ℕ) (es : List (ℕ × ℕ)) : List Row :=
  es.map (fun e => (e.1, low e.2 w))

@[expose] def joinPrice (w b : ℕ) (edges : List (ℕ × ℕ)) (rows : List Row) : ℕ :=
  w * (3 * (input w (requestRows w edges)).length + 3) + 1 + 1 +
    (edges.length + rows.length + 1) * (10 * (w + b) + 30)

theorem sortAndJoin_exec {w b : ℕ} {edges : List (ℕ × ℕ)} {rows : List Row}
    (edgeKeys : ∀ e ∈ edges, e.1 < 2^w) (rowWidths : ∀ row ∈ rows, row.1 < 2^w ∧ row.2.length ≤ b)
    (rowOrder : SparseSequentialJoin.Ordered rows) :
    sortAndJoin.Exec (Merge.setup (input w (requestRows w edges)) (output w rows) [])
      (Merge.setup (Merge.support w (SparseSequentialJoin.sortedEdges edges)) (output w rows)
        (input w (SparseSequentialJoin.attach (SparseSequentialJoin.sortedEdges edges) rows)))
      (joinPrice w b edges rows) := by
  let sorted := SparseSequentialJoin.sortedEdges edges
  have perm : sorted.Perm edges := List.mergeSort_perm _ _
  have widths : ∀ e ∈ requestRows w edges, e.1 < 2^w := by
    intro _ found
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp found
    exact edgeKeys e he
  have radixEq : radix w (requestRows w edges) = requestRows w sorted := by
    rw [radix_eq_mergeSort widths]
    unfold sorted requestRows SparseSequentialJoin.sortedEdges
    rw [List.map_mergeSort]
    intro a ha b hb
    rfl
  have sorter := StableRadix.runs_sharp w (requestRows w edges)
  rw [radixEq] at sorter
  have sortExec := onEdgeTape.invoke StableRadix.stopped sorter
    (m := Merge.setup (input w (requestRows w edges)) (output w rows) [])
    (s := Merge.setup (Merge.support w sorted) (output w rows) [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro j empty; cases j <;> first | rfl | cases empty)
  have join := Merge.run (b := b) (es := sorted) (xs := rows)
    (fun e he => edgeKeys e (perm.subset he)) rowWidths
  rw [SparseSequentialJoin.merge_correct _ _ _ (SparseSequentialJoin.ordered_edges edges) rowOrder le_rfl] at join
  have joinExec := mergeLink.invoke Merge.stopped join
    (m := Merge.setup (Merge.support w sorted) (output w rows) [])
    (s := Merge.setup (Merge.support w sorted) (output w rows)
      (input w (SparseSequentialJoin.attach sorted rows)))
    (by intro i; rfl) (by intro i; rfl) (by intro i empty; cases empty)
  simpa only [sortAndJoin, joinPrice, perm.length_eq] using sortExec.seq joinExec

/-- The same loop body and finite tape set handle every number of bands.
The per-band specification must account for generating the next store. -/
theorem allBands_paid {I : Type} (band : Block I) (gate : I)
    (store : ℕ → Store I Cell) (work : ℕ → ℕ) (finished : store 0 gate = [])
    (step : ∀ j, store (j + 1) gate ≠ [] ∧ band.Exec (store (j + 1)) (store j) (work j))
    (count : ℕ) :
    (band.loop gate).Paid (store count) (store 0)
      (2 * ((∑ j ∈ Finset.range count, (work j + 2)) + 1)) := by
  have run (n : ℕ) : (band.loop gate).Exec (store n) (store 0)
      ((∑ j ∈ Finset.range n, (work j + 2)) + 1) := by
    induction n with
    | zero => simpa using band.exit finished
    | succ j ih =>
      have next := (step j).2.iter (step j).1 ih
      apply next.mono
      rw [Finset.sum_range_succ]
      omega
  exact (run count).paid

end CrossBandAnchorCascade

#print axioms CrossBandAnchorCascade.sortAndJoin_exec
#print axioms CrossBandAnchorCascade.allBands_paid
