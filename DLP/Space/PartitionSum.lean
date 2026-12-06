module

public import DLP.Space.PartitionIndex
public import GeneralPieces.Half.Order

@[expose] public section

namespace DLP.Space

open Finset AppHalfPieces ClauseBound.Part
open GeneralPieces (ptn)
open GeneralPieces.Half

/-- A sum over ranks can be identified with the sum over the corresponding
partitions, preserving the exact Appendix B order in the lookup. -/
theorem sum_partitionAt {R : Type} [AddCommMonoid R] (W K w : ℕ)
    (hw : w ≤ W) (hk : w ≤ K) (f : Ptn → R) :
    ∑ j ∈ range (countAt (partitionCounts W K) w w),
      f (ptn (partitionAt (partitionCounts W K) w w j)) = ∑ ν ∈ ptns w, f ν := by
  classical
  rw [countAt_partitionCounts hw hk]
  change (∑ j ∈ range (partsOf w).length,
    f (ptn (partitionAt (partitionCounts W K) w w j))) = _
  have hmem {j : ℕ} (hj : j < (partsOf w).length) :
      partitionAt (partitionCounts W K) w w j = (partsOf w)[j] := by
    rw [partitionAt_eq hw hk hj]
    exact List.getD_eq_getElem (partsOf w) [] hj
  refine sum_bij (fun j _ => ptn (partitionAt (partitionCounts W K) w w j)) ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro j hj
    obtain ⟨hs, hp, _⟩ := mem_partsOf.mp
      (List.getElem_mem (l := partsOf w) (n := j) (mem_range.mp hj))
    rw [hmem (mem_range.mp hj), GeneralPieces.Ring.mem_ptns, wt_ptn hp, hs]
  · intro j hj k hk' he
    rw [hmem (mem_range.mp hj), hmem (mem_range.mp hk')] at he
    exact (lexNum_partsOf w j (mem_range.mp hj)).symm.trans
      ((congrArg (lexNum w) he).trans (lexNum_partsOf w k (mem_range.mp hk')))
  · intro ν hν
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem (desc_mem_partsOf hν)
    exact ⟨j, mem_range.mpr hj, by rw [hmem hj, he, ptn_desc]⟩

end DLP.Space
