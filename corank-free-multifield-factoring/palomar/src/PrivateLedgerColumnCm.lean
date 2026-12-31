module

public import PrivateParityColumnCm
public import SparseRecordEncoder

@[expose] public section

/-! The reserved encoded key remains the private indicator in the
actual dense matrix produced by the sparse encoder. -/
namespace PrivateLedgerColumnCm

open BitTape
open scoped BigOperators

abbrev columns (table : List (List ℕ)) := Fin (LatePublicSparseErasure.keys id table).length

def matrix (table : List (List ℕ)) : Matrix (Fin table.length) (columns table) (ZMod 2) :=
  fun i j => if j ∈ LatePublicSparseErasure.supports id table table.length i then 1 else 0

theorem marker_membership (table : List (List ℕ))
    (privateRow : Fin table.length → Bool) (before : Fin table.length → List ℕ)
    (written : ∀ i, table.get i = PrivateParityColumnCm.tags (privateRow i) (before i))
    (column : columns table) (zero : (LatePublicSparseErasure.keys id table).get column = 0)
    (i : Fin table.length) :
    column ∈ LatePublicSparseErasure.supports id table table.length i ↔ privateRow i = true := by
  rw [SparseRecordEncoder.dense_column_membership Function.injective_id table i column,
    zero, written]
  exact PrivateParityColumnCm.private_entry (privateRow i) (before i)

theorem kernel_even (table : List (List ℕ))
    (privateRow : Fin table.length → Bool) (before : Fin table.length → List ℕ)
    (written : ∀ i, table.get i = PrivateParityColumnCm.tags (privateRow i) (before i))
    (column : columns table) (zero : (LatePublicSparseErasure.keys id table).get column = 0)
    (selection : Finset (Fin table.length))
    (kernel : (matrix table).transpose.mulVec (fun i => if i ∈ selection then 1 else 0) = 0) :
    Even (selection.filter (fun i => privateRow i = true)).card := by
  apply PrivateParityColumnCm.selected_even selection privateRow
  have equation := congrFun kernel column
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, matrix,
    fun i => marker_membership table privateRow before written column zero i] at equation
  apply Eq.trans ?_ equation
  symm
  calc
    _ = ∑ i ∈ selection, (if privateRow i then (1 : ZMod 2) else 0) *
        (if i ∈ selection then 1 else 0) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ missing
      simp [missing]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i selected
      simp [selected]

end PrivateLedgerColumnCm

#print axioms PrivateLedgerColumnCm.marker_membership
#print axioms PrivateLedgerColumnCm.kernel_even
