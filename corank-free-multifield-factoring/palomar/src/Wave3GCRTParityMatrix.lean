/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCRTParityLabels
public import PrivateLedgerColumnCm
public import MaterializedRecordEncoder

@[expose] public section

noncomputable section

namespace Wave3GCRTParityMatrix

open Finset BitTape
open FifthSignedSourceWord (RationalKey)
open Wave3GCRTParityLabels (Column rational)
open scoped Classical BigOperators

local notation "columnCode" => Wave3GCRTParityLabels.code

private theorem bit_recover (x : ZMod 2) : (if x≠0 then 1 else 0)=x := by
  by_cases h : x=0
  · simp [h]
  · have val : x.val≠0 := fun e=>h (ZMod.val_injective 2 (by simpa using e))
    have limit := ZMod.val_lt x
    have one : x=1 := ZMod.val_injective 2 ((show x.val=1 by omega).trans
      (show (1:ZMod 2).val=1 by decide).symm)
    simp [one]

theorem dense_entry (table : List (List ℕ)) (k : RationalKey)
    (exponent : Fin table.length → ℤ)
    (rowExact : ∀ i,columnCode (rational k)∈table.get i ↔ (exponent i:ZMod 2)≠0)
    (column : PrivateLedgerColumnCm.columns table)
    (label : (LatePublicSparseErasure.keys id table).get column=columnCode (rational k))
    (i : Fin table.length) :
    PrivateLedgerColumnCm.matrix table i column=(exponent i:ZMod 2) := by
  simpa only [PrivateLedgerColumnCm.matrix,
    SparseRecordEncoder.dense_column_membership Function.injective_id table i column,label,rowExact]
    using bit_recover (exponent i:ZMod 2)

/-- A checked dependency in the physically materialized matrix has even
total signed exponent at every reserved or prime code. If the code is
absent from the matrix, every row has zero parity at that code. -/
theorem kernel_even (table : List (List ℕ)) (k : RationalKey)
    (exponent : Fin table.length → ℤ)
    (rowExact : ∀ i,columnCode (rational k)∈table.get i ↔ (exponent i:ZMod 2)≠0)
    (selected : Finset (Fin table.length))
    (kernel : (PrivateLedgerColumnCm.matrix table).transpose.mulVec
      (fun i=>if i∈selected then 1 else 0)=0) :
    Even (∑ i∈selected,exponent i) := by
  apply ZMod.intCast_eq_zero_iff_even.mp
  rw [Int.cast_sum]
  let key := columnCode (rational k)
  by_cases hit : key∈LatePublicSparseErasure.keys id table
  · obtain ⟨column,label⟩ := List.mem_iff_get.mp hit
    have v := congrFun kernel column
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Pi.zero_apply] at v
    simp_rw [dense_entry table k exponent rowExact column label,mul_ite,mul_one,mul_zero] at v
    rw [←Finset.sum_filter] at v
    simpa only [Finset.filter_mem_eq_inter,Finset.univ_inter] using v
  · apply Finset.sum_eq_zero
    intro i _
    by_contra off
    have inRow := (rowExact i).mpr off
    have whole : key∈table.flatten :=
      List.mem_flatten.mpr ⟨table.get i,List.get_mem table i,inRow⟩
    exact hit ((SparseOrderedColumns.mem_ordered id Function.injective_id table.flatten key).mpr whole)

end Wave3GCRTParityMatrix

#print axioms Wave3GCRTParityMatrix.dense_entry
#print axioms Wave3GCRTParityMatrix.kernel_even
