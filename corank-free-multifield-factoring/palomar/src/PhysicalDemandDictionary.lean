module

public import BitTapePackDemandOrder
import all BitTapePackDemandOrder

@[expose] public section

namespace PhysicalDemandDictionary

open BitTape BitTape.Packing

/-- Sequentially compact the supplied request records to an ordered
dictionary. Its entries are the distinct keys over all the request rows. -/
theorem dictionary_paid (requests : List (List ℕ)) :
    let w := Emit.space requests.length (Survey.largest requests)
    let keys := SparseOrderedColumns.ordered id requests.flatten
    Demand.Dictionary.program.Paid
      (Once.bank (Rank.zeros w) (Emit.stream w requests 0))
      (Once.bank [] (Rank.labels w keys))
      (2 * Demand.Dictionary.cost w (Emit.pairs requests 0).length) ∧
    keys.Nodup ∧ keys.toFinset = requests.flatten.toFinset := by
  intro w keys
  refine ⟨(Demand.Dictionary.exec requests).paid,
    SparseOrderedColumns.nodup_ordered id requests.flatten, ?_⟩
  ext key
  exact List.mem_toFinset.trans
    ((SparseOrderedColumns.mem_ordered id Function.injective_id requests.flatten key).trans
      List.mem_toFinset.symm)

end PhysicalDemandDictionary

#print axioms PhysicalDemandDictionary.dictionary_paid
