module

public import BitYCertifiedSparse
public import Link4LazyPeelingTMGlue
import all BitYCertifiedSparse

@[expose] public section

noncomputable section

namespace MultiFieldSparseTrial

open BitXCode BitYCost SparsePrintedIteration SparseSolverField SparseBitField
open SparseFiniteSolver SparseSequentialProducts
open BitSparseLiveReserve (Mounted)
open BitYSparseCore (RMount coreBody coreCost)

variable {R C : Type} [Fintype R] [Fintype C]

/-- Install the two sparse tapes for the full parity-augmented relation
matrix. A pattern certifies both directions of the support table. -/
def mount {matrix : Matrix R C (ZMod 2)} (pattern : Pattern matrix) :
    Mounted (Fintype.card R) (Fintype.card C) :=
  ⟨BitSparseCost.front pattern, BitSparseCost.back pattern,
    (SparseSequentialProducts.edges (BitSparseCost.front pattern).get).length +
      (SparseSequentialProducts.edges (BitSparseCost.back pattern).get).length, rfl⟩

/-- The actual extension-field solver evaluator accepts a packed mount
and the fresh random bit packet and reports its charged work. -/
theorem mounted_paid {matrix : Matrix R C (ZMod 2)} (pattern : Pattern matrix)
    {encoding : T} (encoded : RMount (Fintype.card R) (Fintype.card C) (mount pattern) encoding)
    (markWidth : ℕ) (coins : List Bool) (env : T) :
    ∃ result, Within (BitYPacket.applyBody coreBody)
      (BitYPacket.frame coreBody (Fintype.card R) (Fintype.card C) encoding markWidth coins env)
      (BitYSparseCode.paid result (BitSparsePaidMounted.solve (mount pattern) markWidth coins).work)
      (BitYPacket.cost coreCost (Fintype.card R) (Fintype.card C) (mount pattern).visits markWidth + 36) ∧
      BitYPacket.RAnswer (BitSparsePaidMounted.solve (mount pattern) markWidth coins).value result :=
  BitYPacket.applied BitYSparseCore.core_counted encoded markWidth coins env

variable [DecidableEq R] [DecidableEq C]

/-- A successful canonical solve returns a binary dependency with
a nonzero marked coordinate in the supplied relation matrix. -/
theorem canonical_marked_dependency {matrix : Matrix R C (ZMod 2)} (pattern : Pattern matrix)
    {w : ℕ} (seed : Seed w) (widthPositive : 0 < w) (mark : R)
    (coins : Seeds R C seed.Scalar) {reply : List (ℕ × ZMod 2)}
    (solved : (BitSparseCost.canonical seed pattern mark coins).reply = some reply) :
    ∃ dependency : R → ZMod 2, dependency mark = 1 ∧ matrix.transpose.mulVec dependency = 0 ∧
      coordinates (dependency ∘ pattern.rowOrder.symm) = reply := by
  rw [BitSparseCost.canonical_value seed widthPositive pattern mark coins] at solved
  obtain ⟨dependency, found, exactReply⟩ := Option.map_eq_some_iff.mp solved
  have check := SparseBinaryKrylov.trial_sound matrix seed.basis mark
    coins.1.1 coins.1.2 coins.2.1 coins.2.2 dependency found
  exact ⟨dependency, check.1, check.2, exactReply⟩

theorem full_relations_failure_bound {D : Type} [Fintype D] [DecidableEq D] {r h : ℕ}
    {privateRows : Fin r → (D → ZMod 2) × (Fin h → ZMod 2)}
    {pivots : Fin h → (D → ZMod 2) × (Fin h → ZMod 2)}
    (pattern : Pattern (Link4LazyPeelingTMGlue.markedRelations privateRows pivots))
    (seed : Seed (width (Fintype.card (Fin r ⊕ Fin h)))) {mark : Fin r}
    (feasible : UpperTriangularPigeonhole.IsFeasibleMark pivots privateRows mark) :
    (16 * Fintype.card (Fin r ⊕ Fin h)) *
      (events (fun coins : Seeds (Fin r ⊕ Fin h) (Option (D ⊕ Fin h)) seed.Scalar =>
        (BitSparseCost.canonical seed pattern (.inl mark) coins).reply = none)).card ≤
      Fintype.card (Seeds (Fin r ⊕ Fin h) (Option (D ⊕ Fin h)) seed.Scalar) :=
  BitSparseCost.finite_failure seed pattern (.inl mark)
    (Link4LazyPeelingTMGlue.marked_relations_feasible feasible)

end MultiFieldSparseTrial

#print axioms MultiFieldSparseTrial.mounted_paid
#print axioms MultiFieldSparseTrial.canonical_marked_dependency
#print axioms MultiFieldSparseTrial.full_relations_failure_bound
