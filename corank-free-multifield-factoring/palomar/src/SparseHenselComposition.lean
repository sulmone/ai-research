module

public import HenselAfterWiedemann
public import MultiFieldSparseTrial

@[expose] public section

noncomputable section

namespace SparseHenselComposition

open SparsePrintedIteration SparseSolverField SparseFiniteSolver SparseSequentialProducts
open HenselAfterWiedemann

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

/-- Apply the field reconstruction to the exact binary row selections
returned on the sparse trial's output tape. -/
def reconstructAfterTrial {N : ℕ} {matrix : Matrix R C (ZMod 2)} {w : ℕ}
    (seed : Seed w) (pattern : Pattern matrix) (mark : R) (coins : Seeds R C seed.Scalar)
    (packets : List (ℕ × ZMod 2) → List (FieldPacket N)) : Option (ZMod N) :=
  (BitSparseCost.canonical seed pattern mark coins).reply.bind
    (fun selection => checkedProduct (packets selection))

/-- A returned product belongs to a marked dependency of the original
matrix. Each field uses the rows selected by that very dependency. -/
theorem reconstructAfterTrial_sound {N : ℕ} {matrix : Matrix R C (ZMod 2)} {w : ℕ}
    (seed : Seed w) (positive : 0 < w) (pattern : Pattern matrix) (mark : R)
    (coins : Seeds R C seed.Scalar) (packets : List (ℕ × ZMod 2) → List (FieldPacket N))
    {root : ZMod N} (hit : reconstructAfterTrial seed pattern mark coins packets = some root) :
    ∃ dependency : R → ZMod 2,
      dependency mark = 1 ∧ matrix.transpose.mulVec dependency = 0 ∧
      root ^ 2 =
        ((packets (coordinates (dependency ∘ pattern.rowOrder.symm))).map FieldPacket.targetValue).prod := by
  obtain ⟨selection, returned, squared⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨dependency, marked, kernel, rfl⟩ :=
    MultiFieldSparseTrial.canonical_marked_dependency pattern seed positive mark coins returned
  exact ⟨dependency, marked, kernel, checkedProduct_square squared⟩

end SparseHenselComposition

#print axioms SparseHenselComposition.reconstructAfterTrial_sound
