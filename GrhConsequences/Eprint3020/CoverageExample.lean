module

public import GrhConsequences.Eprint3020.Coverage

@[expose] public section

/-!
# `HashHyp` is satisfiable: a toy instance

One slot, seeds `b ∈ ZMod 2`, the random set `F b = {b}`, and `θ = 1/2`: each point lies in
`F b` for exactly half of the seeds, and two distinct points never lie in `F b` together.
This shows only that `HashHyp` itself can hold; the numerical hypotheses of `lemma_3_2`
(`4096 m ≤ |Ω| θ` and the others) need much larger groups and are not instantiated here.
-/

namespace Eprint3020.CoverageExample

open Eprint3020.Coverage

theorem hashHyp_toy :
    HashHyp (Finset.univ : Finset (ZMod 2))
      (fun (_ : Fin 1) (b : ZMod 2) => ({b} : Finset (ZMod 2))) (1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i b
    exact Finset.subset_univ _
  · intro i a _
    unfold avg
    simp [Finset.mem_singleton]
  · intro i a _ a' _ haa'
    have h0 : pr (fun (b : ZMod 2) => ({b} : Finset (ZMod 2))) a a' = 0 := by
      unfold pr avg
      have : ∀ b : ZMod 2, (if a ∈ ({b} : Finset (ZMod 2)) ∧ a' ∈ ({b} : Finset (ZMod 2))
          then (1 : ℝ) else 0) = 0 := by
        intro b
        refine ite_eq_right ?_
        rintro ⟨h1, h2⟩
        rw [Finset.mem_singleton] at h1 h2
        exact haa' (h1.trans h2.symm)
      simp only [this, Finset.sum_const_zero, mul_zero]
    rw [h0]
    norm_num

end Eprint3020.CoverageExample
