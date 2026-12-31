/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSharedUnitSpillCm
public import Wave3GFloorReductionCm

@[expose] public section

/-! Union bound combining the non-unit spill and the early-fibre spill
within the `(3 / 50) * prob admit` reconstruction spill budget. -/
noncomputable section
namespace Wave3GConcreteEarlyFibreSpillCm

open PrivateVirtualUniform (prob prob_mono prob_or prob_false)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

theorem combined_spill_bound {X : Type*} [Fintype X] [Nonempty X]
    (admit nonUnit earlyFibre : X → Prop)
    (hNU : prob (fun x => admit x ∧ nonUnit x) ≤ (1 / 50 : ℝ) * prob admit)
    (hEF : prob (fun x => admit x ∧ earlyFibre x) ≤ (1 / 50 : ℝ) * prob admit) :
    prob (fun x => admit x ∧ (nonUnit x ∨ earlyFibre x)) ≤ (3 / 50 : ℝ) * prob admit := by
  have hnonneg : (0 : ℝ) ≤ prob admit := by
    have hf := prob_false X
    have hm := prob_mono (p := fun _ : X => False) (q := admit) (fun _ h => False.elim h)
    linarith only [hf, hm]
  have hsub : prob (fun x => admit x ∧ (nonUnit x ∨ earlyFibre x)) ≤
      prob (fun x => (admit x ∧ nonUnit x) ∨ (admit x ∧ earlyFibre x)) :=
    prob_mono (p := fun x => admit x ∧ (nonUnit x ∨ earlyFibre x))
      (q := fun x => (admit x ∧ nonUnit x) ∨ (admit x ∧ earlyFibre x))
      (fun _ hx => by rcases hx with ⟨ha, h | h⟩; exact Or.inl ⟨ha, h⟩; exact Or.inr ⟨ha, h⟩)
  have hu := prob_or (p := fun x => admit x ∧ nonUnit x) (q := fun x => admit x ∧ earlyFibre x)
  linarith only [hsub, hu, hNU, hEF, hnonneg]

theorem combined_spill_bound' {X : Type*} [Fintype X] [Nonempty X]
    (admit nonUnit earlyFibre : X → Prop)
    (hNU : prob (fun x => admit x ∧ nonUnit x) ≤ (1 / 50 : ℝ) * prob admit)
    (hEF : prob (fun x => admit x ∧ earlyFibre x) ≤ (1 / 100 : ℝ) * prob admit) :
    prob (fun x => admit x ∧ (nonUnit x ∨ earlyFibre x)) ≤ (3 / 50 : ℝ) * prob admit := by
  have hnonneg : (0 : ℝ) ≤ prob admit := by
    have hf := prob_false X
    have hm := prob_mono (p := fun _ : X => False) (q := admit) (fun _ h => False.elim h)
    linarith only [hf, hm]
  exact combined_spill_bound admit nonUnit earlyFibre hNU (by linarith only [hEF, hnonneg])

end Wave3GConcreteEarlyFibreSpillCm

#print axioms Wave3GConcreteEarlyFibreSpillCm.combined_spill_bound
#print axioms Wave3GConcreteEarlyFibreSpillCm.combined_spill_bound'
