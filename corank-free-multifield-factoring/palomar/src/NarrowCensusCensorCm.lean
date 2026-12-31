/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GroupedAuxFairCm

@[expose] public section

/-! Apply census limits to the address before drawing any coefficients.
An address that survives keeps its original conditional coefficient law. -/
noncomputable section
namespace NarrowCensusCensorCm

open FiniteExpectation
open scoped Classical

set_option maxRecDepth 28000
set_option maxHeartbeats 4200000

variable {A W : Type}

def admitted (good : A → Prop) (sourceCount bulkCount : A → ℕ) (m n : ℕ) (a : A) : Prop :=
  good a ∧ sourceCount a ≤ m ∧ bulkCount a ≤ n

theorem mass (P : Law A) (good : A → Prop) (sourceCount bulkCount : A → ℕ) {m n : ℕ}
    (mp : 0 < m) (np : 0 < n) :
    P.prob good ≤ P.prob (admitted good sourceCount bulkCount m n)+
      P.mean (fun a=>(sourceCount a:ℝ))/(m:ℝ)+P.mean (fun a=>(bulkCount a:ℝ))/(n:ℝ) := by
  have mpos : 0 < (m:ℝ) := Nat.cast_pos.mpr mp
  have npos : 0 < (n:ℝ) := Nat.cast_pos.mpr np
  have each (a : A) :
      (if good a then (1:ℝ) else 0) ≤ (if admitted good sourceCount bulkCount m n a then 1 else 0)+
        (m:ℝ)⁻¹*(sourceCount a:ℝ)+(n:ℝ)⁻¹*(bulkCount a:ℝ) := by
    have x0 : 0 ≤ (m:ℝ)⁻¹*(sourceCount a:ℝ) :=
      mul_nonneg (inv_nonneg.mpr mpos.le) (Nat.cast_nonneg _)
    have y0 : 0 ≤ (n:ℝ)⁻¹*(bulkCount a:ℝ) :=
      mul_nonneg (inv_nonneg.mpr npos.le) (Nat.cast_nonneg _)
    by_cases g : good a
    · rw [ite_eq_left g]
      by_cases s : sourceCount a ≤ m
      · by_cases b : bulkCount a ≤ n
        · rw [ite_eq_left (show admitted good sourceCount bulkCount m n a from ⟨g,s,b⟩)]
          linarith
        · have price : 1 ≤ (n:ℝ)⁻¹*(bulkCount a:ℝ) := by
            rw [←div_eq_inv_mul]
            exact (le_div_iff₀ npos).mpr (by
              rw [one_mul]
              exact Nat.cast_le.mpr ((Nat.lt_of_not_ge b).le))
          split <;> linarith
      · have price : 1 ≤ (m:ℝ)⁻¹*(sourceCount a:ℝ) := by
          rw [←div_eq_inv_mul]
          exact (le_div_iff₀ mpos).mpr (by
            rw [one_mul]
            exact Nat.cast_le.mpr ((Nat.lt_of_not_ge s).le))
        split <;> linarith
    · rw [ite_eq_right g]
      split <;> linarith
  unfold Law.prob
  have bounded := P.mono (fun a _=>each a)
  rw [P.mean_add,P.mean_add,P.mean_scale,P.mean_scale] at bounded
  simpa only [div_eq_inv_mul] using bounded

theorem selected (P : Law A) (Q : Law W) (sourceCount bulkCount : A → ℕ) {m n : ℕ}
    (mp : 0 < m) (np : 0 < n) (good : A → Prop) (test : A → W → Prop) {δ floorBound : ℝ}
    (large : δ + P.mean (fun a=>(sourceCount a:ℝ))/(m:ℝ)+P.mean (fun a=>(bulkCount a:ℝ))/(n:ℝ) ≤ P.prob good)
    (success : ∀ a∈P.support, good a → floorBound ≤ Q.prob (test a)) :
    let live := admitted good sourceCount bulkCount m n
    δ ≤ P.prob live ∧ ∀ a∈P.support, live a → floorBound ≤ Q.prob (test a) := by
  intro live
  exact ⟨by have paid := mass P good sourceCount bulkCount mp np; change _ ≤ P.prob live+_+_ at paid; linarith,
    fun a support h=>success a support h.1⟩

end NarrowCensusCensorCm

#print axioms NarrowCensusCensorCm.selected
