/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GReachedCRTSwitch

@[expose] public section

/-! Average the verified half-rate through the actual endpoint-class
projection, then charge discrepancies of the reached factor event. -/
noncomputable section
namespace ReachedCRTClassDebitCm

open KalaiCompositeRow KalaiCompositeAmbient KalaiCompositeHalving RamifiedTranslation
open ReachedProductMeanDraft (avg avg_prod avg_const)
open PrivateVirtualUniform (prob indicator)
open scoped Classical BigOperators

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000

variable {u v raw : ℕ} [Fact (2<u)] [Fact (2<v)]

abbrev Draw (u v raw : ℕ) [Fact (2<u)] [Fact (2<v)] := Fin raw → Classes u v

private theorem project (start : Classes u v) (ends : Draw u v raw)
    (t : RawFibre (canonical start) (canonical ∘ ends)) :
    endpointClasses start (fun i => (t i).val) = ends := by
  funext i
  have h := (t i).property
  change (canonical start).classOf * (t i).val ^ 2 = (canonical (ends i)).classOf at h
  simpa only [endpointClasses, canonical_represents] using h

theorem half (start : Classes u v) (admitted success : Draw u v raw → Prop)
    (perFibre : ∀ ends : Draw u v raw,
      ∀ [Fintype (RawFibre (canonical start) (canonical ∘ ends))]
        [Nonempty (RawFibre (canonical start) (canonical ∘ ends))],
      admitted ends →
      (1/2:ℝ) ≤ prob (fun t : RawFibre (canonical start) (canonical ∘ ends) =>
        success (fun i => (t i).val))) :
    (1/2:ℝ)*prob (fun t => admitted (endpointClasses start t)) ≤
      prob (fun t => admitted (endpointClasses start t) ∧ success t) := by
  let before := fun t : Draw u v raw => (1/2:ℝ)*indicator (admitted (endpointClasses start t))
  let after := fun t : Draw u v raw => indicator (admitted (endpointClasses start t) ∧ success t)
  have bound := ReachedClassFibreMean.original start before after (by
    intro ends finite nonempty
    by_cases available : admitted ends
    · have left : (fun t : RawFibre (canonical start) (canonical ∘ ends) => before (fun i => (t i).val)) =
          fun _ => (1/2:ℝ) := by
        funext t
        simp [before, project start ends t, indicator, available]
      have right : (fun t : RawFibre (canonical start) (canonical ∘ ends) => after (fun i => (t i).val)) =
          fun t => indicator (success (fun i => (t i).val)) := by
        funext t
        simp [after, project start ends t, available]
      rw [left,right,avg_const]
      exact @perFibre ends finite nonempty available
    · simp [before, after, project start ends, indicator, available])
  change avg before ≤ prob (fun t => admitted (endpointClasses start t) ∧ success t) at bound
  unfold avg before at bound
  rw [← Finset.mul_sum, mul_div_assoc] at bound
  exact bound

end ReachedCRTClassDebitCm

#print axioms ReachedCRTClassDebitCm.half
