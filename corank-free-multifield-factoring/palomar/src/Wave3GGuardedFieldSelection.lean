/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GGuardedRetention

@[expose] public section

noncomputable section
namespace Wave3GGuardedFieldSelection

open Real FiniteExpectation
open scoped Classical

/-- An averaged rational-label debit leaves a matching set of
concrete fields on which the one-field clean-loss premise holds. -/
theorem retained {E : Type*} (p : Law E) (good : E→Prop) (raw lost : E→ℝ)
    (r η : ℝ) (rp : 0<r)
    (lower : ∀i∈p.support,good i → r ≤ raw i)
    (nonneg : ∀i∈p.support,0≤lost i)
    (avg : p.mean lost≤η*r) :
    p.prob good-4*η≤p.prob (fun i => good i ∧ lost i ≤ raw i/4) := by
  let kept (i : E) := good i ∧ lost i ≤ raw i/4
  let disc (i : E) := good i ∧ raw i/4 < lost i
  have alert : p.prob disc≤p.prob (fun i => r/4 < |lost i|) := by
    apply p.prob_mono
    intro i hi h
    exact (show r/4 ≤ raw i/4 by linarith only [lower i hi h.1]).trans_lt
      (h.2.trans_le (le_abs_self _))
  have expectation : p.mean (fun i=>|lost i|^1)=p.mean lost := by
    apply p.congr
    intro i hi
    rw [pow_one,abs_of_nonneg (nonneg i hi)]
  have tail := p.markov lost (show 0<r/4 by positivity) 1
  rw [pow_one,expectation] at tail
  have bill : p.prob disc≤4*η := (alert.trans tail).trans
    ((div_le_div_of_nonneg_right avg (by positivity)).trans_eq (by field_simp [rp.ne']))
  have total : p.prob good=p.prob kept+p.prob disc := by
    rw [Law.prob,Law.prob,Law.prob,←p.mean_add]
    apply p.congr
    intro i _
    by_cases g : good i <;> by_cases b : lost i ≤ raw i/4 <;> simp [kept,disc,g,b,lt_of_not_ge]
  change _≤p.prob kept
  linarith only [total,bill]

/-- On a selected field, spend a quarter of the raw mean on the
rational guard and a quarter on exact-anchor coverage. -/
theorem clean_half {F : Type*} (p : Law F) (raw eligible clean : F→ℝ)
    (guard : p.mean (fun f => raw f-eligible f)≤p.mean raw/4)
    (coverage : p.mean (fun f => eligible f-clean f)≤p.mean raw/4) :
    p.mean (fun f => raw f-clean f)≤p.mean raw/2 := by
  have eq : p.mean (fun f => raw f-clean f)=
      p.mean (fun f => raw f-eligible f)+p.mean (fun f => eligible f-clean f) := by
    rw [←p.mean_add]
    apply p.congr
    intro f _
    ring
  linarith only [eq,guard,coverage]

end Wave3GGuardedFieldSelection

#print axioms Wave3GGuardedFieldSelection.retained
