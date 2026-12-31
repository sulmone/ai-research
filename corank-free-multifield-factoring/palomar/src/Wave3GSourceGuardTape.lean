/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSourceCleanPool
public import Wave3GGuardedFieldSelection
public import Wave3GSourceGuardAverage

@[expose] public section

noncomputable section
namespace Wave3GSourceGuardTape

open Finset FiniteExpectation OriginalFieldLaw StrongConcentration
open Wave3GAnchorRetention
open scoped Classical

/-- Sum the bad rational marks on the same source coefficient law.
A mark is charged only when its source hit creates that mark. -/
theorem guard_sum {I F A J : Type*} (p : Law F) (P : Finset I)
    (observe : I→F→A) (source : I→A→Prop)
    (tags : I→A→Finset J) (good : I→J→Prop) (all : Finset J)
    (subset : ∀i∈P,∀f∈p.support,tags i (observe i f)⊆all) :
    let ok := fun i a => ∀j∈tags i a,good i j
    let Z := total P (rawBit observe source)
    let Zg := total P (rawBit observe (fun i a=>source i a ∧ ok i a))
    p.mean (fun f => Z f-Zg f)≤
      ∑j∈all,∑i∈P,p.prob (fun f=>source i (observe i f) ∧ j∈tags i (observe i f) ∧ ¬good i j) := by
  intro ok Z Zg
  have lift :
      (fun f => Z f-Zg f) = fun f => ∑ i∈P,
        (rawBit observe source i f-rawBit observe (fun i a=>source i a ∧ ok i a) i f) := by
    funext f
    simp only [Z,Zg,total,sum_sub_distrib]
  rw [lift,p.mean_sum,sum_comm]
  apply sum_le_sum
  intro i hi
  let lost := fun f => source i (observe i f) ∧ ¬ok i (observe i f)
  have cost :
      p.mean (fun f => rawBit observe source i f -
        rawBit observe (fun i a=>source i a ∧ ok i a) i f) = p.prob lost := by
    apply p.congr
    intro f _
    by_cases h : source i (observe i f) <;> by_cases g : ok i (observe i f) <;>
      simp [rawBit,lost,h,g]
  rw [cost]
  apply (p.prob_mono (B:=fun f=>∃ j∈all,source i (observe i f) ∧
    j∈tags i (observe i f) ∧ ¬good i j) ?_).trans
    (Wave3DBatchLaws.finite_target_union p all _)
  intro f hf h
  have fail : ∃j∈tags i (observe i f),¬good i j := by
    by_contra! no
    exact h.2 no
  obtain ⟨q,hq,bad⟩ := fail
  exact ⟨q,subset i hi f hf hq,h.1,hq,bad⟩

end Wave3GSourceGuardTape

#print axioms Wave3GSourceGuardTape.guard_sum
