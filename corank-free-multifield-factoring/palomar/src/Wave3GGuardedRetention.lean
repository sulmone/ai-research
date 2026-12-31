/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAnchorRetention

@[expose] public section

noncomputable section
namespace Wave3GGuardedRetention

open Finset FiniteExpectation OriginalFieldLaw StrongConcentration
open Wave3GAnchorRetention
open scoped Classical
set_option maxHeartbeats 1900000

/-- Pay the rational-label guard after pooling fields. The covered
part is charged by the exact-ancestor failure on its own finite law. -/
theorem debit {I F A J : Type*} (p : Law F) (P : Finset I)
    (observe : I→F→A) (source guard : I→A→Prop)
    (tags : I→A→Finset J) (miss : I→J→F→Prop)
    (ε δ : ℝ) (δ0 : 0≤δ)
    (cap : ∀i∈P,∀a∈p.support.image (observe i),source i a → guard i a →
      ((tags i a).card:ℝ)*ε≤δ)
    (tail : ∀i∈P,∀a∈p.support.image (observe i),0<p.prob (fun f => observe i f=a) →
      source i a → guard i a → ∀j∈tags i a,
        (conditioned p (fun f => observe i f=a)).prob (miss i j)≤ε) :
    let eligible := fun i a => source i a ∧ guard i a
    let Z := total P (rawBit observe source)
    let Zg := total P (rawBit observe eligible)
    let C := total P (cleanBit observe eligible tags miss)
    (∀f∈p.support,0≤C f ∧ C f≤Z f) ∧
    p.mean (fun f => Z f-C f)≤p.mean (fun f => Z f-Zg f)+δ*p.mean Z := by
  intro eligible Z Zg C
  have per (i : I) (x : F) : 0≤cleanBit observe eligible tags miss i x ∧
      cleanBit observe eligible tags miss i x≤rawBit observe source i x := by
    unfold cleanBit rawBit
    dsimp only [eligible]
    by_cases good : source i (observe i x) <;> by_cases h : guard i (observe i x) <;>
      by_cases fail : ∃j∈tags i (observe i x),miss i j x <;> simp [good,h,fail]
  refine ⟨fun f _ => ⟨sum_nonneg (fun i _ => (per i f).1),sum_le_sum (fun i _ => (per i f).2)⟩,?_⟩
  have lost (i : I) (hi : i∈P) :
      p.mean (fun x => rawBit observe eligible i x-cleanBit observe eligible tags miss i x)≤
        δ*p.mean (rawBit observe eligible i) := by
    have b := missed_source p (observe i) (eligible i) (fun a x => ∃j∈tags i a,miss i j x) δ
      (fun a ha hp yes => by
        apply (Wave3DBatchLaws.finite_target_union (conditioned p (fun x => observe i x=a))
          (tags i a) (miss i)).trans
        apply (sum_le_sum (tail i hi a ha hp yes.1 yes.2)).trans
        simpa only [sum_const,nsmul_eq_mul] using cap i hi a ha yes.1 yes.2)
    have eq : p.mean (fun x => rawBit observe eligible i x-cleanBit observe eligible tags miss i x)=
        p.prob (fun x => eligible i (observe i x) ∧ ∃j∈tags i (observe i x),miss i j x) := by
      apply p.congr
      intro x _
      by_cases good : eligible i (observe i x) <;>
        by_cases h : ∃j∈tags i (observe i x),miss i j x <;> simp [rawBit,cleanBit,good,h]
    exact eq.trans_le b
  have raw (x : F) : Zg x≤Z x := by
    apply sum_le_sum
    intro i _
    unfold rawBit
    dsimp only [eligible]
    by_cases m : source i (observe i x) <;> by_cases g : guard i (observe i x) <;> simp [m,g]
  have sumLost : p.mean (fun x => Zg x-C x)≤δ*p.mean Zg := by
    change p.mean (fun x => total P (rawBit observe eligible) x-total P (cleanBit observe eligible tags miss) x)≤_
    rw [residual P,show p.mean Zg=∑i∈P,p.mean (rawBit observe eligible i) from p.mean_sum _ _,mul_sum]
    exact (p.mean_sum _ _).trans_le (sum_le_sum lost)
  calc
    _ = p.mean (fun x => Z x-Zg x)+p.mean (fun x => Zg x-C x) := by
      rw [←p.mean_add]
      apply p.congr
      intro x _
      ring
    _ ≤ p.mean (fun x => Z x-Zg x)+δ*p.mean Z :=
      add_le_add le_rfl (sumLost.trans (mul_le_mul_of_nonneg_left (p.mono (fun x _ => raw x)) δ0))

end Wave3GGuardedRetention

#print axioms Wave3GGuardedRetention.debit
