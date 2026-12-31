/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's OriginalMainNearGeometry.
Copyright (c) 2026 Adam Brown.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import OriginalMainWeightedAggregate
import all OriginalMainWeightedAggregate

@[expose] public section

/-! The exact ordered close-pair sum with point-dependent smooth
reference weights. The separated charge uses the full squared weight. -/
noncomputable section
namespace RetimedWideWeightedSquareCm

open Finset
open scoped Classical BigOperators

theorem weighted {d : ℕ} (J : ℕ) (E : ((Fin d→ℤ)→ℝ)→ℝ)
    (S : Finset (ℕ×ℕ)) (f : (ℕ×ℕ)→(Fin d→ℤ)→ℝ) (w : (ℕ×ℕ)→ℝ) (a b c : ℝ)
    (sumLaw : ∀(T : Finset ((ℕ×ℕ)×(ℕ×ℕ))) (g : ((ℕ×ℕ)×(ℕ×ℕ))→(Fin d→ℤ)→ℝ),
      E (fun x => ∑p∈T,g p x)=∑p∈T,E (g p))
    (c0 : 0≤c) (weights : ∀ v∈S, 0≤w v)
    (diag : ∀v∈S,E (fun x => f v x*f v x)≤a*w v)
    (near : ∀v∈S,∀u∈S,FifthChildSlopeGrid.close J v u →
      E (fun x => f v x*f u x)≤b*(w v*w u))
    (far : ∀v∈S,∀u∈S,v≠u → 1/(J:ℝ)≤|(u.1:ℝ)/u.2-(v.1:ℝ)/v.2| →
      E (fun x => f v x*f u x)≤c*(w v*w u)) :
    E (fun x => (∑v∈S,f v x)^2)≤
      a*(∑ v∈S,w v)+b*(∑ p∈FifthChildSlopeGrid.pairSet J S,w p.1*w p.2)+c*(∑ v∈S,w v)^2 := by
  let nearSet := FifthChildSlopeGrid.pairSet J S
  have eq : (fun x => (∑v∈S,f v x)^2)=(fun x => ∑p∈(S ×ˢ S),f p.1 x*f p.2 x) := by
    funext x
    rw [pow_two,Finset.sum_product,sum_mul]
    simp only [mul_sum]
  rw [eq,sumLaw]
  have part (p : (ℕ×ℕ)×(ℕ×ℕ)) (hp : p∈(S ×ˢ S)) :
      E (fun x => f p.1 x*f p.2 x)≤
        (if p.1=p.2 then a*w p.1 else 0)+(if p∈nearSet then b*(w p.1*w p.2) else 0)+c*(w p.1*w p.2) := by
    obtain ⟨hv,hw⟩ := mem_product.mp hp
    have cost : 0≤c*(w p.1*w p.2) := mul_nonneg c0 (mul_nonneg (weights _ hv) (weights _ hw))
    by_cases h : p.1=p.2
    · have per := diag p.1 hv
      have no : p∉nearSet := fun z => (mem_filter.mp z).2.1 h
      rw [ite_eq_left h,ite_eq_right no,add_zero,←h]
      exact per.trans (le_add_of_nonneg_right (by simpa only [←h] using cost))
    · by_cases l : FifthChildSlopeGrid.close J p.1 p.2
      · have yes : p∈nearSet := mem_filter.mpr ⟨hp,l⟩
        simp only [ite_eq_right h,ite_eq_left yes,zero_add]
        exact (near _ hv _ hw l).trans (le_add_of_nonneg_right cost)
      · have no : p∉nearSet := fun p => l (mem_filter.mp p).2
        have gap : 1/(J:ℝ)≤|(p.2.1:ℝ)/p.2.2-(p.1.1:ℝ)/p.1.2| :=
          le_of_not_gt (fun z => l ⟨h,z⟩)
        simpa only [ite_eq_right h,ite_eq_right no,zero_add] using far _ hv _ hw h gap
  apply (sum_le_sum part).trans_eq
  rw [sum_add_distrib,sum_add_distrib]
  have cd : (∑p∈(S ×ˢ S),if p.1=p.2 then a*w p.1 else 0)=a*(∑ v∈S,w v) := by
    rw [Finset.sum_product,mul_sum]
    apply sum_congr rfl
    intro v hv
    rw [sum_eq_single v]
    · simp
    · intro u _ ne
      exact ite_eq_right (Ne.symm ne)
    · intro no
      exact (no hv).elim
  have cn : (∑p∈(S ×ˢ S),if p∈nearSet then b*(w p.1*w p.2) else 0)=
      b*(∑ p∈nearSet,w p.1*w p.2) := by
    rw [←sum_filter]
    have equiv : ((S ×ˢ S)).filter (·∈nearSet)=nearSet := by
      ext p
      rw [mem_filter]
      exact ⟨And.right,fun hp => ⟨(mem_filter.mp hp).1,hp⟩⟩
    rw [equiv,mul_sum]
  have cf : (∑ p∈(S ×ˢ S),c*(w p.1*w p.2))=c*(∑ v∈S,w v)^2 := by
    rw [←mul_sum,Finset.sum_product,pow_two,sum_mul]
    simp only [mul_sum]
  rw [cd,cn,cf]

end RetimedWideWeightedSquareCm

#print axioms RetimedWideWeightedSquareCm.weighted
