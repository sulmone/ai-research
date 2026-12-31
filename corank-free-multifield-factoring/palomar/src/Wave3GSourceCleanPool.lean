/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GGuardedRetention
public import Wave3GSourceTagCap

@[expose] public section

noncomputable section
namespace Wave3GSourceCleanPool

open Filter Real IntegerInputScales Finset FiniteExpectation OriginalFieldLaw StrongConcentration
open Wave3GAnchorRetention
open scoped Classical

/-- Once the reached shared address has paid its averaged guard,
the polynomial number of tags can be charged on their exact
ancestor fibres. The resulting same-tape score retains half of
the actual ordinary source mean. -/
theorem clean_half (a : ℝ) (a0 : 0  <  a) :
    ∀ᶠ N in atTop, ∀ {I F A : Type} (p : Law F) (P : Finset I)
    (observe : I→F→A) (source guard : I→A→Prop)
    (m : I→A→ℕ) (tags : I→A→Finset ℕ) (miss : I→ℕ→F→Prop)
    (b : ℕ), 0 < b →
    (∀i∈P,∀z∈p.support.image (observe i),source i z → guard i z →
      0 < m i z ∧ m i z ≤ N^3 ∧
      ∀q∈tags i z,q.Prime ∧ q∣m i z ∧ exp (a*H N) ≤ (q:ℝ)) →
    (∀i∈P,∀z∈p.support.image (observe i),0 < p.prob (fun f => observe i f=z) →
      source i z → guard i z → ∀q∈tags i z,
        (conditioned p (fun f => observe i f=z)).prob (miss i q) ≤ 1/(D N)^(6*b)) →
    let eligible := fun i z => source i z ∧ guard i z
    let Z := total P (rawBit observe source)
    let Zg := total P (rawBit observe eligible)
    let C := total P (cleanBit observe eligible tags miss)
    p.mean (fun f => Z f-Zg f) ≤ p.mean Z/4 →
    (∀f∈p.support,0 ≤ C f ∧ C f ≤ Z f) ∧ p.mean (fun f => Z f-C f) ≤ p.mean Z/2 := by
  filter_upwards [Wave3GSourceTagCap.tail a a0] with N cap
  intro I F A p P observe source guard m tags miss b b0 physical tail eligible Z Zg C guardPrice
  have capTags i (hi : i∈P) z (hz : z∈p.support.image (observe i)) (s : source i z) (g : guard i z) :=
    cap (m i z) (physical i hi z hz s g).1 (physical i hi z hz s g).2.1 (tags i z) b b0
      (physical i hi z hz s g).2.2
  obtain ⟨range,cost⟩ := Wave3GGuardedRetention.debit p P observe source guard tags miss
    (1/(D N)^(6*b)) (1/4) (by norm_num) capTags tail
  refine ⟨range,cost.trans ?_⟩
  change p.mean (fun f => Z f-Zg f)+(1/4)*p.mean Z ≤ p.mean Z/2
  linarith only [guardPrice]

end Wave3GSourceCleanPool

#print axioms Wave3GSourceCleanPool.clean_half
