/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenRows32
import all Wave3GPrivateTenBalanced
import all Wave3GPrivateTenMask
import all MainPrivateScreenRepresented

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenCovered

open Filter Finset FifthIncoming
open Wave3GPrivateTenBoxes Wave3GPrivateTenCentered Wave3GPrivateTenCenteredPrefix
open Wave3GPrivateTenMask Wave3GPrivateTenBalanced Wave3GPrivateTenEntropy
open MainPrivateWindowReciprocal (octave octave_disjoint)
open Wave3GPrivateTenCutoffs (bits)
open KalaiClassLaw
open scoped Classical BigOperators

open private localData from Wave3GPrivateTenBalanced
open private windows_disjoint interval from Wave3GPrivateTenMask
open private represented_divisor from MainPrivateScreenRepresented

set_option maxHeartbeats 2200000
set_option maxRecDepth 13000

private theorem mem_octave {N : ℕ} {mask : Mask N} {i : Bin N} {p : ℕ}
    (pos : 0 < i.2.val) (hp : p∈usable mask i) : p∈octave i.2.val := by
  have iv := interval pos hp
  exact mem_filter.mpr ⟨mem_Ioc.mpr iv,(sourcePrimeData (mem_filter.mp hp).1).1⟩

/-- Each certified balanced norm satisfies every screen quota, and
its prime factors have exact window tags below their own screen cutoffs. -/
theorem covered_norm : ∀ᶠ N : ℕ in atTop,∀ mask : Mask N,∀ z∈represented mask,
    (∀ J : Finset (Fin 10),z∈quotaForms N J) ∧
    (∀ p : ℕ,p.Prime → p∣z.a → ∃ j : Fin 10,p∈primes N j ∧ p≤2^bits N j) := by
  filter_upwards [cutoffs] with N ⟨_,up,inj⟩
  intro mask z hz
  obtain ⟨_,x,e⟩ := mem_filter.mp hz
  have pos (i : Bin N) : 0 < i.2.val := (by decide : 0<4).trans_le (up i).1
  have tag (p : ℕ) (hp : p∈chosen (boxes N) (usable mask) x) :
      ∃ j : Fin 10,p∈primes N j ∧ p.Prime ∧ p≤2^bits N j := by
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
    have here := (localData (boxes N) (usable mask) x i).1 h
    have pd := sourcePrimeData (mem_filter.mp here).1
    exact ⟨i.1,mem_biUnion.mpr ⟨i.2.val,i.2.property,mem_octave (pos i) here⟩,pd.1,
      (interval (pos i) here).2.trans (Nat.pow_le_pow_right (by decide) (up i).2)⟩
  constructor
  · intro J
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j _
    let Q : Finset ℕ := (univ : Finset (PrivateWindowOrderedCharge.Band (centre N j)
      (Wave3GPrivateTenWindows.radius N j))).biUnion (fun s => (x.2 ⟨j,s⟩).val)
    have sep (s t : PrivateWindowOrderedCharge.Band (centre N j)
        (Wave3GPrivateTenWindows.radius N j)) (ne : s≠t) :
        Disjoint (x.2 ⟨j,s⟩).val (x.2 ⟨j,t⟩).val :=
      (windows_disjoint mask pos inj ⟨j,s⟩ ⟨j,t⟩ (fun eq => ne (Subtype.ext (congrArg
        (fun i : Bin N => i.2.val) eq)))).mono
        (localData (boxes N) (usable mask) x ⟨j,s⟩).1
        (localData (boxes N) (usable mask) x ⟨j,t⟩).1
    have size : Q.card=count N j := by
      unfold Q
      rw [card_biUnion (fun s _ t _ ne => sep s t ne)]
      simp_rw [(localData (boxes N) (usable mask) x _).2]
      exact (x.1 j).property.1
    have sub : Q⊆window N z.a j := by
      intro p hp
      obtain ⟨s,_,hp⟩ := mem_biUnion.mp hp
      let i : Bin N := ⟨j,s⟩
      have hi : p∈(x.2 i).val := hp
      have is := (localData (boxes N) (usable mask) x i).1 hi
      have dv : p∣z.a := by
        rw [e]
        exact dvd_prod_of_mem (fun n => n) (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨s.val,s.property,mem_octave (pos i) is⟩,dv⟩
    exact size.ge.trans (card_le_card sub)
  · intro p pp pd
    have inP := represented_divisor pp (e ▸ pd) (fun r hr => (tag r hr).choose_spec.2.1)
    obtain ⟨j,t,_,cap⟩ := tag p inP
    exact ⟨j,t,cap⟩

end Wave3GPrivateTenCovered

#print axioms Wave3GPrivateTenCovered.covered_norm
