/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenCentered
public import MainPrivatePrefixCount
import all MainPrivatePrefixCount

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenCenteredPrefix

open Finset Filter Real IntegerInputScales
open Wave3GPrivateTenCentered Wave3GPrivateTenEntropy
open MainPrivatePrefixRoots
open MainPrivateWindowReciprocal (prime_prod_dvd)
open MainPrivatePrefixCount (capCost)
open MainPrivateWeightedSubsets KalaiClassLaw
open scoped Classical Topology

open private weighted_forms unramified from MainPrivatePrefixCount

set_option maxHeartbeats 2900000
set_option maxRecDepth 13000

abbrev Choice (J : Finset (Fin 10)) := J → Finset ℕ

def choices (N : ℕ) (J : Finset (Fin 10)) : Finset (Choice J) :=
  Fintype.piFinset (fun j : J => (primes N j.val).powersetCard (count N j.val))

def choicePrimes {J : Finset (Fin 10)} (pick : Choice J) : Finset ℕ := univ.biUnion pick

def window (N a : ℕ) (i : Fin 10) : Finset ℕ := (primes N i).filter (·∣a)

def quotaForms (N : ℕ) (J : Finset (Fin 10)) : Finset (Reduced N) :=
  univ.filter fun z => ∀ j∈J, count N j≤(window N z.a j).card

def price (N : ℕ) (j : Fin 10) : ℝ := 8^count N j/(count N j).factorial

private theorem primeOf_mem {N p : ℕ} {i : Fin 10} (h : p∈primes N i) : p.Prime := by
  obtain ⟨_,_,p⟩ := mem_biUnion.mp h
  exact (mem_filter.mp p).2

private theorem window_weight_two {N : ℕ} {j : Fin 10}
    (small : (∑ p∈primes N j,1/(p:ℝ)) ≤ 4) :
    (∑ U∈(primes N j).powersetCard (count N j), ∏ p∈U,2/(p:ℝ))≤price N j := by
  unfold price
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr
  rw [mul_comm]
  have h := factorial_weight (primes N j) (fun p => 2/(p:ℝ)) (fun _=>by positivity) (count N j)
  apply h.trans
  have bound : (∑ p∈primes N j,2/(p:ℝ))≤(8:ℝ) := by
    calc
      _ = 2*(∑ p∈primes N j,1/(p:ℝ)) := by
        rw [mul_sum]
        exact sum_congr rfl fun p _ => (mul_one_div _ _).symm
      _ ≤ _ := by linarith only [small]
  exact pow_le_pow_left₀ (sum_nonneg (fun _ _=>by positivity)) bound _

theorem quota_count {N : ℕ} (J : Finset (Fin 10))
    (small : ∀ j∈J,(∑ p∈primes N j,1/(p:ℝ))≤4)
    (disjoint : ∀ j∈J,∀k∈J,j≠k → Disjoint (primes N j) (primes N k))
    (attrs : ∀ j∈J,∀p∈primes N j,p≠2 ∧ ¬(p:ℤ)∣disc N) :
    ((quotaForms N J).card:ℝ)≤capCost N*(∏ j∈J,price N j) := by
  let C := choices N J
  let S := fun x : Choice J => choicePrimes x
  let dependent := fun x : Choice J => divisibleForms N (∏ p∈S x,p)
  have sub (x : Choice J) (hx : x∈C) (j : J) :
      x j ⊆ primes N j.val :=
    (mem_powersetCard.mp ((Fintype.mem_piFinset.mp hx) j)).1
  have divide : quotaForms N J ⊆ C.biUnion dependent := by
    intro z hz
    have q := (mem_filter.mp hz).2
    have existsS (j : J) : ∃ U : Finset ℕ,U ⊆ window N z.a j.val ∧
        U.card=count N j.val :=
      le_card_iff_exists_subset_card.mp (q j.val j.2)
    let x (j : J) := (existsS j).choose
    have isChoice : x∈C := by
      apply Fintype.mem_piFinset.mpr
      intro j
      have s := (existsS j).choose_spec
      refine mem_powersetCard.mpr ⟨fun p hp => ?_,s.2⟩
      exact (mem_filter.mp (s.1 hp)).1
    have data (p : ℕ) (hp : p∈S x) : p.Prime ∧ p∣z.a := by
      obtain ⟨j,_,h⟩ := mem_biUnion.mp hp
      exact ⟨primeOf_mem (sub x isChoice j h),
        (mem_filter.mp ((existsS j).choose_spec.1 h)).2⟩
    refine mem_biUnion.mpr ⟨x,isChoice,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact prime_prod_dvd (fun p hp => (data p hp).1) (fun p hp => (data p hp).2)
  have normed (x : Choice J) (hx : x∈C) :
      ((dependent x).card:ℝ) ≤ capCost N*(∏ j : J,∏ p∈x j,2/(p:ℝ)) := by
    have w := weighted_forms (S x) (fun p hp => by
      obtain ⟨j,_,h⟩ := mem_biUnion.mp hp
      have ptag := sub x hx j h
      exact ⟨primeOf_mem ptag,attrs j.val j.2 p ptag⟩)
    have sep : Set.PairwiseDisjoint (↑(univ : Finset J) : Set J) x := by
      intro j _ k _ ne
      exact (disjoint j.val j.2 k.val k.2 (fun e => ne (Subtype.ext e))).mono
        (sub x hx j) (sub x hx k)
    have split : (∏ p∈S x,2/(p:ℝ)) = (∏ j : J,∏ p∈x j,2/(p:ℝ)) :=
      prod_biUnion (s:=(univ : Finset J)) (t:=x) sep
    rw [split] at w
    exact w
  have fixCount : (quotaForms N J).card≤∑ x∈C,(dependent x).card :=
    (card_le_card divide).trans card_biUnion_le
  calc
    _ ≤ ∑ x∈C,((dependent x).card:ℝ) := by exact_mod_cast fixCount
    _ ≤ ∑ x∈C,capCost N*(∏ j : J,∏ p∈x j,2/(p:ℝ)) :=
      sum_le_sum normed
    _ = capCost N*(∏ j : J,∑ U∈(primes N j.val).powersetCard (count N j.val),
        ∏ p∈U,2/(p:ℝ)) := by
      rw [←mul_sum]
      have reindex := Finset.prod_univ_sum
        (fun j : J => (primes N j.val).powersetCard (count N j.val))
        (fun _ U => ∏ p∈U,2/(p:ℝ))
      exact congrArg (fun x : ℝ => capCost N*x) reindex.symm
    _ ≤ capCost N*(∏ j∈J,price N j) := by
      rw [←prod_attach J (price N)]
      apply mul_le_mul_of_nonneg_left _ (by unfold capCost; positivity)
      apply Finset.prod_le_prod₀
      · intro j _
        exact sum_nonneg (fun U _ => prod_nonneg (fun p _ => by positivity))
      · exact fun j _ => window_weight_two (small j.val j.2)

theorem eventual_ten_quota_count : ∀ᶠ N : ℕ in atTop,
    MainPrivateGenusLimit.Rough N →
    ∀ J : Finset (Fin 10), ((quotaForms N J).card:ℝ)≤capCost N*(∏ j∈J,price N j) := by
  filter_upwards [actual_ten_windows] with N ⟨small,sep,cap⟩
  intro rough J
  refine quota_count J (fun j _=>small j) (fun j _ k _=>sep j k) ?_
  intro j _ p hp
  obtain ⟨pr,large,top⟩ := cap j p hp
  exact ⟨by omega,unramified pr large (rough p pr top)⟩

end Wave3GPrivateTenCenteredPrefix

#print axioms Wave3GPrivateTenCenteredPrefix.quota_count
#print axioms Wave3GPrivateTenCenteredPrefix.eventual_ten_quota_count
