/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenVisit
public import PrivateWindowOrderedCharge
public import PrivateWindowNorms
public import KalaiPhysicalFilter
import all PrivateWindowOrderedCharge
import all PrivateWindowNorms
import all KalaiPhysicalFilter

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenBalanced

open Finset PrivateWindowEntropy PrivateWindowOrderedCharge
open KalaiClassLaw FifthOwnRationalPopulation
open scoped Classical BigOperators

set_option maxHeartbeats 3100000
set_option maxRecDepth 14500

structure Boxes where
  centre : Fin 10 → ℕ
  radius : Fin 10 → ℕ
  quota : Fin 10 → ℕ

abbrev Index (D : Boxes) := Σ i : Fin 10, Band (D.centre i) (D.radius i)

variable (D : Boxes) (eligible : Index D → Finset ℕ)

abbrev Profile (i : Fin 10) :=
  Buckets (fun s : Band (D.centre i) (D.radius i) => s.val)
    (fun s => (eligible ⟨i,s⟩).card) (D.quota i) (D.quota i*D.centre i)

abbrev Choices (h : ∀ i, Profile D eligible i) :=
  (i : Index D) → ↥((eligible i).powersetCard ((h i.1).val i.2).val)

abbrev Draw := Σ h : (i : Fin 10)→Profile D eligible i, Choices D eligible h

def chosen (x : Draw D eligible) : Finset ℕ :=
  univ.biUnion (fun i => (x.2 i).val)

private theorem localData (x : Draw D eligible) (i : Index D) :
    (x.2 i).val⊆eligible i ∧ (x.2 i).val.card=((x.1 i.1).val i.2).val :=
  mem_powersetCard.mp (x.2 i).property

private theorem recover (sep : ∀ i j, i≠j → Disjoint (eligible i) (eligible j))
    (x : Draw D eligible) (i : Index D) :
    chosen D eligible x ∩ eligible i = (x.2 i).val := by
  ext p
  constructor
  · intro hp
    obtain ⟨union,here⟩ := mem_inter.mp hp
    obtain ⟨j,_,atJ⟩ := mem_biUnion.mp union
    by_cases e : j=i
    · subst j
      exact atJ
    · exact (Finset.disjoint_left.mp (sep j i e) ((localData D eligible x j).1 atJ) here).elim
  · intro hp
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hp⟩,(localData D eligible x i).1 hp⟩

private theorem chosenInj (sep : ∀ i j, i≠j → Disjoint (eligible i) (eligible j)) :
    Function.Injective (chosen D eligible) := by
  intro x y eq
  have same (i : Index D) : (x.2 i).val=(y.2 i).val := by
    rw [←recover D eligible sep x i,←recover D eligible sep y i,eq]
  have h : x.1=y.1 := by
    funext j
    apply Subtype.ext
    funext t
    apply Fin.ext
    exact (localData D eligible x ⟨j,t⟩).2.symm.trans
      ((congrArg Finset.card (same ⟨j,t⟩)).trans (localData D eligible y ⟨j,t⟩).2)
  obtain ⟨p,x⟩ := x
  obtain ⟨q,y⟩ := y
  change p=q at h
  subst q
  apply congrArg (Sigma.mk p)
  funext i
  exact Subtype.ext (same i)

private theorem product_limit {N : ℕ}
    (sep : ∀ i j, i≠j → Disjoint (eligible i) (eligible j))
    (pCap : ∀ i p, p∈eligible i → p≤2^i.2.val)
    (charge : (∑ j, D.quota j*D.centre j)≤normTargetBits N)
    (x : Draw D eligible) :
    (∏ p∈chosen D eligible x,p)≤2^normTargetBits N := by
  have dis : Set.PairwiseDisjoint (↑(univ : Finset (Index D)) : Set (Index D))
      (fun i => (x.2 i).val) :=
    fun i _ j _ ne => (sep i j ne).mono (localData D eligible x i).1 (localData D eligible x j).1
  have caps (i : Index D) : (∏ p∈(x.2 i).val,p) ≤ 2^(((x.1 i.1).val i.2).val*i.2.val) := by
    have h := prod_le_prod (s:=(x.2 i).val)
      (f:=fun p => p) (g:=fun _ => 2^i.2.val)
      (fun p hp => pCap i p ((localData D eligible x i).1 hp))
    rw [prod_const, (localData D eligible x i).2, ←pow_mul] at h
    simpa only [Nat.mul_comm] using h
  unfold chosen
  rw [prod_biUnion dis]
  apply (prod_le_prod (fun i _ => caps i)).trans
  rw [prod_pow_eq_pow_sum, ←univ_sigma_univ,sum_sigma]
  have groups : (∑ i : Fin 10,∑ t : Band (D.centre i) (D.radius i),
      ((x.1 i).val t).val*t.val)=(∑ i : Fin 10,D.quota i*D.centre i) :=
    sum_congr rfl (fun i _ => (x.1 i).property.2)
  rw [groups]
  exact Nat.pow_le_pow_right (by decide) charge

private theorem count_exact :
    Fintype.card (Draw D eligible)=
      ∏ j : Fin 10, PrivateWindowEntropy.count
        (fun s : Band (D.centre j) (D.radius j) => s.val)
        (fun s => (eligible ⟨j,s⟩).card) (D.quota j) (D.quota j*D.centre j) := by
  rw [Fintype.card_sigma]
  unfold PrivateWindowEntropy.count
  rw [prod_univ_sum,Fintype.piFinset_univ]
  apply sum_congr rfl
  intro h _
  change Fintype.card ((i : Index D) → ↥((eligible i).powersetCard ((h i.1).val i.2).val)) = _
  simp only [Fintype.card_pi,Fintype.card_coe,card_powersetCard]
  rw [←univ_sigma_univ,prod_sigma]

/-- A supplied clean split-prime mask at all ten balanced windows gives
the finite lower bound on distinct reduced norms. The required mask
availability is a premise on the realized main field. -/
theorem represented_classes {N : ℕ} (np : 0<N) [IsDomain (Zsqrtd (disc N))]
    (sep : ∀ i j, i≠j → Disjoint (eligible i) (eligible j))
    (pCap : ∀ i p, p∈eligible i → p≤2^i.2.val)
    (split : ∀ i p, p∈eligible i → p.Prime ∧ PrivateSplitSupply.accepts (3*N) p)
    (charge : (∑ j, D.quota j*D.centre j)≤normTargetBits N)
    (cw : ∀ j,D.radius j≤D.centre j)
    (C : Fin 10→ℕ) (room : ∀ i,D.quota i.1≤(eligible i).card)
    (price : ∀ i,2^i.2.val≤C i.1*((eligible i).card+1-D.quota i.1)) :
    ∃ (S : Finset (Reduced N)),
      (∀ z∈S,∃ x : Draw D eligible,z.a=∏ p∈chosen D eligible x,p) ∧
      (∏ j,(2*D.radius j+1)^(D.quota j)*2^(D.quota j*D.centre j))≤
        (∏ j,(2*D.quota j*D.radius j+1)*((D.quota j).factorial*(C j)^(D.quota j)))*S.card := by
  let P := univ.image (chosen D eligible)
  have hit (S : Finset ℕ) (hs : S∈P) (p : ℕ) (hp : p∈S) :
      p.Prime ∧ PrivateSplitSupply.accepts (3*N) p := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    obtain ⟨i,_,m⟩ := mem_biUnion.mp hp
    exact split i p ((localData D eligible x i).1 m)
  have small (S : Finset ℕ) (hs : S∈P) : (∏ p∈S,p)^2<3*N := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    exact PrivateWindowPopulations.normSmall np (product_limit D eligible sep pCap charge x)
  obtain ⟨pick,hp,inj⟩ := PrivateWindowNorms.distinctClasses P
    (fun S hs p m => (hit S hs p m).1) (fun S hs p m => (hit S hs p m).2) small
  let S := univ.image pick
  have injective : Function.Injective pick := fun _ _ h => inj (congrArg KalaiAcceptedIdeal.Accepted.classOf h)
  have countS : S.card=Fintype.card (Draw D eligible) := by
    unfold S
    rw [card_image_of_injective _ injective,card_univ,Fintype.card_coe]
    unfold P
    rw [card_image_of_injective _ (chosenInj D eligible sep),card_univ]
  refine ⟨S,?_ ,?_⟩
  · intro z hz
    obtain ⟨s,_,rfl⟩ := mem_image.mp hz
    obtain ⟨x,_,hx⟩ := mem_image.mp s.property
    exact ⟨x,by rw [hp s,hx]⟩
  · rw [countS,count_exact D eligible]
    have row (j : Fin 10) := originalWindow (cw j) (D.quota j) (C j)
      (fun t => (eligible ⟨j,t⟩).card) (fun t => room ⟨j,t⟩) (fun t => price ⟨j,t⟩)
    have combined := prod_le_prod₀ (s:=univ) (fun _ _ => Nat.zero_le _) (fun j _ => row j)
    simpa only [prod_mul_distrib] using combined

end Wave3GPrivateTenBalanced

#print axioms Wave3GPrivateTenBalanced.represented_classes
