module

public import DLP.Net.Core
public import Mathlib.Data.List.NodupEquivFin

@[expose] public section

namespace DLP.Net

/-- Enumerate the left summand before the right summand. -/
def numberSum {A B : Type} [Fintype A] [Fintype B]
    (a : Fin (Fintype.card A) ≃ A) (b : Fin (Fintype.card B) ≃ B) :
    Fin (Fintype.card (A ⊕ B)) ≃ A ⊕ B :=
  (finCongr Fintype.card_sum).trans (finSumFinEquiv.symm.trans (Equiv.sumCongr a b))

def numberProd {A B : Type} [Fintype A] [Fintype B]
    (a : Fin (Fintype.card A) ≃ A) (b : Fin (Fintype.card B) ≃ B) :
    Fin (Fintype.card (A × B)) ≃ A × B :=
  (finCongr (Fintype.card_prod A B)).trans (finProdFinEquiv.symm.trans (Equiv.prodCongr a b))

def numberFin (n : ℕ) : Fin (Fintype.card (Fin n)) ≃ Fin n :=
  finCongr (Fintype.card_fin n)

def numberBool : Fin (Fintype.card Bool) ≃ Bool :=
  (finCongr (by decide : Fintype.card Bool = 2)).trans finTwoEquiv

def listSigma {A : Type} [Fintype A] (a : Fin (Fintype.card A) ≃ A)
    (n : A → ℕ) : List (Σ v : A, Fin (n v)) :=
  ((List.finRange _).map a).flatMap fun v => (List.finRange _).map (Sigma.mk v)

theorem listSigma_complete {A : Type} [Fintype A] (a : Fin (Fintype.card A) ≃ A)
    (n : A → ℕ) (s : Σ v : A, Fin (n v)) : s ∈ listSigma a n := by
  obtain ⟨v, i⟩ := s
  apply List.mem_flatMap.mpr
  exact ⟨v, List.mem_map.mpr ⟨a.symm v, List.mem_finRange _, a.apply_symm_apply v⟩,
    List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩⟩

theorem listSigma_nodup {A : Type} [Fintype A] (a : Fin (Fintype.card A) ≃ A)
    (n : A → ℕ) : (listSigma a n).Nodup := by
  unfold listSigma
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => (List.nodup_finRange _).map (sigma_mk_injective (β := fun v => Fin (n v))), ?_⟩
  apply ((List.nodup_finRange _).map a.injective).imp
  intro v u h x hv hu
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
  obtain ⟨j, _, he⟩ := List.mem_map.mp hu
  exact h (congrArg Sigma.fst he).symm

def numberSigma {A : Type} [Fintype A] [DecidableEq A] (a : Fin (Fintype.card A) ≃ A)
    (n : A → ℕ) : Fin (Fintype.card (Σ v : A, Fin (n v))) ≃ Σ v : A, Fin (n v) :=
  let e := (listSigma_nodup a n).getEquivOfForallMemList _ (listSigma_complete a n)
  (finCongr (by simpa using Fintype.card_congr e.symm)).trans e

namespace NetGraph

/-- Filter the ordered list of ports for one edge label. -/
def orderedOccurrences {E : Type} [DecidableEq E] (G : NetGraph E)
    [DecidableEq G.Vertex] (a : Fin G.V ≃ G.Vertex) (e : E) :
    {p : G.Port // G.label p = e} ≃ Fin (Fintype.card {p : G.Port // G.label p = e}) :=
  let l := (listSigma a G.arity).filter fun p => decide (G.label p = e)
  let h : ∀ p, p ∈ l ↔ G.label p = e := fun p =>
    by simp [l, List.mem_filter, listSigma_complete a G.arity p]
  let p : {p : G.Port // G.label p = e} ≃ {p : G.Port // p ∈ l} :=
    Equiv.subtypeEquivRight (fun p => (h p).symm)
  let j := ((listSigma_nodup a G.arity).filter _).getEquiv l
  (p.trans j.symm).trans (finCongr (by simpa using Fintype.card_congr (p.trans j.symm).symm))

end NetGraph
end DLP.Net
