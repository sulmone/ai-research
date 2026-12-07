module

public import Mathlib

@[expose] public section

namespace DLP.Greedy

open Finset

/-- Scan in order and keep the first bin attaining the minimum load. -/
def choose {g : ℕ} (load : Fin g → ℕ) (best : Fin g) : List (Fin g) → Fin g
  | [] => best
  | b :: bs => choose load (if load b < load best then b else best) bs

theorem choose_le {g : ℕ} (load : Fin g → ℕ) (best : Fin g) (bs : List (Fin g)) :
    load (choose load best bs) ≤ load best ∧
      ∀ b ∈ bs, load (choose load best bs) ≤ load b := by
  induction bs generalizing best with
  | nil => simp [choose]
  | cons b bs ih =>
    rw [choose]
    let next := if load b < load best then b else best
    have hbest : load next ≤ load best := by dsimp [next]; split_ifs <;> omega
    have hb : load next ≤ load b := by dsimp [next]; split_ifs <;> omega
    refine ⟨(ih next).1.trans hbest, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (ih next).1.trans hb
    · exact (ih next).2 _ ha

/-- The load of a bin counts every port of every vertex assigned to that bin. -/
def load {n g : ℕ} (degree : Fin n → ℕ) (bin : Fin n → Fin g) (b : Fin g) : ℕ :=
  ∑ v with bin v = b, degree v

/-- The assignment and its running load table after processing the given prefix. -/
def state {g : ℕ} (hg : 0 < g) : {n : ℕ} → (Fin n → ℕ) → (Fin n → Fin g) × (Fin g → ℕ)
  | 0, _ => (Fin.elim0, fun _ => 0)
  | n + 1, degree =>
    let earlier := state hg (fun i : Fin n => degree i.castSucc)
    let next := choose earlier.2 ⟨0, hg⟩ (List.finRange g)
    (Fin.lastCases next earlier.1,
      fun b => earlier.2 b + (if next = b then degree (Fin.last n) else 0))

/-- Process vertices in their `Fin` order, assigning each to a least-loaded bin. -/
def pack {n g : ℕ} (hg : 0 < g) (degree : Fin n → ℕ) : Fin n → Fin g :=
  (state hg degree).1

private theorem sum_load {n g : ℕ} (degree : Fin n → ℕ) (bin : Fin n → Fin g) :
    ∑ b, load degree bin b = ∑ v, degree v :=
  sum_fiberwise univ bin degree

private theorem state_load {n g : ℕ} (hg : 0 < g) (degree : Fin n → ℕ) (b : Fin g) :
    (state hg degree).2 b = load degree (pack hg degree) b := by
  induction n with
  | zero => simp [state, load]
  | succ n ih =>
    let d := fun i : Fin n => degree i.castSucc
    let old := state hg d
    let next := choose old.2 ⟨0, hg⟩ (List.finRange g)
    change old.2 b + (if next = b then degree (Fin.last n) else 0) =
      ∑ v with Fin.lastCases next old.1 v = b, degree v
    rw [sum_filter, Fin.sum_univ_castSucc, ih d, load, sum_filter]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, pack, old, d]
    rfl

/-- Greedy packing has exact natural-number bound `total / g + D`. The degree function may
count port incidences of a graph or a hypergraph, with any multiplicities. -/
theorem load_pack_le {n g D : ℕ} (hg : 0 < g) (degree : Fin n → ℕ)
    (hD : ∀ v, degree v ≤ D) (b : Fin g) :
    load degree (pack hg degree) b ≤ (∑ v, degree v) / g + D := by
  induction n with
  | zero => simp [load]
  | succ n ih =>
    let d := fun i : Fin n => degree i.castSucc
    let old := (state hg d).2
    let next := choose old ⟨0, hg⟩ (List.finRange g)
    have htotal : (∑ v, d v) ≤ ∑ v, degree v := by
      rw [Fin.sum_univ_castSucc]
      exact Nat.le_add_right _ _
    have hmin : ∀ a : Fin g, old next ≤ old a := fun a =>
      (choose_le old ⟨0, hg⟩ (List.finRange g)).2 a (List.mem_finRange a)
    have htimes : old next * g ≤ ∑ v, d v := by
      calc
        old next * g = ∑ _ : Fin g, old next := by simp [Nat.mul_comm]
        _ ≤ ∑ a, old a := sum_le_sum fun a _ => hmin a
        _ = ∑ v, d v := by simp_rw [old, state_load hg d]; exact sum_load d _
    have hdiv := Nat.div_le_div_right (c := g) htotal
    rw [← state_load hg degree b]
    change old b + (if next = b then degree (Fin.last n) else 0) ≤ _
    split_ifs with hn
    · subst b
      exact Nat.add_le_add (((Nat.le_div_iff_mul_le hg).2 htimes).trans hdiv) (hD _)
    · simp only [Nat.add_zero, old, state_load]
      exact (ih d (fun i => hD i.castSucc)).trans (Nat.add_le_add_right hdiv D)

end DLP.Greedy
