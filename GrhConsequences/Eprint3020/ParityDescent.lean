module

public import Mathlib

@[expose] public section

/-!
# Parity queries recover a witness (improvement #1)

Improvement #1 of the review round on ePrint 2026/3020 (proposed by a GPT-6.2 reviewer): "Discard a target if its root count is even.  If it is
odd, pin one interface bit at a time.  Exactly one child of an odd node has odd count.  This
recovers a valid tuple even when the root has several witnesses."

Model: the witnesses form a finite set `S` of bit vectors `Fin n → Bool` (in the paper: the
satisfying assignments of a parsimonious network, one per valid tuple).  The parity oracle reports
the parity of the number of witnesses extending a pinned prefix.  The greedy descent queries only
the parity of the `false` child and moves to the odd child.  We prove that it ends at a witness.
-/

open Finset

namespace Eprint3020.ParityDescent

variable {n : ℕ}

/-- `x` agrees with `p` on the first `k` coordinates. -/
def Agree (k : ℕ) (p x : Fin n → Bool) : Prop := ∀ i : Fin n, i.val < k → x i = p i

instance (k : ℕ) (p x : Fin n → Bool) : Decidable (Agree k p x) := by
  unfold Agree; infer_instance

/-- Number of witnesses extending the prefix `(p, k)`; the oracle reveals only its parity. -/
def cnt (S : Finset (Fin n → Bool)) (k : ℕ) (p : Fin n → Bool) : ℕ := #(S.filter (Agree k p))

/-- Pin coordinate `k` of `p` to `b`. -/
def pin (k : ℕ) (b : Bool) (p : Fin n → Bool) : Fin n → Bool :=
  fun i => if i.val = k then b else p i

/-- One step: query the parity of the `false` child; go there if it is odd, else go to `true`. -/
def step (S : Finset (Fin n → Bool)) (k : ℕ) (p : Fin n → Bool) : Fin n → Bool :=
  if Odd (cnt S (k + 1) (pin k false p)) then pin k false p else pin k true p

/-- The greedy descent after `k` steps. -/
def descend (S : Finset (Fin n → Bool)) : ℕ → (Fin n → Bool)
  | 0 => fun _ => false
  | k + 1 => step S k (descend S k)

lemma agree_pin (k : ℕ) (b : Bool) (p x : Fin n → Bool) :
    Agree (k + 1) (pin k b p) x ↔ Agree k p x ∧ ∀ i : Fin n, i.val = k → x i = b := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by omega); simpa [pin, show i.val ≠ k by omega] using this
    · have := h i (by omega); simpa [pin, hi] using this
  · rintro ⟨h1, h2⟩ i hi
    by_cases hk : i.val = k
    · simp [pin, hk, h2 i hk]
    · simp [pin, hk, h1 i (by omega)]

/-- Exactly one child of an odd node is odd (here: the two children partition the node). -/
lemma cnt_split (S : Finset (Fin n → Bool)) (k : ℕ) (hk : k < n) (p : Fin n → Bool) :
    cnt S k p = cnt S (k + 1) (pin k false p) + cnt S (k + 1) (pin k true p) := by
  unfold cnt
  rw [← card_filter_add_card_filter_not (p := fun x => x ⟨k, hk⟩ = false), filter_filter,
    filter_filter]
  congr 2
  · ext x; simp only [mem_filter, agree_pin]
    constructor
    · rintro ⟨hx, ha, hb⟩; exact ⟨hx, ha, fun i hi => by rw [show i = ⟨k, hk⟩ from Fin.ext hi]; exact hb⟩
    · rintro ⟨hx, ha, hb⟩; exact ⟨hx, ha, hb _ rfl⟩
  · ext x; simp only [mem_filter, agree_pin, Bool.not_eq_false]
    constructor
    · rintro ⟨hx, ha, hb⟩; exact ⟨hx, ha, fun i hi => by rw [show i = ⟨k, hk⟩ from Fin.ext hi]; exact hb⟩
    · rintro ⟨hx, ha, hb⟩; exact ⟨hx, ha, hb _ rfl⟩

lemma odd_descend (S : Finset (Fin n → Bool)) (hS : Odd #S) :
    ∀ k, k ≤ n → Odd (cnt S k (descend S k)) := by
  intro k
  induction k with
  | zero =>
    intro _
    unfold cnt
    rwa [filter_true_of_mem (fun x _ i hi => absurd hi (Nat.not_lt_zero _))]
  | succ k ih =>
    intro hk
    have hodd := ih (by omega)
    rw [cnt_split S k (by omega)] at hodd
    simp only [descend, step]
    split_ifs with h
    · exact h
    · rcases Nat.odd_add.mp hodd with ⟨h1, _⟩
      have : ¬ Odd (cnt S (k + 1) (pin k false (descend S k))) := h
      exact (Nat.odd_add'.mp hodd).mpr (Nat.not_odd_iff_even.mp this)

/-- **Parity descent.**  If the number of witnesses is odd, the greedy parity descent, which uses
`n` parity queries, ends at a witness. -/
theorem descend_mem (S : Finset (Fin n → Bool)) (hS : Odd #S) : descend S n ∈ S := by
  have h := odd_descend S hS n le_rfl
  unfold cnt at h
  obtain ⟨x, hx⟩ := card_pos.mp h.pos
  rw [mem_filter] at hx
  have : x = descend S n := funext fun i => hx.2 i i.isLt
  exact this ▸ hx.1

end Eprint3020.ParityDescent

