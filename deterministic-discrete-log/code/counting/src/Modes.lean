import Definitions.Def_DetDLP_OpenAIAppendixD
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

namespace OneStepIndex
open Finset
set_option autoImplicit false

/-- Weights are stored minus one, so every coordinate costs at least one. -/
def cost {v : ℕ} (w x : Fin v → ℕ) := ∑ z, (w z + 1) * x z
abbrev Feasible {v : ℕ} (w : Fin v → ℕ) (r : ℕ) := {x : Fin v → ℕ // cost w x ≤ r}

private theorem cost_cons {v : ℕ} (w : Fin (v+1) → ℕ) (b : ℕ) (x : Fin v → ℕ) :
    cost w (Fin.cons b x) = (w 0 + 1) * b + cost (Fin.tail w) x := by
  simp [cost, Fin.sum_univ_succ, Fin.tail]

private theorem cost_split {v : ℕ} (w x : Fin (v+1) → ℕ) :
    cost w x = (w 0 + 1) * x 0 + cost (Fin.tail w) (Fin.tail x) := by
  simpa using cost_cons w (x 0) (Fin.tail x)

private def zeroExtend {v r : ℕ} (w : Fin (v+1) → ℕ) (x : Feasible (Fin.tail w) r) :
    Feasible w r := ⟨Fin.cons 0 x.val, by simpa [cost_cons] using x.property⟩

private def predHead {v r : ℕ} {w : Fin (v+1) → ℕ} (x : Feasible w r) (hp : x.val 0 ≠ 0) :
    Feasible w (r - (w 0 + 1)) := by
  refine ⟨Fin.cons (x.val 0 - 1) (Fin.tail x.val), ?_⟩
  have h := x.property
  rw [cost_split] at h
  rw [cost_cons]
  have e : x.val 0 = (x.val 0 - 1) + 1 := by omega
  conv at h => lhs; lhs; rhs; rw [e]
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

private def succHead {v r : ℕ} {w : Fin (v+1) → ℕ} (hw : w 0 + 1 ≤ r)
    (x : Feasible w (r - (w 0 + 1))) : Feasible w r := by
  refine ⟨Fin.cons (x.val 0 + 1) (Fin.tail x.val), ?_⟩
  have h := x.property
  rw [cost_split] at h
  rw [cost_cons, Nat.mul_add, Nat.mul_one]
  omega

/-- The first block has head zero. Subtracting one from a positive head identifies
the second block with feasible tuples for the reduced budget. -/
def partition {v r : ℕ} (w : Fin (v+1) → ℕ) (hw : w 0 + 1 ≤ r) :
    Feasible w r ≃ Feasible (Fin.tail w) r ⊕ Feasible w (r - (w 0 + 1)) where
  toFun x := if h : x.val 0 = 0 then .inl ⟨Fin.tail x.val, by
    have hx := x.property
    simpa [cost_split w x.val, h] using hx⟩ else .inr (predHead x h)
  invFun := Sum.elim (zeroExtend w) (succHead hw)
  left_inv x := by
    dsimp only
    split <;> rename_i h
    · apply Subtype.ext
      change Fin.cons 0 (Fin.tail x.val) = x.val
      simp [← h]
    · apply Subtype.ext
      change Fin.cons ((x.val 0 - 1) + 1) (Fin.tail x.val) = x.val
      rw [show x.val 0 - 1 + 1 = x.val 0 by omega, Fin.cons_self_tail]
  right_inv y := by
    rcases y with y | y
    · simp [zeroExtend]
    · simp [succHead, predHead]

def skipHead {v r : ℕ} (w : Fin (v+1) → ℕ) (hw : ¬ w 0 + 1 ≤ r) :
    Feasible w r ≃ Feasible (Fin.tail w) r where
  toFun x := ⟨Fin.tail x.val, by have h := x.property; rw [cost_split] at h; omega⟩
  invFun := zeroExtend w
  left_inv x := by
    have h := x.property
    rw [cost_split] at h
    have hz : x.val 0 = 0 := by
      by_contra hn
      have hh := Nat.mul_le_mul_left (w 0 + 1) (show 1 ≤ x.val 0 by omega)
      simp only [Nat.mul_one] at hh
      omega
    apply Subtype.ext
    change Fin.cons 0 (Fin.tail x.val) = x.val
    rw [← hz, Fin.cons_self_tail]
  right_inv y := by ext i; simp [zeroExtend]

/-- Count from the current suffix. Drop the head or buy one unit at its cost. -/
def N : (v : ℕ) → (Fin v → ℕ) → ℕ → ℕ
  | 0, _, _ => 1
  | v+1, w, r => N v (Fin.tail w) r +
      if w 0 + 1 ≤ r then N (v+1) w (r - (w 0 + 1)) else 0
termination_by v _ r => (v,r)

/-- Fill the first `b` cells in order. Each cell reads the next suffix and at most
one earlier cell of the current row. -/
def fill (next : Array ℕ) (price : ℕ) : ℕ → Array ℕ
  | 0 => #[]
  | b+1 =>
    let row := fill next price b
    row.push (next[b]?.getD 0 + if price ≤ b then row[b-price]?.getD 0 else 0)

private theorem fill_size (next : Array ℕ) (price b : ℕ) : (fill next price b).size = b := by
  induction b <;> simp [fill, *]

private theorem fill_get {v : ℕ} (w : Fin (v+1) → ℕ) (next : Array ℕ) (cap : ℕ)
    (hn : ∀ b < cap, next[b]? = some (N v (Fin.tail w) b)) :
    ∀ width ≤ cap, ∀ b < width, (fill next (w 0+1) width)[b]? = some (N (v+1) w b) := by
  intro width
  induction width with
  | zero => omega
  | succ width ih =>
    intro hw b hb
    by_cases h : b < width
    · rw [fill, Array.getElem?_push_lt (by simpa only [fill_size] using h)]
      simpa only [getElem?_pos (fill next (w 0+1) width) b (show b < (fill next (w 0+1) width).size by simpa only [fill_size] using h)] using ih (by omega) b h
    · have he : b = width := by omega
      subst b
      rw [fill, Array.getElem?_push]
      simp only [fill_size, ↓reduceIte]
      rw [N, hn width (by omega)]
      by_cases hp : w 0+1 ≤ width
      · simp [hp, ih (by omega) (width - (w 0+1)) (by omega)]
      · simp [hp]

/-- Build through the suffixes from right to left. Only two rows are needed for one count. -/
def countRow : (v : ℕ) → (Fin v → ℕ) → ℕ → Array ℕ
  | 0, _, width => Array.replicate width 1
  | v+1, w, width => fill (countRow v (Fin.tail w) width) (w 0 + 1) width

theorem countRow_get (v : ℕ) (w : Fin v → ℕ) (width b : ℕ) (hb : b < width) :
    (countRow v w width)[b]? = some (N v w b) := by
  induction v generalizing b with
  | zero => simp [countRow, N, hb]
  | succ v ih =>
    exact fill_get w _ width (fun b hb => ih (Fin.tail w) b hb) width le_rfl b hb

def cachedCount (v : ℕ) (w : Fin v → ℕ) (r : ℕ) :=
  ((countRow v w (r+1))[r]?).getD 0

@[csimp] theorem use_cachedCount : N = cachedCount := by
  funext v w r
  simp [cachedCount, countRow_get v w _ r (Nat.lt_succ_self r)]

/-- Delay building a recursive equivalence until that block is selected. -/
private def delayed {α β : Type} (e : Unit → α ≃ β) : α ≃ β where
  toFun x := e () x
  invFun x := (e ()).symm x
  left_inv x := (e ()).left_inv x
  right_inv x := (e ()).right_inv x

private def emptyEquiv (w : Fin 0 → ℕ) (r : ℕ) : Fin 1 ≃ Feasible w r where
  toFun _ := ⟨Fin.elim0, by simp [cost]⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim ..
  right_inv _ := Subtype.ext (funext fun i => i.elim0)

/-- Unrank by testing a block boundary. The inverse adds the same offset when
the head is positive. No tuple list is enumerated. -/
def index : (v : ℕ) → (w : Fin v → ℕ) → (r : ℕ) → Fin (N v w r) ≃ Feasible w r
  | 0, w, r => (finCongr (by rw [N])).trans (emptyEquiv w r)
  | v+1, w, r => by
    by_cases hw : w 0 + 1 ≤ r
    · exact (finCongr (by rw [N, if_pos hw])).trans
        (finSumFinEquiv.symm.trans (((delayed fun _ => index v (Fin.tail w) r).sumCongr
          (delayed fun _ => index (v+1) w (r - (w 0 + 1)))).trans (partition w hw).symm))
    · exact (finCongr (by rw [N, if_neg hw, Nat.add_zero])).trans
        ((index v (Fin.tail w) r).trans (skipHead w hw).symm)
termination_by v _ r => (v,r)

theorem digit_le {v r : ℕ} {w : Fin v → ℕ} (x : Feasible w r) (z : Fin v) :
    x.val z ≤ r := by
  calc
    x.val z ≤ (w z + 1) * x.val z := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ cost w x.val := Finset.single_le_sum (fun i _ => Nat.zero_le ((w i + 1) * x.val i)) (mem_univ z)
    _ ≤ r := x.property

def bounded {v r : ℕ} (w : Fin v → ℕ) :
    Feasible w r ≃ {x : Fin v → Fin (r+1) // ∑ z, (w z + 1) * (x z).val < r+1} where
  toFun x := ⟨fun z => ⟨x.val z, Nat.lt_succ_of_le (digit_le x z)⟩, Nat.lt_succ_of_le x.property⟩
  invFun x := ⟨fun z => (x.val z).val, Nat.le_of_lt_succ x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count_bound {v r : ℕ} (w : Fin v → ℕ) : N v w r ≤ (r+1)^v := by
  let e := (index v w r).trans (bounded w)
  have h := Fintype.card_le_of_injective (fun j => (e j).val) (Subtype.val_injective.comp e.injective)
  simpa using h

theorem count_bits {v r : ℕ} (w : Fin v → ℕ) :
    (N v w r).size ≤ v * Nat.clog 2 (r+1) + 1 := by
  apply Nat.size_le.mpr
  have h := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (r+1)) v
  rw [← Nat.pow_mul, Nat.mul_comm (Nat.clog 2 (r+1))] at h
  exact (count_bound w |>.trans h).trans_lt (by rw [pow_succ]; have := Nat.two_pow_pos (v * Nat.clog 2 (r+1)); omega)

/-- Fill the public mode index using the caller's positive weights and density proof. -/
def modes {M D v q : ℕ} (hq : 0 < q) (w : Fin v → ℕ)
    (hp : ∀ z, 0 < w z ∧ w z < q)
    (hd : ∀ b, (univ.filter fun z => w z = b).card * D ≤ 6*M) :
    DetDLP.AppendixD4.Modes M D q := by
  cases q with
  | zero => omega
  | succ r =>
    let w' := fun z => w z - 1
    have he (z) : w' z + 1 = w z := Nat.sub_add_cancel (hp z).1
    refine ⟨v, w, hp, hd, N v w' r, ((index v w' r).trans (bounded w')).trans ?_⟩
    exact Equiv.subtypeEquivRight (fun x => by simp only [he])

theorem rank_unrank {v r : ℕ} (w : Fin v → ℕ) (j : Fin (N v w r)) :
    (index v w r).symm (index v w r j) = j := (index v w r).symm_apply_apply j

theorem unrank_rank {v r : ℕ} (w : Fin v → ℕ) (x : Feasible w r) :
    index v w r ((index v w r).symm x) = x := (index v w r).apply_symm_apply x

#print axioms modes
#print axioms count_bits
#print axioms rank_unrank
#print axioms unrank_rank
end OneStepIndex
