module

public import DLP.Net.Core

@[expose] public section

namespace DLP.Net
open NetGraph

def lowBits {d : ℕ} (x : Fin d → Bool) (k : ℕ) (hk : k ≤ d) : Fin k → Bool :=
  fun i => x (Fin.castLE hk i)

private theorem bits_lowBits_succ {d k : ℕ} (x : Fin d → Bool) (hk : k < d) :
    bitsOf (lowBits x (k + 1) hk) =
      bitsOf (lowBits x k (by omega)) + (if x ⟨k, hk⟩ then 2 ^ k else 0) := by
  rw [bitsOf, Fin.sum_univ_castSucc]
  rfl

/-- Reading a binary word as an integer preserves each bit. -/
theorem testBit_bitsOf {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    (bitsOf x).testBit i.val = x i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    let low : Fin d → Bool := fun j => x j.castSucc
    have hsum : bitsOf x = bitsOf low + (if x (Fin.last d) then 2 ^ d else 0) := by
      rw [bitsOf, Fin.sum_univ_castSucc]
      rfl
    have hlo := bitsOf_lt low
    rw [hsum]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (bitsOf low + (if x (Fin.last d) then 2 ^ d else 0)).testBit d = x (Fin.last d)
      cases h : x (Fin.last d)
      · simpa [h] using Nat.testBit_lt_two_pow hlo
      · simp [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlo]
    · change (bitsOf low + (if x (Fin.last d) then 2 ^ d else 0)).testBit j.val = low j
      cases h : x (Fin.last d)
      · simpa [h] using ih low j
      · simp [Nat.add_comm, Nat.testBit_two_pow_add_gt j.isLt, ih low j]

theorem bitsOf_lowBits_mod {d : ℕ} (x : Fin d → Bool) (k : ℕ) (hk : k ≤ d) :
    bitsOf (lowBits x k hk) = bitsOf x % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases h : i < k
  · have hi : i < d := h.trans_le hk
    change (bitsOf (lowBits x k hk)).testBit (⟨i, h⟩ : Fin k).val =
      (decide (i < k) && (bitsOf x).testBit (⟨i, hi⟩ : Fin d).val)
    rw [testBit_bitsOf (lowBits x k hk) ⟨i, h⟩, testBit_bitsOf x ⟨i, hi⟩]
    simp [h, lowBits]
  · have hbound : bitsOf (lowBits x k hk) < 2 ^ i :=
      (bitsOf_lt _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h))
    simp [h, Nat.testBit_lt_two_pow hbound]

def borrowStep (x c u : Bool) : Bool := decide (x.toNat < c.toNat + u.toNat)

def borrowAt {d : ℕ} (x c : Fin d → Bool) (k : Fin (d + 1)) : Bool :=
  decide (bitsOf (lowBits x k.val (by omega)) < bitsOf (lowBits c k.val (by omega)))

@[simp] theorem borrowAt_zero {d : ℕ} (x c : Fin d → Bool) :
    borrowAt x c 0 = false := by
  change decide (bitsOf (lowBits x 0 _) < bitsOf (lowBits c 0 _)) = false
  simp [bitsOf]

@[simp] theorem borrowAt_last {d : ℕ} (x c : Fin d → Bool) :
    borrowAt x c (Fin.last d) = decide (bitsOf x < bitsOf c) := rfl

theorem borrowAt_mod {d : ℕ} (x c : Fin d → Bool) (k : Fin (d + 1)) :
    borrowAt x c k = decide (bitsOf x % 2 ^ k.val < bitsOf c % 2 ^ k.val) := by
  simp [borrowAt, bitsOf_lowBits_mod]

/-- The local subtraction rule equals the comparison of the two low lowBitses. -/
theorem borrowAt_succ {d : ℕ} (x c : Fin d → Bool) (i : Fin d) :
    borrowAt x c i.succ = borrowStep (x i) (c i) (borrowAt x c i.castSucc) := by
  have hx := bitsOf_lt (lowBits x i.val (by omega))
  have hc := bitsOf_lt (lowBits c i.val (by omega))
  simp only [borrowAt, Fin.val_succ, Fin.val_castSucc, bits_lowBits_succ x i.isLt,
    bits_lowBits_succ c i.isLt, Fin.eta]
  by_cases h : bitsOf (lowBits x i.val (by omega)) < bitsOf (lowBits c i.val (by omega)) <;>
    cases x i <;> cases c i <;> simp [borrowStep, h] <;> omega

/-- The endpoint convention also covers public bounds at or above 2^d. -/
def publicWord (d L : ℕ) : Fin d → Bool :=
  (wordEquiv d).symm ⟨L % 2 ^ d, Nat.mod_lt _ (by positivity)⟩

theorem borrowAt_public {d L : ℕ} (x : Fin d → Bool) :
    (if L < 2 ^ d then borrowAt x (publicWord d L) (Fin.last d) else true) =
      decide (bitsOf x < L) := by
  by_cases h : L < 2 ^ d
  · simp [h, publicWord, Nat.mod_eq_of_lt h, bitsOf_word]
  · have hl : bitsOf x < L := (bitsOf_lt x).trans_le (Nat.le_of_not_gt h)
    simp [h, hl]

/-- Public comparison with d+1 private borrow variables and two unary pins.
The first d variables are the external input bits. When lt is false the
endpoint accepts the complementary comparison. -/
@[reducible] def borrowGraph (d L : ℕ) (lt : Bool) : NetGraph (Fin d ⊕ Fin (d + 1)) where
  Vertex := Fin d ⊕ Bool
  arity
    | .inl _ => 3
    | .inr _ => 1
  port
    | .inl i, j => ![.inl i, .inr i.castSucc, .inr i.succ] j
    | .inr false, _ => .inr 0
    | .inr true, _ => .inr (Fin.last d)
  tensor
    | .inl i, y => ind (y 2 = borrowStep (y 0) (publicWord d L i) (y 1))
    | .inr false, y => ind (y 0 = false)
    | .inr true, y => ind ((if L < 2 ^ d then y 0 else true) = lt)

theorem borrowGraph_eval {d L : ℕ} (lt : Bool) (x : Fin d → Bool)
    (u : Fin (d + 1) → Bool) :
    (borrowGraph d L lt).eval (Sum.elim x u) =
      ind (u = borrowAt x (publicWord d L) ∧ decide (bitsOf x < L) = lt) := by
  classical
  have canonical : (u 0 = false ∧
      (∀ i : Fin d, u i.succ = borrowStep (x i) (publicWord d L i) (u i.castSucc))) ↔
      u = borrowAt x (publicWord d L) := by
    constructor
    · rintro ⟨h0, hs⟩
      funext k
      induction k using Fin.induction with
      | zero => simpa using h0
      | succ i ih => rw [hs i, borrowAt_succ, ih]
    · rintro rfl
      exact ⟨borrowAt_zero .., borrowAt_succ x (publicWord d L)⟩
  unfold eval
  change (∏ v : Fin d ⊕ Bool, (borrowGraph d L lt).tensor v _) = _
  rw [Fintype.prod_sum_type, Fintype.prod_bool]
  change (∏ i : Fin d, ind (u i.succ = borrowStep (x i) (publicWord d L i) (u i.castSucc))) *
      (ind ((if L < 2 ^ d then u (Fin.last d) else true) = lt) * ind (u 0 = false)) = _
  rw [prod_ind]
  by_cases h0 : u 0 = false <;>
    by_cases hs : ∀ i : Fin d, u i.succ = borrowStep (x i) (publicWord d L i) (u i.castSucc)
  · have hu := canonical.mp ⟨h0, hs⟩
    rw [show ind (∀ i : Fin d, u i.succ = borrowStep (x i) (publicWord d L i) (u i.castSucc)) = 1 by simp [ind, hs],
      show ind (u 0 = false) = 1 by simp [ind, h0], one_mul, mul_one, hu, borrowAt_public]
    simp [ind]
  · have hu : u ≠ borrowAt x (publicWord d L) := fun h => hs (canonical.mpr h).2
    simp [ind, h0, hs, hu]
  · have hu : u ≠ borrowAt x (publicWord d L) := fun h => h0 (canonical.mpr h).1
    simp [ind, h0, hu]
  · have hu : u ≠ borrowAt x (publicWord d L) := fun h => h0 (canonical.mpr h).1
    simp [ind, h0, hs, hu]

theorem borrowGraph_contract {d L : ℕ} (lt : Bool) (x : Fin d → Bool) :
    (∑ u : Fin (d + 1) → Bool, (borrowGraph d L lt).eval (Sum.elim x u)) =
      ind (decide (bitsOf x < L) = lt) := by
  simp_rw [borrowGraph_eval]
  rw [Fintype.sum_eq_single (borrowAt x (publicWord d L))]
  · simp [ind]
  · intro u hu
    simp [ind, hu]

theorem borrowGraph_size (d L : ℕ) (lt : Bool) :
    (borrowGraph d L lt).N = 2 * d + 1 ∧
    (borrowGraph d L lt).V = d + 2 ∧
    (borrowGraph d L lt).incidence = 3 * d + 2 ∧
    (borrowGraph d L lt).Δ ≤ 3 := by
  refine ⟨?_, ?_, ?_, Δ_le _ ?_⟩
  · simp [N, Fintype.card_sum]; omega
  · simp [V, borrowGraph, Fintype.card_sum]
  · rw [incidence_eq]
    change (∑ v : Fin d ⊕ Bool, (borrowGraph d L lt).arity v) = _
    rw [Fintype.sum_sum_type]
    simp [Nat.mul_comm]
  · rintro (i | u)
    · exact le_rfl
    · exact (show 1 ≤ 3 by decide)

abbrev IntervalEdge (d : ℕ) := Fin d ⊕ (Bool × Fin (d + 1))

@[reducible] def intervalGraph (d L₁ L₂ : ℕ) : NetGraph (IntervalEdge d) :=
  ((borrowGraph d L₁ false).rename (Sum.elim Sum.inl (fun k => .inr (false, k)))).join
    ((borrowGraph d L₂ true).rename (Sum.elim Sum.inl (fun k => .inr (true, k))))

/-- Summing out the two borrow strings gives the half-open interval indicator. -/
theorem intervalGraph_contract {d : ℕ} (L₁ L₂ : ℕ) (x : Fin d → Bool) :
    (∑ u : Bool × Fin (d + 1) → Bool, (intervalGraph d L₁ L₂).eval (Sum.elim x u)) =
      ind (L₁ ≤ bitsOf x ∧ bitsOf x < L₂) := by
  classical
  let expected := fun p : Bool × Fin (d + 1) =>
    borrowAt x (publicWord d (if p.1 then L₂ else L₁)) p.2
  have hEval (u : Bool × Fin (d + 1) → Bool) :
      (intervalGraph d L₁ L₂).eval (Sum.elim x u) =
        ind ((fun k => u (false, k)) = borrowAt x (publicWord d L₁) ∧
          decide (bitsOf x < L₁) = false) *
        ind ((fun k => u (true, k)) = borrowAt x (publicWord d L₂) ∧
          decide (bitsOf x < L₂) = true) := by
    rw [intervalGraph, eval_join, eval_rename, eval_rename]
    have h (a : Bool) : Sum.elim x u ∘ Sum.elim Sum.inl (fun k => .inr (a, k)) =
        Sum.elim x (fun k => u (a, k)) := by
      funext p
      cases p <;> rfl
    rw [h false, h true, borrowGraph_eval, borrowGraph_eval]
  rw [Fintype.sum_eq_single expected]
  · rw [hEval]
    simp [expected, ind, ← ite_and, and_comm]
  · intro u hu
    rw [hEval]
    by_cases h : (fun k => u (false, k)) = borrowAt x (publicWord d L₁)
    · have h' : (fun k => u (true, k)) ≠ borrowAt x (publicWord d L₂) := by
        intro hh
        apply hu
        funext p
        rcases p with ⟨a, k⟩
        cases a
        · exact congrFun h k
        · exact congrFun hh k
      simp [ind, h']
    · simp [ind, h]

theorem intervalGraph_size (d L₁ L₂ : ℕ) :
    (intervalGraph d L₁ L₂).N = 3 * d + 2 ∧
      (intervalGraph d L₁ L₂).V = 2 * d + 4 ∧ (intervalGraph d L₁ L₂).Δ ≤ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [N, Fintype.card_sum, Fintype.card_prod]; omega
  · rw [intervalGraph, V_join]
    change (borrowGraph d L₁ false).V + (borrowGraph d L₂ true).V = _
    rw [(borrowGraph_size d L₁ false).2.1, (borrowGraph_size d L₂ true).2.1]
    omega
  · apply (Δ_join_le _ _).trans
    apply max_le
    · exact (borrowGraph_size d L₁ false).2.2.2
    · exact (borrowGraph_size d L₂ true).2.2.2

end DLP.Net
