import Init

namespace RunBounds

/-- One nonempty run before the first change, plus one per change. -/
def choices : List Nat → Nat
  | [] => 1
  | j :: js => (1 + j) * choices js

theorem one_add_le_pow (j : Nat) : 1 + j ≤ 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.pow_succ]
    omega

theorem one_slot (js : List Nat) : choices js ≤ 2 ^ js.sum := by
  induction js with
  | nil => decide
  | cons j js ih =>
    simpa [choices, List.sum_cons, Nat.pow_add] using
      Nat.mul_le_mul (one_add_le_pow j) ih

theorem four_slots (js : List Nat) : choices js ^ 4 ≤ 2 ^ (4 * js.sum) := by
  calc
    choices js ^ 4 ≤ (2 ^ js.sum) ^ 4 := Nat.pow_le_pow_left (one_slot js) 4
    _ = 2 ^ (4 * js.sum) := by rw [← Nat.pow_mul, Nat.mul_comm]

/-- Pinning a difference means that every homogeneous vector is zero on that edge. -/
theorem inherited {V E R : Type} [Zero R] (parent child : V → Prop)
    (diff : V → E → R) (pinned : E → Prop)
    (descends : ∀ v, child v → parent v)
    (fixed : ∀ v, parent v → ∀ e, pinned e → diff v e = 0)
    (v : V) (hv : child v) (e : E) (he : pinned e) : diff v e = 0 :=
  fixed v (descends v hv) e he

end RunBounds

#print axioms RunBounds.four_slots
#print axioms RunBounds.inherited
