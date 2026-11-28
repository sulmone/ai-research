import Std

namespace Admission

variable {α : Type}

def tickets (pool : List α) (accept : List α → α → Bool) (h : List α) : Nat :=
  (pool.map fun x => if accept h x then 1 else 0).sum

/-- Total weight of all tapes, doubling at each charged position. -/
def mass (pool : List α) (accept : List α → α → Bool) : Nat → List α → Nat
  | 0, _ => 1
  | r+1, h => (pool.map fun x =>
      (if accept h x then 2 else 1) * mass pool accept r (x :: h)).sum

/-- Number of length-r continuations with at least s additional charges. -/
def tail (pool : List α) (accept : List α → α → Bool) : Nat → List α → Nat → Nat
  | 0, _, s => if s = 0 then 1 else 0
  | r+1, h, s => (pool.map fun x =>
      tail pool accept r (x :: h) (if accept h x then s-1 else s)).sum

private theorem sum_le (xs : List α) (f g : α → Nat) (hyp : ∀ x, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simpa using Nat.add_le_add (hyp x) ih

private theorem mul_sum (xs : List α) (f : α → Nat) (c : Nat) :
    c * (xs.map f).sum = (xs.map fun x => c * f x).sum := by
  induction xs <;> simp_all [Nat.mul_add]

private theorem weight_sum (xs : List α) (a : α → Bool) :
    (xs.map fun x => if a x then 2 else 1).sum =
    xs.length + (xs.map fun x => if a x then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : a x <;> simp [hx,ih] <;> omega

theorem mass_bound (pool : List α) (accept : List α → α → Bool) (K : Nat)
    (hk : ∀ h, tickets pool accept h ≤ K) (r : Nat) (h : List α) :
    mass pool accept r h ≤ (pool.length + K)^r := by
  induction r generalizing h with
  | zero => simp [mass]
  | succ r ih =>
    let w := fun x => if accept h x then 2 else 1
    let C := (pool.length + K)^r
    calc
      mass pool accept (r+1) h ≤ (pool.map fun x => C * w x).sum := by
        apply sum_le
        intro x
        rw [Nat.mul_comm C]
        exact Nat.mul_le_mul_left (w x) (ih (x::h))
      _ = C * (pool.map w).sum := (mul_sum pool w C).symm
      _ ≤ C * (pool.length + K) := by
        apply Nat.mul_le_mul_left
        rw [weight_sum]
        exact Nat.add_le_add_left (hk h) _
      _ = _ := (Nat.pow_succ _ _).symm

theorem tail_weight (pool : List α) (accept : List α → α → Bool)
    (r : Nat) (h : List α) (s : Nat) :
    2^s * tail pool accept r h s ≤ mass pool accept r h := by
  induction r generalizing h s with
  | zero => cases s <;> simp [mass,tail]
  | succ r ih =>
    simp only [tail,mass,mul_sum]
    apply sum_le
    intro x
    cases hx : accept h x with
    | false => simpa [hx] using ih (x::h) s
    | true =>
      cases s with
      | zero =>
        have hh := ih (x::h) 0
        simp only [Nat.pow_zero,Nat.one_mul] at hh
        simp
        omega
      | succ s =>
        have hh := Nat.mul_le_mul_left 2 (ih (x::h) s)
        simpa [hx,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

/-- No independence between successive charge decisions is assumed. -/
theorem adaptive_tail (pool : List α) (accept : List α → α → Bool) (K r s : Nat)
    (hk : ∀ h, tickets pool accept h ≤ K) :
    2^s * tail pool accept r [] s ≤ (pool.length + K)^r :=
  Nat.le_trans (tail_weight pool accept r [] s) (mass_bound pool accept K hk r [])

end Admission
#print axioms Admission.adaptive_tail
