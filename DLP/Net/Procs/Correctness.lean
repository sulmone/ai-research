module

public import DLP.Net.Procs.Arithmetic
import Mathlib.Tactic

@[expose] public section

namespace DLP.Net
open Finset

/-- Evaluate a polynomial in little-endian coefficient order. -/
def evalCoeffs {R : Type} [Semiring R] (r : R) (x : List ℕ) : R :=
  x.foldr (fun a acc => (a : R) + r * acc) 0

private theorem evalCoeffs_cons {R : Type} [Semiring R] (r : R) (a : ℕ) (x : List ℕ) :
    evalCoeffs r (a :: x) = (a : R) + r * evalCoeffs r x := rfl

theorem pack_eq_evalCoeffs (r : ℕ) (x : List ℕ) : pack r x = evalCoeffs r x := by
  rw [pack, List.foldl_reverse]
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.foldr_cons, evalCoeffs_cons, ih]
    simp only [Nat.cast_id]
    ring

theorem pack_lt_radix_pow (r : ℕ) (x : List ℕ) (h : ∀ a ∈ x, a < r) :
    pack r x < r ^ x.length := by
  rw [pack_eq_evalCoeffs]
  induction x with
  | nil => simp [evalCoeffs]
  | cons a x ih =>
    have ha := h a List.mem_cons_self
    have hx := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [evalCoeffs_cons, Nat.cast_id, List.length_cons, pow_succ]
    calc
      a + r * evalCoeffs r x < r + r * evalCoeffs r x := Nat.add_lt_add_right ha _
      _ = (evalCoeffs r x + 1) * r := by ring
      _ ≤ r ^ x.length * r := Nat.mul_le_mul_right r hx

private theorem evalCoeffs_sum {R : Type} [CommSemiring R] (r : R)
    (x : List ℕ) (n : ℕ) (h : x.length ≤ n) :
    evalCoeffs r x = ∑ i ∈ range n, (x.getD i 0 : R) * r ^ i := by
  induction n generalizing x with
  | zero =>
    cases x with
    | nil => simp [evalCoeffs]
    | cons a x => simp at h
  | succ n ih =>
    cases x with
    | nil => simp [evalCoeffs]
    | cons a x =>
      rw [Finset.sum_range_succ']
      simp only [evalCoeffs_cons, List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
      rw [ih _ (by simpa using h), Finset.mul_sum, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring

theorem pack_eq_sum (r : ℕ) (x : List ℕ) :
    pack r x = ∑ i ∈ range x.length, x.getD i 0 * r ^ i := by
  rw [pack_eq_evalCoeffs, evalCoeffs_sum r x x.length le_rfl]
  simp

private theorem evalCoeffs_map_range {R : Type} [CommSemiring R] (r : R)
    (n : ℕ) (f : ℕ → ℕ) :
    evalCoeffs r ((List.range n).map f) = ∑ i ∈ range n, (f i : R) * r ^ i := by
  rw [evalCoeffs_sum r _ n (by simp)]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i < n := mem_range.mp hi
  have hl : i < ((List.range n).map f).length := by simpa
  simp [List.getD, List.getElem?_eq_getElem hl]

private theorem cast_mod {R : Type} [CommRing R] {p : ℕ} (hp : (p : R) = 0) (x : ℕ) :
    (↑(x % p) : R) = (x : R) := by
  have h := congrArg (fun n : ℕ => (n : R)) (Nat.mod_add_div x p)
  simpa [hp] using h

private theorem eval_addScaled {R : Type} [CommRing R] (r : R) (F : FieldCode)
    (hp : (F.1 : R) = 0) (x y : List ℕ) (a : ℕ)
    (hx : x.length ≤ F.2.length) (hy : y.length ≤ F.2.length) :
    evalCoeffs r (addScaled F x a y) = (a : R) * evalCoeffs r x + evalCoeffs r y := by
  rw [addScaled, evalCoeffs_map_range, evalCoeffs_sum r x _ hx, evalCoeffs_sum r y _ hy,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [cast_mod hp, Nat.cast_add, Nat.cast_mul]
  ring

private theorem eval_mulX {R : Type} [CommRing R] (r : R) (F : FieldCode)
    (hp : 0 < F.1) (hchar : (F.1 : R) = 0)
    (hroot : r ^ F.2.length + evalCoeffs r F.2 = 0) (x : List ℕ)
    (hx : x.length ≤ F.2.length) : evalCoeffs r (mulX F x) = r * evalCoeffs r x := by
  cases hn : F.2.length with
  | zero =>
    have hx' : x = [] := List.length_eq_zero_iff.mp (by omega)
    simp [mulX, hn, hx', evalCoeffs]
  | succ n =>
    rw [mulX, hn, evalCoeffs_map_range]
    have hcoeff (i : ℕ) :
        (↑((F.1 + (if i = 0 then 0 else x.getD (i - 1) 0) % F.1 -
          (x.getD (n + 1 - 1) 0 * F.2.getD i 0) % F.1) % F.1) : R) =
          (↑(if i = 0 then 0 else x.getD (i - 1) 0) : R) -
            (x.getD n 0 : R) * (F.2.getD i 0 : R) := by
      have hle : (x.getD (n + 1 - 1) 0 * F.2.getD i 0) % F.1 ≤
          F.1 + (if i = 0 then 0 else x.getD (i - 1) 0) % F.1 :=
        (Nat.mod_lt _ hp).le.trans (Nat.le_add_right _ _)
      rw [cast_mod hchar, Nat.cast_sub hle, Nat.cast_add, cast_mod hchar, cast_mod hchar,
        Nat.cast_mul, hchar, zero_add, Nat.add_sub_cancel]
    simp only [hcoeff, sub_mul]
    rw [Finset.sum_sub_distrib]
    have htail : ∑ i ∈ range (n + 1), ((x.getD n 0 : R) * (F.2.getD i 0 : R)) * r ^ i =
        (x.getD n 0 : R) * evalCoeffs r F.2 := by
      rw [evalCoeffs_sum r F.2 (n + 1) (by omega), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    have hhead :
        ∑ i ∈ range (n + 1), (↑(if i = 0 then 0 else x.getD (i - 1) 0) : R) * r ^ i =
          r * ∑ i ∈ range n, (x.getD i 0 : R) * r ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, ite_true, Nat.cast_zero, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
    rw [hhead, htail, evalCoeffs_sum r x (n + 1) (by omega), Finset.sum_range_succ]
    rw [hn] at hroot
    have hr : evalCoeffs r F.2 = -(r ^ (n + 1)) := eq_neg_of_add_eq_zero_right hroot
    rw [hr, pow_succ]
    ring

private theorem mulX_length (F : FieldCode) (x : List ℕ) :
    (mulX F x).length = F.2.length := by simp [mulX]

/-- Horner multiplication evaluates to the product at a root of the monic modulus in
characteristic dividing the coded characteristic. -/
theorem eval_fieldMul {R : Type} [CommRing R] (r : R) (F : FieldCode)
    (hp : 0 < F.1) (hchar : (F.1 : R) = 0)
    (hroot : r ^ F.2.length + evalCoeffs r F.2 = 0) (x y : List ℕ)
    (hx : x.length ≤ F.2.length) :
    evalCoeffs r (fieldMul F x y) = evalCoeffs r x * evalCoeffs r y := by
  rw [fieldMul, List.foldl_reverse]
  induction y with
  | nil => simp [evalCoeffs]
  | cons a y ih =>
    rw [List.foldr_cons, ite_eq_right (by omega), eval_addScaled r F hchar _ _ _ hx (mulX_length F _).le,
      eval_mulX r F hp hchar hroot _]
    · rw [ih]
      rw [evalCoeffs_cons]
      ring
    · cases y with
      | nil => simp
      | cons b y =>
        rw [List.foldr_cons, ite_eq_right (by omega)]
        simp [addScaled]

theorem fieldMul_length_le (F : FieldCode) (x y : List ℕ) :
    (fieldMul F x y).length ≤ F.2.length := by
  rw [fieldMul, List.foldl_reverse]
  cases y with
  | nil => simp
  | cons a y =>
    rw [List.foldr_cons]
    split <;> simp [addScaled]

private theorem fieldMul_coeff_lt (F : FieldCode) (hp : 0 < F.1) (x y : List ℕ)
    (a : ℕ) (ha : a ∈ fieldMul F x y) : a < F.1 := by
  rw [fieldMul, List.foldl_reverse] at ha
  cases y with
  | nil => simp at ha
  | cons b y =>
    rw [List.foldr_cons, ite_eq_right (by omega)] at ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact Nat.mod_lt _ hp

theorem fieldPow_canonical (F : FieldCode) (hp : 1 < F.1) (hn : 0 < F.2.length)
    (x : List ℕ) (b : List Bool) :
    (fieldPow F x b).length ≤ F.2.length ∧ ∀ a ∈ fieldPow F x b, a < F.1 := by
  unfold fieldPow
  rw [List.foldl_reverse]
  cases b with
  | nil => simpa [Nat.succ_le_iff] using And.intro hn hp
  | cons bit b =>
    rw [List.foldr_cons]
    dsimp only
    split <;> exact ⟨fieldMul_length_le _ _ _, fun _ ha => fieldMul_coeff_lt _ (by omega) _ _ _ ha⟩

/-- The value of a little-endian exponent word. -/
def exponentValue (b : List Bool) : ℕ := b.foldr (fun bit n => n + n + bit.toNat) 0

theorem exponentValue_shift (s : List Unit) (b : List Bool) :
    exponentValue (s.map (fun _ => false) ++ b) = 2 ^ s.length * exponentValue b := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.cons_append, exponentValue, List.foldr_cons,
      Bool.toNat_false, Nat.add_zero, List.length_cons] at *
    rw [ih, pow_succ]
    ring

/-- The squaring fold computes exactly the indicated field power. -/
theorem eval_fieldPow {R : Type} [CommRing R] (r : R) (F : FieldCode)
    (hp : 0 < F.1) (hchar : (F.1 : R) = 0)
    (hroot : r ^ F.2.length + evalCoeffs r F.2 = 0)
    (hn : 0 < F.2.length) (x : List ℕ) (b : List Bool) :
    evalCoeffs r (fieldPow F x b) = evalCoeffs r x ^ exponentValue b := by
  unfold fieldPow
  rw [List.foldl_reverse]
  let step : Bool → List ℕ → List ℕ := fun bit acc =>
    let sq := fieldMul F acc acc
    if bit then fieldMul F sq x else sq
  change evalCoeffs r (b.foldr step [1]) = _
  have hlen (w : List Bool) : (w.foldr step [1]).length ≤ F.2.length := by
    cases w with
    | nil => simp only [List.foldr_nil, List.length_cons, List.length_nil]; omega
    | cons a w =>
      rw [List.foldr_cons]
      unfold step
      dsimp only
      split <;> apply fieldMul_length_le
  induction b with
  | nil => simp [evalCoeffs, exponentValue]
  | cons a b ih =>
    rw [List.foldr_cons]
    dsimp only [step]
    cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · rw [eval_fieldMul r F hp hchar hroot _ _ (hlen b), ih]
      simp [exponentValue, pow_add]
    · rw [eval_fieldMul r F hp hchar hroot _ _ (fieldMul_length_le _ _ _),
        eval_fieldMul r F hp hchar hroot _ _ (hlen b), ih]
      simp [exponentValue, pow_add]

end DLP.Net
