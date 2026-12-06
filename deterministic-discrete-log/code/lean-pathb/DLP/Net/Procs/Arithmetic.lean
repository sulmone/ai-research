module

public import ToTuring.Lib.Int
public import ToTuring.Lib.List3
public import ToTuring.Lib.Unary
import Mathlib.Tactic

@[expose] public section

namespace DLP.Net
open Groundwork

/-- Characteristic and the lower coefficients (least significant first) of a monic modulus. -/
abbrev FieldCode := ℕ × List ℕ

private theorem list_len_bound {α : Type} [Enc α] (w : List α) (m : ℕ)
    (h : ∀ a ∈ w, len a ≤ m) : len w ≤ w.length * (m + 2) + 2 := by
  induction w with
  | nil => simp [len_nil]
  | cons a w ih =>
    have ha := h a List.mem_cons_self
    have hw := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [len_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Multiply by the indeterminate and reduce against the monic modulus. -/
def mulX (F : FieldCode) (x : List ℕ) : List ℕ :=
  (List.range F.2.length).map fun i =>
    (F.1 + (if i = 0 then 0 else x.getD (i - 1) 0) % F.1 -
      (x.getD (F.2.length - 1) 0 * F.2.getD i 0) % F.1) % F.1

/-- Add a scalar multiple in the polynomial basis. -/
def addScaled (F : FieldCode) (x : List ℕ) (a : ℕ) (y : List ℕ) : List ℕ :=
  (List.range F.2.length).map fun i => (a * x.getD i 0 + y.getD i 0) % F.1

private theorem len_bound_coords (F : FieldCode) (x : List ℕ)
    (hl : x.length ≤ F.2.length) (hp : ∀ a ∈ x, a < F.1) :
    len x ≤ len F * (len F + 2) + 2 := by
  apply (list_len_bound x (len F.1) (fun a ha => len_nat_mono (Nat.le_of_lt (hp a ha)))).trans
  rw [len_pair]
  have hs := length_le_len F.2
  exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _

@[fun_prop] theorem mulX_poly : PolyT (fun p : FieldCode × List ℕ => mulX p.1 p.2) := by
  unfold mulX
  apply PolyT.map (hl := PolyT.range (Unary.of_length (by fun_prop)))
  fun_prop

@[fun_prop] theorem addScaled_poly :
    PolyT (fun p : FieldCode × List ℕ × ℕ × List ℕ => addScaled p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold addScaled
  apply PolyT.map (hl := PolyT.range (Unary.of_length (by fun_prop)))
  fun_prop

/-- Horner multiplication modulo the monic polynomial. A zero characteristic has a
total fallback, since the encoding admits arbitrary inputs. -/
def fieldMul (F : FieldCode) (x y : List ℕ) : List ℕ :=
  y.reverse.foldl (fun z a => if F.1 = 0 then [] else addScaled F x a (mulX F z)) []

private theorem fieldMulFold_bound (F : FieldCode) (x y : List ℕ) :
    len (y.foldl (fun z a => if F.1 = 0 then [] else addScaled F x a (mulX F z)) []) ≤ len F * (len F + 2) + 2 := by
  have h (w : List ℕ) (z : List ℕ) (hl : z.length ≤ F.2.length)
      (hv : ∀ a ∈ z, a < F.1) :
      len (w.foldl (fun c a => if F.1 = 0 then [] else addScaled F x a (mulX F c)) z) ≤ len F * (len F + 2) + 2 := by
    induction w generalizing z with
    | nil => exact len_bound_coords F z hl hv
    | cons a w ih =>
      rw [List.foldl_cons]
      apply ih
      · split <;> simp [addScaled]
      · split
        · simp
        · rename_i hp
          intro n hn
          simp only [addScaled, List.mem_map] at hn
          obtain ⟨i, _, rfl⟩ := hn
          exact Nat.mod_lt _ (by omega)
  exact h y [] (by simp) (by simp)

theorem fieldMul_len (F : FieldCode) (x y : List ℕ) :
    len (fieldMul F x y) ≤ len F * (len F + 2) + 2 :=
  fieldMulFold_bound F x y.reverse

@[fun_prop] theorem fieldMul_poly :
    PolyT (fun p : FieldCode × List ℕ × List ℕ => fieldMul p.1 p.2.1 p.2.2) := by
  unfold fieldMul
  apply PolyT.foldl (by fun_prop) (by fun_prop)
  · fun_prop
  · refine ⟨fun n => n * (n + 2) + 2, (PB.id'.mul (PB.id'.add (PB.const 2))).add (PB.const 2), ?_⟩
    intro p k
    refine (fieldMulFold_bound _ _ _).trans ?_
    have hn : len p.1 ≤ len p := by rw [len_pair p.1 p.2]; omega
    exact Nat.add_le_add_right (Nat.mul_le_mul hn (Nat.add_le_add_right hn 2)) _

/-- Binary exponentiation. The supplied word is little endian. -/
def fieldPow (F : FieldCode) (x : List ℕ) (bits : List Bool) : List ℕ :=
  bits.reverse.foldl (fun acc bit =>
    let sq := fieldMul F acc acc
    if bit then fieldMul F sq x else sq) [1]

@[fun_prop] theorem fieldPow_poly :
    PolyT (fun p : FieldCode × List ℕ × List Bool => fieldPow p.1 p.2.1 p.2.2) := by
  unfold fieldPow
  apply PolyT.foldl (by fun_prop) (by fun_prop)
  · fun_prop
  · refine ⟨fun n => n * (n + 2) + 7, (PB.id'.mul (PB.id'.add (PB.const 2))).add (PB.const 7), ?_⟩
    intro p k
    have h (w : List Bool) (a : List ℕ) (ha : len a ≤ len p.1 * (len p.1 + 2) + 7) :
        len (w.foldl (fun acc bit =>
          if bit then fieldMul p.1 (fieldMul p.1 acc acc) p.2.1 else fieldMul p.1 acc acc) a) ≤
            len p.1 * (len p.1 + 2) + 7 := by
      induction w generalizing a with
      | nil => exact ha
      | cons b w ih =>
        rw [List.foldl_cons]
        apply ih
        split
        · have := fieldMul_len p.1 (fieldMul p.1 a a) p.2.1
          omega
        · have := fieldMul_len p.1 a a
          omega
    refine (h _ _ ?_).trans ?_
    · have h1 : len ([1] : List ℕ) = 9 := rfl
      rw [h1]
      have : 2 ≤ len p.1 := by rw [len_pair]; omega
      have := Nat.mul_le_mul this (show 4 ≤ len p.1 + 2 by omega)
      omega
    · have hn : len p.1 ≤ len p := by rw [len_pair p.1 p.2]; omega
      exact Nat.add_le_add_right (Nat.mul_le_mul hn (Nat.add_le_add_right hn 2)) _

/-- Evaluate the coordinate polynomial at the Kronecker radix by Horner's rule. -/
def pack (radix : ℕ) (x : List ℕ) : ℕ :=
  x.reverse.foldl (fun a c => a * radix + c) 0

private theorem len_add_le (n m : ℕ) : len (n + m) ≤ len n + len m + 1 := by
  rw [len_nat, len_nat, len_nat]
  have h : Nat.size (n + m) ≤ Nat.size n + Nat.size m + 1 := by
    rw [Nat.size_le, pow_succ]
    have h1 := Nat.lt_size_self n
    have h2 := Nat.lt_size_self m
    have h3 : 2 ^ Nat.size n ≤ 2 ^ (Nat.size n + Nat.size m) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ Nat.size m ≤ 2 ^ (Nat.size n + Nat.size m) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  omega

@[fun_prop] theorem pack_poly : PolyT (fun p : ℕ × List ℕ => pack p.1 p.2) := by
  unfold pack
  apply PolyT.foldl_add (by fun_prop) (by fun_prop)
  · fun_prop
  · refine ⟨fun n => n + 1, PB.id'.add (PB.const 1), ?_⟩
    intro p a c hc
    have hm := PolyT.len_mul_le a p.1
    have hd := len_le_of_mem (List.mem_reverse.mp hc)
    have hs := len_add_le (a * p.1) c
    rw [len_pair]
    dsimp only
    omega

end DLP.Net
