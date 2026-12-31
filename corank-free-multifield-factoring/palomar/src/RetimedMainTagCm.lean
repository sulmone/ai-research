module

public import RetimedMainRootCm
public import TenScreenNumericCm

@[expose] public section

/-! Read the preserved prime against the ten mounted source windows in
chronological tag order. A hit returns that tag's actual root frame. -/
noncomputable section
namespace RetimedMainTagCm

open BitTape.Private.Entry (Setting)
open BitTape.Private.Source (dispatchTree)
open BitXCode (T num)
open BitYCost (Call Within)
open BitYSource.Climb (test test_run testMax test_le)
open RetimedMainCallbackCm (Plan routes)
open TenScreenNumericCm (bottom top)

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000

variable {N M k : ℕ}

def inWindow (N p : ℕ) (i : Fin 10) : Bool :=
  decide (2 ^ (bottom N i - 1) < p ∧ p ≤ 2 ^ top N i)

def tag (N p : ℕ) : Fin 10 :=
  ((List.finRange 10).find? (inWindow N p)).getD 0

def slot (c : Plan N) (i : Fin 10) : T :=
  .pair (num (routes i)) (BitYNumber.TopTree (c.top i))

def scan (c : Plan N) : List (Fin 10) → T
  | [] => .literal (slot c 0)
  | i :: rest =>
    let next := scan c rest
    T.branch (test .arg (.literal (num (bottom N i - 1))))
      (T.branch (test .arg (.literal (num (top N i)))) next (.literal (slot c i))) next

def selector (c : Plan N) : T := .pair (scan c (List.finRange 10)) .nil

def testPrice (N M : ℕ) : ℕ := 2 * testMax N M + 12

def price (N M : ℕ) : ℕ := 1 + 10 * testPrice N M

private theorem scan_call (c : Plan N) (p : ℕ) (pSize : p.size ≤ 3*N.size+1)
    (fits : ∀ i, bottom N i - 1 ≤ M ∧ top N i ≤ M) (rows : List (Fin 10)) (ρ : T)
    (arg : Within .arg ρ (num p) 2) :
    Within (scan c rows) ρ (slot c ((rows.find? (inWindow N p)).getD 0))
      (1 + rows.length * testPrice N M) := by
  induction rows with
  | nil =>
    simpa only [scan, List.find?_nil, Option.getD_none, List.length_nil, Nat.zero_mul, Nat.add_zero]
      using (Within.literal (y:=slot c 0) (ρ:=ρ))
  | cons i rest ih =>
    have first := test_run arg (Within.literal (y:=num (bottom N i - 1)))
    have second := test_run arg (Within.literal (y:=num (top N i)))
    have b1 := test_le (N:=N) pSize (fits i).1
    have b2 := test_le (N:=N) pSize (fits i).2
    rw [scan, List.find?_cons]
    by_cases lo : p ≤ 2 ^ (bottom N i - 1)
    · have none : inWindow N p i = false := by simp [inWindow, Nat.not_lt.mpr lo]
      rw [none]
      rw [decide_eq_true lo] at first
      exact (first.yes ih).mono (by simp only [List.length_cons, Nat.succ_mul]; unfold testPrice; omega)
    · rw [decide_eq_false lo] at first
      by_cases hi : p ≤ 2 ^ top N i
      · have yes : inWindow N p i = true := by simp [inWindow, Nat.lt_of_not_ge lo, hi]
        rw [yes]
        rw [decide_eq_true hi] at second
        exact (first.no (second.yes Within.literal)).mono
          (by simp only [List.length_cons, Nat.succ_mul]; unfold testPrice; omega)
      · have none : inWindow N p i = false := by simp [inWindow, hi]
        rw [none]
        rw [decide_eq_false hi] at second
        exact (first.no (second.no ih)).mono
          (by simp only [List.length_cons, Nat.succ_mul]; unfold testPrice; omega)

theorem select_call (c : Plan N) (p : ℕ) (pSize : p.size ≤ 3*N.size+1)
    (fits : ∀ i, bottom N i - 1 ≤ M ∧ top N i ≤ M) :
    Call (selector c) (num p) (slot c (tag N p)) (price N M) := by
  apply Call.body
  simpa only [selector, tag, price, List.length_finRange] using
    scan_call c p pSize fits (List.finRange 10) (.pair (num p) (selector c)) Within.arg

/-- The per-prime encoder runs the ten-window selector itself, then computes
the same-field slope and mounts the chosen physical root request. -/
theorem root_call (c : Plan N) (a : Setting k N) {D : T}
    (fits : BitYSource.Forms.Fits N a.bad a.s M) (get : Call D a.key a.data M)
    (windowFits : ∀ i, bottom N i - 1 ≤ M ∧ top N i ≤ M)
    (tagged : ∀ p, p.Prime → p ≤ N → c.tag p = tag N p)
    (p : ℕ) (prime : p.Prime) (small : p ≤ N) :
    Call (RetimedMainRootCm.initial D (selector c)) (.pair a.key (num p))
      (dispatchTree (c.start a p))
      (RetimedMainRootCm.entryPrice N (M + price N M)) := by
  have pSize := Nat.size_le_size small
  have picked := select_call c p (show p.size ≤ 3*N.size+1 by omega) windowFits
  have lookup : Call (selector c) (num p) (RetimedMainRootCm.selected c p)
      (M + price N M) := by
    unfold RetimedMainRootCm.selected
    rw [tagged p prime small]
    exact picked.mono (by omega)
  have wider : BitYSource.Forms.Fits N a.bad a.s (M + price N M) := by
    obtain ⟨one, degree, q, r, xs, K, B⟩ := fits.bound
    exact ⟨⟨one, by omega, by omega, by omega, by omega, by omega, by omega⟩, fits.limit⟩
  exact RetimedMainRootCm.root_call wider (get.mono (by omega)) p prime small lookup

end RetimedMainTagCm

#print axioms RetimedMainTagCm.select_call
#print axioms RetimedMainTagCm.root_call
