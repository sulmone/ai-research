import Ledger

namespace Cover
open Ledger

-- Consecutive, certified closed intervals cover every real coordinate in the span.
structure Cell (W : Type) where
  right : Q
  witness : W

def check {W} (test : Q → Q → W → Bool) : Q → Q → List (Cell W) → Bool
  | l, r, [] => decide (l = r)
  | l, r, s :: rest => decide (l < s.right) && test l s.right s.witness &&
      check test s.right r rest

def Covered {W} (test : Q → Q → W → Bool) (l r : Q) : Prop :=
  ∀ x : ℝ, l ≤ x → x ≤ r → ∃ (a b : Q) (w : W), (a:ℝ) ≤ x ∧ x ≤ (b:ℝ) ∧ test a b w = true

theorem of_check {W} {test : Q → Q → W → Bool} {l r : Q} {cells : List (Cell W)}
    (h : check test l r cells = true) (ne : cells ≠ []) : Covered test l r := by
  intro x hx hr
  induction cells generalizing l with
  | nil => contradiction
  | cons s rest ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_or_gt x (s.right:ℝ) with h₁ | h₁
    · exact ⟨l, s.right, s.witness, hx, h₁, h.1.2⟩
    · have nz : rest ≠ [] := by
        intro he
        have eq := h.2
        simp [he, check] at eq
        rw [eq] at h₁
        linarith
      exact ih h.2 nz h₁.le

theorem join {W} {test : Q → Q → W → Bool} {l m r : Q}
    (a : Covered test l m) (b : Covered test m r) : Covered test l r := by
  intro x hx hr
  rcases le_total x (m:ℝ) with h | h
  · exact a x hx h
  · exact b x h hr

structure ChainRoots where
  discHi : Q
  radLo : Q
  widthHi : Q

def unit : Q := 1/10^15
def anchor : Q := 59472/100000
def price : Q := 1414213562373095/10^15
def slope : Q := 2*price/3 - 4/(9*anchor^3)
def tangent (x : Q) := 2/(9*anchor^2)+2*price*anchor/3 + slope*(x-anchor)

theorem tangentGuards : 0 < price ∧ price^2 ≤ 2 ∧ 2 < (price+unit)^2 ∧ slope < 0 := by decide +kernel

-- The three endpoints bracket the discriminant, height debit, and width.
def roundedRadicals (c l r : Q) (w : ChainRoots) : Bool := Id.run do
  let j := c-l
  let a := 9*r*j^2/2
  let d := (c-r)/r
  let s := a-d-1
  let grows := decide (1 < a/2-d)
  let u := if grows then (s+w.discHi)/2 else 1
  let rad := 2*c*(1+1/u)
  let height := 2*r*j-2*w.radLo/3
  return decide (0 < l ∧ l < r ∧ 0 < c-r ∧ 1 ≤ u) &&
    (!grows || decide (0 < s ∧ 0 ≤ w.discHi-unit ∧
      (w.discHi-unit)^2 ≤ s^2-4*d ∧ s^2-4*d < w.discHi^2)) &&
    decide (0 ≤ w.radLo ∧ w.radLo^2 ≤ rad ∧ rad < (w.radLo+unit)^2) &&
    (decide (height ≤ 0) || decide (0 ≤ w.widthHi-unit ∧ (w.widthHi-unit)^2 ≤ height ∧
      height < w.widthHi^2 ∧ j < tangent w.widthHi))

def cutoff (c l r : Q) (w : ChainRoots) : Q :=
  let a := 9*r*(c-l)^2/2
  let d := (c-r)/r
  if 1 < a/2-d then (a-d-1+w.discHi)/2 else 1

def closedStep (c l r : Q) (w : ChainRoots) : Prop :=
  let u := cutoff c l r w
  let j := c-l
  let a := 9*r*j^2/2
  let d := (c-r)/r
  let height := 2*r*j-2*w.radLo/3
  0 < l ∧ l ≤ r ∧ r < c ∧ 1 ≤ u ∧ a*(u/(1+u))-d ≤ u ∧
    0 ≤ w.radLo ∧ w.radLo^2 ≤ 2*c*(1+1/u) ∧
    (height ≤ 0 ∨ (0 ≤ w.widthHi ∧ height ≤ w.widthHi^2 ∧ j < tangent w.widthHi))
instance (c l r w) : Decidable (closedStep c l r w) := by unfold closedStep; infer_instance

def chainTest (c l r : Q) (w : ChainRoots) :=
  roundedRadicals c l r w && decide (closedStep c l r w)

def bridgeBound (size cap l r : Q) :=
  (size*r)^2*(1-l/cap)*(1-(1+1/cap)*l)-size*l^2

def bridgeTest (size cap largest l r : Q) (_ : Unit) := decide (
  0 ≤ l ∧ l < r ∧ (1+1/cap)*r < 1 ∧ bridgeBound size cap l r ≤ largest)

#print axioms of_check
#print axioms join
#print axioms tangentGuards
end Cover
