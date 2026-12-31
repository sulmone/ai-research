/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridMarkedGateCm

@[expose] public section

/-! The algebraic quota uses the actual genus report at an ordinary
frame and the actual combined report at a fast frame. -/
noncomputable section
namespace MainHybridNativeAlgebraicCm

open Finset
open BitYSource.Rank (Request)
open MainHybridTrialLawCm (AlgTape LowTape HighTape algebraicBook)
open MainHybridMarkedGateCm (AlgebraicBudget)
open FifthPrintedGateWiring (Report misses incompleteTrees missesFromTrees)
open FieldIncidences (Point)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 5400000

private theorem misses_left {A B : Type} [Fintype A] [Fintype B] (N y x : ℕ) (report : A→Report) :
    (misses N y x (fun t : A×B => report t.1)).card = (misses N y x report).card*Fintype.card B := by
  have eq : misses N y x (fun t : A×B => report t.1) = (misses N y x report) ×ˢ (univ : Finset B) := by
    ext j
    simp only [misses,mem_filter,mem_product,mem_univ,true_and,and_true]
  rw [eq,card_product,card_univ]

private theorem misses_right {A B : Type} [Fintype A] [Fintype B] (N y x : ℕ) (report : B→Report) :
    (misses N y x (fun t : A×B => report t.2)).card = Fintype.card A*(misses N y x report).card := by
  have eq : misses N y x (fun t : A×B => report t.2) = (univ : Finset A) ×ˢ (misses N y x report) := by
    ext j
    simp only [misses,mem_filter,mem_product,mem_univ,true_and]
  rw [eq,card_product,card_univ]

variable {N : ℕ}

theorem ordinary (r : Request N) (K : Finset Point) (live : r.params.live=true) (mode : r.params.fast=false)
    (smooth : ∀ v∈K, SmoothIntervals.smooth r.params.Y (r.task true v).b)
    (fit : ∀ v∈K, (r.task true v).b≤N^3)
    (paid : ∀ x, 0<x → x≤N^3 →
      16*(incompleteTrees N r.params.Y (MainExecutedRationalGate.report N r.params.Y x)).card ≤
        Fintype.card (LowTape r)) : AlgebraicBudget r K := by
  intro v hv
  let x := (r.task true v).b
  have sm := smooth v hv
  have pos := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm)
  have eq : algebraicBook (r.task true v) = fun t : AlgTape r =>
      (MainExecutedRationalGate.report N r.params.Y x t.1).report r.params.Y := by
    funext bits
    change (if r.params.live then if r.params.fast then _ else _ else _) = _
    rw [ite_eq_left live,ite_eq_right (by simp [mode])]
    rfl
  rw [eq]
  change 16*(misses N r.params.Y x (fun t : LowTape r × HighTape r =>
    (MainExecutedRationalGate.report N r.params.Y x t.1).report r.params.Y)).card ≤ Fintype.card (LowTape r × HighTape r)
  rw [misses_left (report:=fun t : LowTape r =>
    (MainExecutedRationalGate.report N r.params.Y x t).report r.params.Y),←Nat.mul_assoc]
  have bound := Nat.mul_le_mul_right (Fintype.card (HighTape r)) ((Nat.mul_le_mul_left _ (missesFromTrees N r.params.Y
    (MainExecutedRationalGate.report N r.params.Y x) sm)).trans (paid x pos (fit v hv)))
  exact bound.trans_eq (Fintype.card_prod (LowTape r) (HighTape r)).symm

theorem fast (r : Request N) (K : Finset Point) (live : r.params.live=true) (mode : r.params.fast=true)
    (smooth : ∀ v∈K, SmoothIntervals.smooth r.params.Y (r.task true v).b)
    (fit : ∀ v∈K, (r.task true v).b≤N^3)
    (paid : ∀ v (mem : v∈K), ∀ h : 0<(r.task true v).b,
      16*(incompleteTrees N r.params.Y (FastEllipticTreeGate.report NativeLiteralPrimeTest.test (N^3) N.size
        r.params.base r.params.Y N.size (r.task true v).b h (fit v mem))).card ≤ Fintype.card (HighTape r)) :
    AlgebraicBudget r K := by
  intro v hv
  let x := (r.task true v).b
  have sm := smooth v hv
  have pos := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm)
  let report := FastEllipticTreeGate.report NativeLiteralPrimeTest.test (N^3) N.size
    r.params.base r.params.Y N.size x pos (fit v hv)
  have eq : algebraicBook (r.task true v) = fun t : AlgTape r => (report t.2).report r.params.Y := by
    funext bits
    change (if r.params.live then if r.params.fast then _ else _ else _) = _
    rw [ite_eq_left live,ite_eq_left mode]
    change (if h : 0<x ∧ x≤N^3 then _ else _) = _
    rw [dite_eq_left ⟨pos,fit v hv⟩]
    rfl
  rw [eq]
  change 16*(misses N r.params.Y x (fun t : LowTape r × HighTape r =>
    (report t.2).report r.params.Y)).card ≤ Fintype.card (LowTape r × HighTape r)
  rw [misses_right (report:=fun t : HighTape r => (report t).report r.params.Y),Fintype.card_prod,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (missesFromTrees N r.params.Y report sm)).trans (paid v hv pos))

end MainHybridNativeAlgebraicCm

#print axioms MainHybridNativeAlgebraicCm.ordinary
#print axioms MainHybridNativeAlgebraicCm.fast
