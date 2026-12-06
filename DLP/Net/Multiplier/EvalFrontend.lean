-- Adapted for DLP M6. See LICENSE for the Apache-2.0 terms.
-- Prove2me | Definitions.Def_DetDLP_W4_M5EvalFrontend
-- name    : DetDLP_W4_M5EvalFrontend
-- status  : Definition
-- author  : @Bingsheng
-- created : 2026-11-24T01:33:57.591247+00:00
-- url     : https://prove2.me/theorems/e6c2d74e-4f27-4b53-ae7b-ea01545ebbc0
-- title:
--   Polynomial-time multiplication query parser and budget
-- statement:
--   Proves polynomial time for the frame parser, binary parameter arithmetic and leaf classification, and supplies a unary iteration budget from the quadratic clamp.
-- source:
--   S. Liu, B. Zhang, and K. Ren, "A Deterministic Subexponential-time Algorithm for the Discrete Logarithm Problem", Zhejiang University Preprint, 23 November 2026, Section 2.3, Lemma 2.3 (pp. 8–9)
module

public import DLP.Net.Multiplier.EvalSpec
public import ToTuring.Lib.List3
public import ToTuring.Lib.Nat2
public import ToTuring.Lib.Unary

@[expose] public section

set_option autoImplicit false
namespace DetDLP.w4_M5Evaluator
open Groundwork Groundwork.PolyT
open w4_MulParams w4_M5GraphBounds

attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.any
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.count
attribute [local fun_prop] Groundwork.PolyT.countP
attribute [local fun_prop] Groundwork.PolyT.div
attribute [local fun_prop] Groundwork.PolyT.filter
attribute [local fun_prop] Groundwork.PolyT.filterMap
attribute [local fun_prop] Groundwork.PolyT.flatMap
attribute [local fun_prop] Groundwork.PolyT.fst
attribute [local fun_prop] Groundwork.PolyT.idxOf
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.mod
attribute [local fun_prop] Groundwork.PolyT.mul
attribute [local fun_prop] Groundwork.PolyT.optionElim
attribute [local fun_prop] Groundwork.PolyT.pow_const
attribute [local fun_prop] Groundwork.PolyT.prodMk
attribute [local fun_prop] Groundwork.PolyT.snd
attribute [local fun_prop] Groundwork.PolyT.sum
attribute [local fun_prop] Groundwork.PolyT.sumElim
attribute [local fun_prop] Groundwork.PolyT.testBit
attribute [local fun_prop] Groundwork.PolyT.cond'
attribute [local fun_prop] Groundwork.PolyT.cons'
attribute [local fun_prop] Groundwork.PolyT.find?
attribute [local fun_prop] Groundwork.PolyT.id'
attribute [local fun_prop] Groundwork.PolyT.inl'
attribute [local fun_prop] Groundwork.PolyT.inr'
attribute [local fun_prop] Groundwork.PolyT.ite'
attribute [local fun_prop] Groundwork.PolyT.log2'
attribute [local fun_prop] Groundwork.PolyT.size'
attribute [local fun_prop] Groundwork.PolyT.some'
private theorem clog2_size (n : ℕ) : Nat.clog 2 n = Nat.size (n-1) := by
  apply le_antisymm
  · apply (Nat.clog_le_iff_le_pow (by decide)).2
    have := Nat.lt_size_self (n-1); omega
  · apply Nat.size_le.mpr
    have := Nat.le_pow_clog (by decide : 1 < 2) n
    have : 0 < 2 ^ Nat.clog 2 n := by positivity
    omega

@[local fun_prop] theorem clog2_poly {α} [Enc α] {g : α → ℕ} (hg : PolyT g) :
    PolyT (fun x => Nat.clog 2 (g x)) := by simp only [clog2_size]; fun_prop

private theorem unary_bounded {α} [Enc α] {g : α → ℕ} {l : α → List Bool}
    (hg : PolyT g) (hl : PolyT l) (hb : ∀ x, g x ≤ (l x).length) : Unary g :=
  (unary_min_length hg hl).congr fun x => by simp [min_eq_left (hb x)]

private theorem unary_clog2_bound {α} [Enc α] {g h : α → ℕ} (hg : PolyT g) (hh : PolyT h)
    (hb : ∀ x, g x ≤ Nat.clog 2 (h x)) : Unary g := by
  apply unary_bounded hg (bits hh)
  intro x
  rw [Nat.size_eq_bits_len]
  exact (hb x).trans (by rw [clog2_size]; exact Nat.size_le_size (Nat.sub_le ..))

@[local fun_prop] theorem j_poly {α} [Enc α] {g : α → ℕ} (hg : PolyT g) :
    PolyT (fun x => j (g x)) := by
  have eq (n : ℕ) : j n = (Nat.clog 2 (64 * (n+1)) + 1) / 2 := Nat.clog_pow_left 2 2 _
  simp only [eq]; fun_prop

@[local fun_prop] theorem J_poly {α} [Enc α] {g : α → ℕ} (hg : PolyT g) :
    PolyT (fun x => J (g x)) := by
  apply pow_unary (b := fun _ => 2) (const 2)
  apply unary_clog2_bound (j_poly hg) (h := fun x => 64 * (g x+1)) (by fun_prop)
  intro x; exact Nat.clog_anti_left (by decide) (by decide : 2 ≤ 4)

@[local fun_prop] theorem n0_poly {α} [Enc α] {g : α → ℕ} (hg : PolyT g) :
    PolyT (fun x => n0 (g x)) := by unfold n0 k; fun_prop

@[local fun_prop] theorem mu_poly {α} [Enc α] {g : α → ℕ} (hg : PolyT g) :
    PolyT (fun x => μ (g x)) := by unfold μ; fun_prop

@[local fun_prop] theorem L1_poly {α} [Enc α] {g : α → ℕ} (hg : PolyT g) :
    PolyT (fun x => L1 (g x)) := by
  apply pow_unary (b := fun _ => 2) (const 2)
  apply unary_clog2_bound (g := fun x => μ (g x) / 2) (by fun_prop) (h := fun x => 2 * n0 (g x)) (by fun_prop)
  intro x; exact Nat.div_le_self ..

@[local fun_prop] theorem L2_poly {α} [Enc α] {g : α → ℕ} (hg : PolyT g) :
    PolyT (fun x => L2 (g x)) := by
  apply pow_unary (b := fun _ => 2) (const 2)
  apply unary_clog2_bound (g := fun x => (μ (g x)+1) / 2) (by fun_prop) (h := fun x => 2 * n0 (g x)) (by fun_prop)
  intro x; change (μ (g x)+1)/2 ≤ μ (g x); omega

@[local fun_prop] theorem vertexCount_poly {α} [Enc α] {g : α → ℕ} (hg : PolyT g) :
    PolyT (fun x => vertexCount (g x)) := by unfold vertexCount; fun_prop


end DetDLP.w4_M5Evaluator
