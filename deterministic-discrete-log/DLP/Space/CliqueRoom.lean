/-
Adapted from CountedRecursion/EndCounted.lean, EndPlugged.lean, and EndSolves.lean.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
module

public import DLP.Engine
public import DLP.Space.TowerRoom
public import DLP.Space.PieceOracle
import PiecesCounted.Basic

@[expose] public section

namespace DLP.Space

open DLP.Engine ExplicitCost Levels.Gen Printed QueryMachines
open Groundwork Groundwork.Prog Eight.SecNetworks

/-- Explicit workspace for the tower and substitution of the pieces evaluator. -/
noncomputable def cliqueRoom (C p : ℕ) (ρ : ℝ) (c x₀ l L B : ℕ) : ℕ :=
  let R := roomAll C ρ c x₀ l L B
  Tower.towerSize l R R R + (2 * lamMax ρ c x₀ l L B) ^ p +
    (K x₀ l + 2 * K x₀ l * L + B + 3) + 4

theorem cliqueRoom_le_root {ρ : ℝ} {c x₀ l L B : ℕ} (hN : Numbers ρ c x₀ L B)
    (C p : ℕ) :
    cliqueRoom C p ρ c x₀ l L B ≤
      (K x₀ l * (L + B)) ^ (max ((5 * c + 18) * C + 5) (max (5 * p) 3) + 2) := by
  let X := K x₀ l * (L + B)
  let u := (5 * c + 18) * C + 5
  let j := max u (max (5 * p) 3)
  have hX : 8 ≤ X := by exact_mod_cast (base_ge hN.x₀_ge l hN.lam_pos hN.B_pos)
  have hk : K x₀ l ≤ X := Nat.le_mul_of_pos_right _ (by have := hN.lam_pos; omega)
  have hkl : K x₀ l * L ≤ X := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hB : B ≤ X := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (ExplicitCost.K_pos x₀ l))
  have hq : K x₀ l + 2 * K x₀ l * L + B + 3 + 4 ≤ X ^ 3 := by
    have h := Nat.mul_le_mul_right X ((by decide : 5 ≤ 8 ^ 2).trans (Nat.pow_le_pow_left hX 2))
    rw [← pow_succ] at h
    change 5 * X ≤ X ^ 3 at h
    rw [Nat.mul_assoc]
    omega
  have hΛ : 2 * lamMax ρ c x₀ l L B ≤ X ^ 5 := by
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega) (lamMax_le_root hN)
  have hp : (2 * lamMax ρ c x₀ l L B) ^ p ≤ X ^ (5 * p) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hΛ p
  have h1 := (towerSize_le_root hN C).trans (Nat.pow_le_pow_right (by omega : 0 < X) (le_max_left _ _ : u ≤ j))
  have h2 := hp.trans (Nat.pow_le_pow_right (by omega : 0 < X)
    ((le_max_left _ _ : 5 * p ≤ max (5 * p) 3).trans (le_max_right _ _ : max (5 * p) 3 ≤ j)))
  have h3 := hq.trans (Nat.pow_le_pow_right (by omega : 0 < X)
    ((le_max_right _ _ : 3 ≤ max (5 * p) 3).trans (le_max_right _ _ : max (5 * p) 3 ≤ j)))
  have h4 := Nat.mul_le_mul_left (X ^ j) ((by decide : 3 ≤ 8 ^ 2).trans (Nat.pow_le_pow_left hX 2))
  rw [← pow_add] at h4
  change _ ≤ X ^ j at h1 h2 h3
  refine le_trans ?_ h4
  dsimp only [cliqueRoom]
  omega

/-- The upstream tower run, with its actual state bound and the printed time bound. -/
theorem recursionCountedIn (c : ℕ) :
    ∃ C C₀ : ℕ, ∀ (ρ : ℝ) (x₀ : ℕ) (D : PiecesCounted.Data) (_hS : Setting ρ c x₀ D)
      (l L B : ℕ) (W : ℕ → List Bool → ℤ), 1 ≤ L → 1 ≤ B →
      (∀ w < K x₀ l, ∀ z ∈ words ((K x₀ l - 1) * L), |W w z| < 2 ^ B) →
      ∃ T : ℕ, (recursion c x₀).Within
        (Sum.elim (answersOf (K x₀ l) L W) (piecesUpTo D (lamMax ρ c x₀ l L B)))
        (upPrices c 1) (top l L B) T
        (Tower.towerSize l (roomAll C ρ c x₀ l L B) (roomAll C ρ c x₀ l L B)
          (roomAll C ρ c x₀ l L B))
        (.inl (clique (K x₀ l) L fun w => W w.val).value) ∧
        (T : ℝ) ≤ timeBound ρ x₀ C₀ l L B := by
  obtain ⟨C, hC⟩ := recursionMeets c
  obtain ⟨C₀, hC₀⟩ := totalCount c C
  refine ⟨C, C₀, fun ρ x₀ D hS l L B W hL hB hW => ?_⟩
  have run : (recursion c x₀).Within
      (Sum.elim (answersOf (K x₀ l) L W) (piecesUpTo D (lamMax ρ c x₀ l L B)))
      (upPrices c 1) (top l L B)
      (Tower.cost (solverCost C ρ c x₀ l L B) (entryCost C ρ c x₀ l L B) (cLev (top l L B)) 1)
      (Tower.towerSize (cLev (top l L B)) (roomAll C ρ c x₀ l L B) (roomAll C ρ c x₀ l L B)
        (roomAll C ρ c x₀ l L B))
      (.inl (clique (K x₀ (cLev (top l L B))) (cLam (top l L B))
        fun w => readTables (answersOf (K x₀ l) L W) w.val).value) :=
    Tower.towerRuns Ctx TableQuery PieceQuery Ans (spec D c x₀ (InBounds ρ c x₀ l L B))
      _ _ _ _ _ _ _ _ _ (hC ρ x₀ D hS l L B hL hB) (top l L B) (answersOf (K x₀ l) L W)
      ⟨top_inBounds ρ c x₀ l L B, top_fits x₀ l hL hB hW⟩ 1
  rw [cLev_top, cLam_top, clique_readTables] at run
  exact ⟨_, run, hC₀ ρ x₀ l L B hS.is.rho_ge hS.is.rho_lt hS.is.c_pos hS.x₀_ge hS.x₀_c hL hB⟩

/-- An evaluator in the ETH contract with polynomial room gives the exact M9 interface. -/
theorem cliqueSolver_of_piecesIn {c x₀ p : ℕ} {D : PiecesCounted.Data}
    {Alg : Stepped PieceQuery Ans} (hS : Setting rho c x₀ D)
    (hAlg : Nonempty (IsPolyT Alg)) (hEval : ComputesIn Alg D c fun lam => (2 * lam) ^ p) :
    ∃ C₀ room, CliqueSolver (cliqueMachine c x₀ Alg) x₀ C₀ room ∧
      PolynomialCliqueRoom x₀ room := by
  obtain ⟨C, C₀, hC₀⟩ := recursionCountedIn c
  refine ⟨C₀ + 1, cliqueRoom C p rho c x₀, ⟨hS.x₀_ge,
    (recursionWithPoly c x₀ Alg hAlg).2, ?_⟩, ?_⟩
  · intro l L B hL hB W hW
    obtain ⟨T, run, hT⟩ := hC₀ rho x₀ D hS l L B W hL hB hW
    let R := roomAll C rho c x₀ l L B
    let S := Tower.towerSize l R R R
    let O := answersOf (K x₀ l) L W
    let out : Ans := .inl (clique (K x₀ l) L fun w => W w.val).value
    have run3 : (recursion c x₀).Within
        (Sum.elim O fun q => if q.1.length ≤ lamMax rho c x₀ l L B then D.oracle q else none)
        (Sum.elim (fun _ => 1 + 2) (PiecesCounted.price c)) (top l L B) (3 * T) S out := by
      refine pricesScale _ _ _ _ _ _ (upPrices c 1) _ _ T S 3 _ (by decide) ?_ run
      rintro (q | q)
      · exact le_rfl
      · exact Nat.le_mul_of_pos_left _ (by decide)
    have hmono : Monotone (fun lam : ℕ => (2 * lam) ^ p) :=
      fun _ _ h => Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _
    have fin := oracleFromAlgorithmIn TableQuery Ctx Ans (recursion c x₀) Alg D c
      _ hmono hEval O (fun _ => 1) (top l L B) (3 * T) S (lamMax rho c x₀ l L B)
      (K x₀ l + 2 * K x₀ l * L + B + 3) out (fun _ _ h => size_tableQuery hW h) run3
    obtain ⟨own, queries, hr, ht⟩ := fin
    have r1 : (readAs Sum.inl (recursionWith c x₀ Alg)).Within
        (tables (K x₀ l) L W) QueryMachine.unitCost (top l L B) (3 * T)
        (cliqueRoom C p rho c x₀ l L B) out :=
      ⟨own, queries, readAsRuns _ _ _ _ _ Sum.inl _ O (tables (K x₀ l) L W) _ own _
        queries _ (fun _ => rfl) hr, ht⟩
    have r2 : (cliqueMachine c x₀ Alg).Within (tables (K x₀ l) L W) QueryMachine.unitCost
        (unary l, unary L, unary B) (3 * T) (cliqueRoom C p rho c x₀ l L B)
        (clique (K x₀ l) L fun w => W w.val).value :=
      mapOut_within (g := asInt)
        (mapIn_within (g := fun h : Head => ((h, none) : Ctx)) (a := (unary l, unary L, unary B)) r1)
    refine r2.mono (Nat.le_floor ?_) le_rfl
    change ((3 * T : ℕ) : ℝ) ≤ timeBound rho x₀ (C₀ + 1) l L B
    push_cast
    exact (mul_le_mul_of_nonneg_left hT (by norm_num)).trans
      (three_timeBound_le rho hS.x₀_ge l hL hB C₀)
  · refine ⟨max ((5 * c + 18) * C + 5) (max (5 * p) 3) + 2, fun l L B hL hB => ?_⟩
    exact cliqueRoom_le_root ⟨hS.is.rho_ge, hS.is.rho_lt, hS.is.c_pos, hS.x₀_ge, hS.x₀_c, hL, hB⟩ C p

/-- The remaining Appendix B obligation after the recursion and trimming proofs. -/
def PolynomialHalfPieces : Prop :=
  ∃ (c p : ℕ) (D : PiecesCounted.Data) (Alg : Stepped PieceQuery Ans),
    D.Is rho c ∧ Nonempty (IsPolyT Alg) ∧ ComputesIn Alg D c (fun lam => (2 * lam) ^ p)

/-- The exact M9 existential conclusion, conditional on a polynomial-room pieces evaluator. -/
theorem exists_poly_room_cliqueSolver_of_pieces (h : PolynomialHalfPieces) :
    ∃ x₀ C₀ M room, CliqueSolver M x₀ C₀ room ∧ PolynomialCliqueRoom x₀ room := by
  obtain ⟨c, p, D, Alg, hD, hAlg, hEval⟩ := h
  let x₀ := max 18 (c + 2 + 5)
  have hx : 18 ≤ x₀ := le_max_left _ _
  have hc : c + 2 + 5 ≤ 2 ^ x₀ :=
    (le_max_right _ _).trans (Nat.lt_two_pow_self (n := x₀)).le
  have ht := (PiecesCounted.trimmed_is hD).grow le_rfl hD.rho_lt (Nat.le_add_right c 2)
  have hS : Setting rho (c + 2) x₀ (PiecesCounted.trimmed D) :=
    ⟨ht, fun lam tr i => by rw [PiecesCounted.trimmed_cap]; exact min_le_right _ _, hx, hc⟩
  have hEval' : ComputesIn (PiecesCounted.assumeAlg Alg) (PiecesCounted.trimmed D) (c + 2)
      (fun lam => (2 * lam) ^ (max (2 * (c + 2) + c + 2) p + 6)) :=
    assumeComputesIn hD hEval
  obtain ⟨C₀, room, hM, hroom⟩ :=
    cliqueSolver_of_piecesIn hS (PiecesCounted.assumeAlg_polyT hAlg) hEval'
  exact ⟨x₀, C₀, _, room, hM, hroom⟩

end DLP.Space
