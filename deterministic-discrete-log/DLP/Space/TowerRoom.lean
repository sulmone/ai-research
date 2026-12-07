/-
Includes an adaptation of the final tower-size estimate from CountedRecursion/TotalRoom.lean.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CountedRecursion.Main
public import Mathlib.Tactic

@[expose] public section

namespace DLP.Space

open ExplicitCost Levels.Gen Printed QueryMachines Finset

private theorem add_le_pow_succ {X a b n : ℕ} (hX : 2 ≤ X)
    (ha : a ≤ X ^ n) (hb : b ≤ X ^ n) : a + b ≤ X ^ (n + 1) := by
  rw [pow_succ]
  have h := Nat.mul_le_mul_left (X ^ n) hX
  omega

private theorem label_step {ρ : ℝ} {c x₀ l L B j : ℕ} (hN : Numbers ρ c x₀ L B)
    (hj : j < l) :
    K x₀ j ^ 3 * lamAt ρ c x₀ l L B j ≤ K x₀ (j + 1) ^ 3 * lamAt ρ c x₀ l L B (j + 1) := by
  let Λ := lamAt ρ c x₀ l L B (j + 1)
  have hΛ : 1 ≤ Λ := one_le_lamAt hN (by omega)
  have hvol := (chainLabel ρ c x₀ l L B j hN hj).2.2.2
  change (K x₀ j : ℝ) ^ 2 * lamAt ρ c x₀ l L B j ≤
    (ρ + 3 * zeta j) * ((g x₀ j : ℝ) ^ 4 * Λ) +
      (c : ℝ) / 4 * (g x₀ j : ℝ) ^ 4 * Real.logb 2 (2 * Λ) +
      (K x₀ j : ℝ) ^ 2 at hvol
  have hG : (0 : ℝ) ≤ (g x₀ j : ℝ) ^ 4 * Λ := by positivity
  have hcoef : ρ + 3 * zeta j ≤ 2 := by linarith [hN.rho_lt, (zeta_bounds j).2]
  have h1 := mul_le_mul_of_nonneg_right hcoef hG
  have h2 := mul_le_mul_of_nonneg_left (GeneralPieces.DefGenPieces.logb_le hΛ)
    (show 0 ≤ (c : ℝ) / 4 * (g x₀ j : ℝ) ^ 4 by positivity)
  have h3nat : K x₀ j ^ 2 ≤ g x₀ j ^ 4 * Λ :=
    (Nat.pow_le_pow_left (ExplicitCost.K_le_g x₀ j) 2).trans
      ((Nat.pow_le_pow_right (g_pos x₀ j) (by decide : 2 ≤ 4)).trans
        (Nat.le_mul_of_pos_right _ hΛ))
  have h3 : (K x₀ j : ℝ) ^ 2 ≤ (g x₀ j : ℝ) ^ 4 * Λ := by exact_mod_cast h3nat
  have h4 := mul_le_mul_of_nonneg_right
    (show (c : ℝ) / 4 + 3 ≤ c + 5 by linarith [Nat.cast_nonneg (α := ℝ) c]) hG
  have hv : K x₀ j ^ 2 * lamAt ρ c x₀ l L B j ≤ (c + 5) * (g x₀ j ^ 4 * Λ) := by
    exact_mod_cast (show (K x₀ j : ℝ) ^ 2 * lamAt ρ c x₀ l L B j ≤
      ((c : ℝ) + 5) * ((g x₀ j : ℝ) ^ 4 * Λ) by linarith)
  have hscale : K x₀ j * (c + 5) ≤ K x₀ (j + 1) := by
    rw [mul_comm, K_succ_eq]
    exact (Nat.mul_le_mul hN.x₀_c (le_refl (K x₀ j))).trans
      ((two_pow_mul_K_le_g x₀ j).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  calc
    _ = K x₀ j * (K x₀ j ^ 2 * lamAt ρ c x₀ l L B j) := by ring
    _ ≤ K x₀ j * ((c + 5) * (g x₀ j ^ 4 * Λ)) := Nat.mul_le_mul_left _ hv
    _ = (K x₀ j * (c + 5)) * (K x₀ (j + 1) ^ 2 * Λ) := by rw [K_succ_sq, mul_assoc]
    _ ≤ K x₀ (j + 1) * (K x₀ (j + 1) ^ 2 * Λ) := Nat.mul_le_mul_right _ hscale
    _ = _ := by ring

private theorem root_base_ge {ρ : ℝ} {c x₀ l L B : ℕ} (hN : Numbers ρ c x₀ L B) :
    l + 3 ≤ K x₀ l * (L + B) := by
  have hl := (Nat.lt_two_pow_self (n := l)).trans_le
    ((Nat.pow_le_pow_left (by omega : 2 ≤ c + 5) l).trans
      (chainLevels c x₀ l 0 hN.x₀_ge hN.x₀_c (Nat.zero_le l)).2)
  have hK := (Nat.pow_le_pow_right (by decide : 0 < 2) (by have := hN.x₀_ge; omega : 2 ≤ x₀)).trans
    (two_pow_le_K x₀ l)
  have hx := Nat.mul_le_mul_left (K x₀ l)
    (by have := hN.lam_pos; have := hN.B_pos; omega : 2 ≤ L + B)
  omega

theorem labelAt_le_root {ρ : ℝ} {c x₀ l L B j : ℕ} (hN : Numbers ρ c x₀ L B)
    (hj : j ≤ l) : lamAt ρ c x₀ l L B j ≤ (K x₀ l * (L + B)) ^ 4 := by
  let X := K x₀ l * (L + B)
  have hL : L ≤ X := (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (K_pos x₀ l))
  have hK : K x₀ l ≤ X := Nat.le_mul_of_pos_right _ (by have := hN.lam_pos; omega)
  have hchain (n k : ℕ) (hk : k + n = l) :
      K x₀ k ^ 3 * lamAt ρ c x₀ l L B k ≤ K x₀ l ^ 3 * L := by
    induction n generalizing k with
    | zero =>
      obtain rfl : k = l := by omega
      rw [lamAt_self]
    | succ n ih =>
      exact (label_step hN (by omega)).trans (ih (k + 1) (by omega))
  calc
    _ ≤ K x₀ j ^ 3 * lamAt ρ c x₀ l L B j := Nat.le_mul_of_pos_left _ (Nat.pow_pos (K_pos x₀ j))
    _ ≤ K x₀ l ^ 3 * L := hchain (l - j) j (by omega)
    _ ≤ X ^ 3 * X := Nat.mul_le_mul (Nat.pow_le_pow_left hK 3) hL
    _ = _ := (pow_succ X 3).symm

theorem lamMax_le_root {ρ : ℝ} {c x₀ l L B : ℕ} (hN : Numbers ρ c x₀ L B) :
    lamMax ρ c x₀ l L B ≤ (K x₀ l * (L + B)) ^ 4 := by
  apply Finset.sup_le
  intro j hj
  exact labelAt_le_root hN (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj)

private theorem bits_step {ρ : ℝ} {c x₀ l L B j : ℕ}
    (hN : Numbers ρ c x₀ L B) (hj : j < l) :
    bitsAt ρ c x₀ l L B j ≤
      g x₀ j ^ 3 * bitsAt ρ c x₀ l L B (j + 1) + (K x₀ l * (L + B)) ^ (5 * c + 11) := by
  let X := K x₀ l * (L + B)
  let Λ := lamAt ρ c x₀ l L B (j + 1)
  let G := g x₀ j
  let k := K x₀ j
  have hX : 2 ≤ X := by have := root_base_ge (l := l) hN; omega
  have hG : G ≤ X := (show g x₀ j ≤ K x₀ (j + 1) by
    rw [K_succ_eq]
    exact Nat.le_self_pow (by decide : 2 ≠ 0) _).trans ((ExplicitCost.K_mono x₀ (by omega : j + 1 ≤ l)).trans
    (Nat.le_mul_of_pos_right _ (by have := hN.lam_pos; omega)))
  have hk : k ≤ X := (ExplicitCost.K_le_g x₀ j).trans hG
  have hΛ : Λ ≤ X ^ 4 := labelAt_le_root hN (by omega)
  have h2Λ : 2 * Λ ≤ X ^ 5 := by
    rw [pow_succ, mul_comm (X ^ 4) X]
    exact Nat.mul_le_mul hX hΛ
  have hd : (2 * (G * (G ^ 3 * Λ)) + (k - 1)) / k ≤ X ^ 10 := by
    apply (Nat.div_le_self _ _).trans
    apply add_le_pow_succ hX
    · calc
        2 * (G * (G ^ 3 * Λ)) = 2 * (G ^ 4 * Λ) := by ring
        _ ≤ X * (X ^ 4 * X ^ 4) :=
          Nat.mul_le_mul hX (Nat.mul_le_mul (Nat.pow_le_pow_left hG 4) hΛ)
        _ = X ^ 9 := by ring
    · exact (Nat.sub_le _ _).trans (hk.trans (Nat.le_self_pow (by decide : 9 ≠ 0) _))
  have hp : G ^ 4 * (2 * Λ) ^ c ≤ X ^ (5 * c + 10) := by
    calc
      _ ≤ X ^ 4 * (X ^ 5) ^ c := Nat.mul_le_mul
        (Nat.pow_le_pow_left hG 4) (Nat.pow_le_pow_left h2Λ c)
      _ = X ^ (4 + 5 * c) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  rw [bitsAt_of_lt ρ c x₀ L B hj, bitsOut, bitsOne]
  change (2 * (G * (G ^ 3 * Λ)) + (k - 1)) / k +
    G ^ 2 * (G * bitsAt ρ c x₀ l L B (j + 1) + G ^ 2 * (2 * Λ) ^ c) ≤ _
  have ha := add_le_pow_succ (n := 5 * c + 10) hX
    (hd.trans (Nat.pow_le_pow_right (by omega) (by omega : 10 ≤ 5 * c + 10))) hp
  rw [show 5 * c + 10 + 1 = 5 * c + 11 by omega] at ha
  calc
    _ = G ^ 3 * bitsAt ρ c x₀ l L B (j + 1) +
        ((2 * (G * (G ^ 3 * Λ)) + (k - 1)) / k + G ^ 4 * (2 * Λ) ^ c) := by ring
    _ ≤ _ := Nat.add_le_add_left ha _

theorem bitsAt_le_root {ρ : ℝ} {c x₀ l L B j : ℕ} (hN : Numbers ρ c x₀ L B)
    (hj : j ≤ l) : bitsAt ρ c x₀ l L B j ≤ (K x₀ l * (L + B)) ^ (5 * c + 16) := by
  let X := K x₀ l * (L + B)
  let A := X ^ (5 * c + 11)
  have hdepth := root_base_ge (l := l) hN
  have hX : 2 ≤ X := by omega
  have hK : K x₀ l ≤ X := Nat.le_mul_of_pos_right _ (by have := hN.lam_pos; omega)
  have hB : B ≤ X := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (K_pos x₀ l))
  have hchain (n k : ℕ) (hk : k + n = l) :
      K x₀ k ^ 3 * bitsAt ρ c x₀ l L B k ≤ K x₀ l ^ 3 * (B + n * A) := by
    induction n generalizing k with
    | zero =>
      obtain rfl : k = l := by omega
      simp [bitsAt_self]
    | succ n ih =>
      have hkl : k < l := by omega
      have hkg : K x₀ k * g x₀ k ≤ K x₀ (k + 1) := by
        rw [K_succ_eq, pow_two]
        exact Nat.mul_le_mul_right _ (ExplicitCost.K_le_g x₀ k)
      calc
        _ ≤ K x₀ k ^ 3 * (g x₀ k ^ 3 * bitsAt ρ c x₀ l L B (k + 1) + A) :=
          Nat.mul_le_mul_left _ (bits_step hN hkl)
        _ = (K x₀ k * g x₀ k) ^ 3 * bitsAt ρ c x₀ l L B (k + 1) + K x₀ k ^ 3 * A := by ring
        _ ≤ K x₀ (k + 1) ^ 3 * bitsAt ρ c x₀ l L B (k + 1) + K x₀ l ^ 3 * A :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hkg 3))
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (ExplicitCost.K_mono x₀ hkl.le) 3))
        _ ≤ K x₀ l ^ 3 * (B + n * A) + K x₀ l ^ 3 * A := Nat.add_le_add_right (ih (k + 1) (by omega)) _
        _ = _ := by ring
  have hlA : (l - j) * A ≤ X ^ (5 * c + 12) := by
    rw [show 5 * c + 12 = (5 * c + 11) + 1 by omega, pow_succ, mul_comm (l - j) A]
    exact Nat.mul_le_mul_left _ (by omega : l - j ≤ X)
  have hsum : B + (l - j) * A ≤ X ^ (5 * c + 13) :=
    add_le_pow_succ hX (hB.trans (Nat.le_self_pow (by omega) _)) hlA
  calc
    _ ≤ K x₀ j ^ 3 * bitsAt ρ c x₀ l L B j := Nat.le_mul_of_pos_left _ (Nat.pow_pos (K_pos x₀ j))
    _ ≤ K x₀ l ^ 3 * (B + (l - j) * A) := hchain (l - j) j (by omega)
    _ ≤ X ^ 3 * X ^ (5 * c + 13) := Nat.mul_le_mul (Nat.pow_le_pow_left hK 3) hsum
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- The sum of the per-level state bounds uses a uniform power of the root base. -/
theorem roomAll_le_root {ρ : ℝ} {c x₀ l L B : ℕ} (hN : Numbers ρ c x₀ L B) (C : ℕ) :
    roomAll C ρ c x₀ l L B ≤ (l + 3) * (K x₀ l * (L + B)) ^ ((5 * c + 18) * C) := by
  let X := K x₀ l * (L + B)
  let p := (5 * c + 18) * C
  have hX : 3 ≤ X := (by omega : 3 ≤ l + 3).trans (root_base_ge hN)
  have h : ∀ j ∈ range (l + 1), (baseAt ρ c x₀ l L B j) ^ C ≤ X ^ p := by
    intro j hj
    have hjl : j ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hK : K x₀ j ≤ X := (ExplicitCost.K_mono x₀ hjl).trans
      (Nat.le_mul_of_pos_right _ (by have := hN.lam_pos; omega))
    have hl := (labelAt_le_root hN hjl).trans (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ 5 * c + 16))
    have hs := add_le_pow_succ (by omega : 2 ≤ X) hl (bitsAt_le_root hN hjl)
    rw [show 5 * c + 16 + 1 = 5 * c + 17 by omega] at hs
    rw [show p = (5 * c + 18) * C by rfl, pow_mul]
    apply Nat.pow_le_pow_left
    unfold baseAt
    exact (Nat.mul_le_mul hK hs).trans_eq (by rw [← pow_succ'])
  have hsum := Finset.sum_le_card_nsmul _ _ _ h
  rw [card_range, smul_eq_mul] at hsum
  exact hsum.trans (Nat.mul_le_mul_right _ (by omega))

theorem towerSize_le_root {ρ : ℝ} {c x₀ l L B : ℕ} (hN : Numbers ρ c x₀ L B) (C : ℕ) :
    Tower.towerSize l (roomAll C ρ c x₀ l L B) (roomAll C ρ c x₀ l L B)
      (roomAll C ρ c x₀ l L B) ≤ (K x₀ l * (L + B)) ^ ((5 * c + 18) * C + 5) := by
  let X := K x₀ l * (L + B)
  let m := l + 3
  let p := (5 * c + 18) * C
  have hm : m ≤ X := root_base_ge hN
  have hX : 3 ≤ X := by omega
  have hr : roomAll C ρ c x₀ l L B ≤ m * X ^ p := roomAll_le_root hN C
  calc
    _ ≤ 5 * (m ^ 3 * X ^ p) := ExplicitCost.towerSize_le rfl (Nat.pow_pos (by omega)) hr
    _ ≤ X ^ 2 * (X ^ 3 * X ^ p) := Nat.mul_le_mul
      ((by decide : 5 ≤ 3 ^ 2).trans (Nat.pow_le_pow_left hX 2))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 3))
    _ = _ := by rw [← mul_assoc, ← pow_add, ← pow_add]; congr 1; omega

end DLP.Space
