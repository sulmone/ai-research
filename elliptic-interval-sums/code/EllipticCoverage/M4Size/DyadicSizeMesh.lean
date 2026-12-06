-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 Diana's overnight Lean jobs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: overnight-brain, job ec-cov-m4-size-mesh-ds

Milestone 4, Wave 4C-1: the dyadic size/mesh / bad-fraction theorem.
-/
import Mathlib
import EllipticCoverage.M4Size.BurgessSizeVariance
import EllipticCoverage.M4Bucket.ScaledBucket
import EllipticCoverage.M4Core.CurveModel
import EllipticCoverage.M4Core.Asymptotics
import EllipticCoverage.M3Final.SizeChebyshevClose
import EllipticCoverage.M3DensityAssembly.DyadicBlockSum
import EllipticCoverage.M3DensityAssembly.NaturalPrimeDensity

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace EllipticCoverage.M4Size

open Filter Finset
open scoped BigOperators Topology
open EllipticCoverage.M4Core

/-! ## The bad-prime set of the size theorem -/

/-- The exceptional set `Bad` of the Milestone-4 size theorem: primes that are not
good, or good primes for which some admissible dilation `u` and exponent `m`
produce an interval-point count at `Xp = floor (p^(1/m))` deviating from the
trivial main term by more than `C_size * Xp / (log p)^2`. -/
noncomputable def sizeBadSet (A B : ℤ) (K L C_size : ℝ) : Set ℕ :=
  {p | ¬ IsGoodPrime A B p ∨
    ∃ (hp : Fact p.Prime) (m u : ℕ),
      2 ≤ m ∧ (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) ∧
      1 ≤ u ∧ (u : ℝ) ≤ (Real.log (p : ℝ)) ^ L ∧
      C_size * (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) / (Real.log (p : ℝ)) ^ 2 <
        |((dilatedIntervalPoints A B p u (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))).card : ℝ) -
          (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ)|}

lemma mem_sizeBadSet {A B : ℤ} {K L C_size : ℝ} {p : ℕ} :
    p ∈ sizeBadSet A B K L C_size ↔
      (¬ IsGoodPrime A B p ∨
        ∃ (hp : Fact p.Prime) (m u : ℕ),
          2 ≤ m ∧ (m : ℝ) ≤ K * Real.log (Real.log (p : ℝ)) ∧
          1 ≤ u ∧ (u : ℝ) ≤ (Real.log (p : ℝ)) ^ L ∧
          C_size * (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) / (Real.log (p : ℝ)) ^ 2 <
            |((dilatedIntervalPoints A B p u (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))))).card : ℝ) -
              (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ)|) := Iff.rfl

/-- The bad set is antitone in the size constant `C_size`: a larger constant
makes the deviation threshold larger, so fewer primes are bad. -/
lemma sizeBadSet_antitone {A B : ℤ} {K L : ℝ} {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) :
    sizeBadSet A B K L c₂ ⊆ sizeBadSet A B K L c₁ := by
  intro p hp
  rw [mem_sizeBadSet] at hp ⊢
  rcases hp with hgood | hbad
  · exact Or.inl hgood
  · right
    obtain ⟨hpp, m, u, hm, hK, hu, hL, hdev⟩ := hbad
    refine ⟨hpp, m, u, hm, hK, hu, hL, ?_⟩
    have hX : (0 : ℝ) ≤ (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) := by positivity
    have hlog : (0 : ℝ) ≤ (Real.log (p : ℝ)) ^ 2 := sq_nonneg _
    have : c₁ * (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) / (Real.log (p : ℝ)) ^ 2
        ≤ c₂ * (Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) : ℝ) / (Real.log (p : ℝ)) ^ 2 := by
      gcongr
    linarith


/-! ## Relating the cumulative block counts to the dyadic blocks -/

open EllipticCoverage.M3DensityAssembly EllipticCoverage.M3Final

/-- The count of bad primes up to `N` equals the count of primes up to `N` that
lie in the exceptional set `E`. -/
lemma badUpTo_compl_eq_card_primesInUpTo (E : Set ℕ) (N : ℕ) :
    EllipticCoverage.M3DensityAssembly.badUpTo Eᶜ N =
      (EllipticCoverage.M3DensityAssembly.primesInUpTo E N).card := by
  classical
  rw [EllipticCoverage.M3DensityAssembly.badUpTo_eq_card_sdiff]
  congr 1
  ext p
  simp only [Finset.mem_sdiff, EllipticCoverage.M3DensityAssembly.mem_primeUpTo,
    EllipticCoverage.M3DensityAssembly.mem_primesInUpTo, Set.mem_compl_iff]
  tauto

/-- Primes in `E` up to `2^k` are a subset of those up to `2^(k+1)`. -/
lemma primesInUpTo_pow_le (E : Set ℕ) (k : ℕ) :
    EllipticCoverage.M3DensityAssembly.primesInUpTo E (2 ^ k) ⊆
      EllipticCoverage.M3DensityAssembly.primesInUpTo E (2 ^ (k + 1)) := by
  intro p hp
  rw [EllipticCoverage.M3DensityAssembly.mem_primesInUpTo] at hp ⊢
  obtain ⟨hpIcc, hpp, hpE⟩ := hp
  refine ⟨?_, hpp, hpE⟩
  rw [Finset.mem_Icc] at hpIcc ⊢
  exact ⟨hpIcc.1, le_trans hpIcc.2 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩

/-- The bad block count is the cardinality of the increment of the primes of `E`. -/
lemma blockBadCount_eq_card_sdiff (E : Set ℕ) (k : ℕ) :
    EllipticCoverage.M3DensityAssembly.blockBadCount E k =
      ((EllipticCoverage.M3DensityAssembly.primesInUpTo E (2 ^ (k + 1))) \
        (EllipticCoverage.M3DensityAssembly.primesInUpTo E (2 ^ k))).card := by
  rw [EllipticCoverage.M3DensityAssembly.blockBadCount,
    badUpTo_compl_eq_card_primesInUpTo, badUpTo_compl_eq_card_primesInUpTo,
    ← Finset.card_sdiff_of_subset (primesInUpTo_pow_le E k)]

/-- For `k ≥ 1` the primes in `(2^k, 2^(k+1)]` are exactly the dyadic block at `2^k`. -/
lemma Ioc_filter_prime_eq_dyadicBlock (k : ℕ) (hk : 1 ≤ k) :
    (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime =
      EllipticCoverage.M3Final.dyadicBlock (2 ^ k) := by
  ext p
  rw [Finset.mem_filter, Finset.mem_Ioc, EllipticCoverage.M3Final.mem_dyadicBlock]
  have hk2 : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
  constructor
  · rintro ⟨⟨h1, h2⟩, hpp⟩
    refine ⟨le_of_lt h1, ?_, hpp, ?_⟩
    · have h2' : p ≤ 2 ^ k * 2 := by rwa [pow_succ] at h2
      rw [Nat.mul_comm]
      rcases lt_or_eq_of_le h2' with h | h
      · exact h
      · exfalso
        have hp2' : Nat.Prime (2 ^ (k + 1)) := by
          rw [pow_succ]; rw [← h]; exact hpp
        exact Nat.Prime.not_prime_pow (by omega) hp2'
    · intro hp2; subst hp2; omega
  · rintro ⟨h1, h2, hpp, hp2⟩
    have hlt : 2 ^ k < p := by
      rcases lt_or_eq_of_le h1 with h | h
      · exact h
      · exfalso
        have hpk : Nat.Prime (2 ^ k) := by rw [h]; exact hpp
        have hk1 : k = 1 := Nat.Prime.eq_one_of_pow hpk
        subst hk1
        exact hp2 (by simpa using h.symm)
    refine ⟨⟨hlt, ?_⟩, hpp⟩
    rw [pow_succ, Nat.mul_comm]
    exact le_of_lt h2

/-- Primes in `[1, 2^k]` form a subset of those in `[1, 2^(k+1)]`. -/
lemma primeUpTo_pow_le (k : ℕ) :
    EllipticCoverage.M3DensityAssembly.primeUpTo (2 ^ k) ⊆
      EllipticCoverage.M3DensityAssembly.primeUpTo (2 ^ (k + 1)) := by
  intro p hp
  rw [EllipticCoverage.M3DensityAssembly.mem_primeUpTo] at hp ⊢
  obtain ⟨hpIcc, hpp⟩ := hp
  refine ⟨?_, hpp⟩
  rw [Finset.mem_Icc] at hpIcc ⊢
  exact ⟨hpIcc.1, le_trans hpIcc.2 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩

/-- For `k ≥ 1`, `blockPrimeCount k` is the cardinality of the dyadic block. -/
lemma blockPrimeCount_eq_dyadicBlock_card (k : ℕ) (hk : 1 ≤ k) :
    EllipticCoverage.M3DensityAssembly.blockPrimeCount k =
      (EllipticCoverage.M3Final.dyadicBlock (2 ^ k)).card := by
  rw [EllipticCoverage.M3DensityAssembly.blockPrimeCount,
    ← Finset.card_sdiff_of_subset (primeUpTo_pow_le k)]
  congr 1
  rw [← Ioc_filter_prime_eq_dyadicBlock k hk]
  ext p
  rw [Finset.mem_sdiff, EllipticCoverage.M3DensityAssembly.mem_primeUpTo,
    EllipticCoverage.M3DensityAssembly.mem_primeUpTo, Finset.mem_Icc, Finset.mem_Icc,
    Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨h1, hN⟩, hpp⟩, hnot⟩
    refine ⟨⟨?_, ?_⟩, hpp⟩
    · by_contra hle
      push Not at hle
      exact hnot ⟨⟨h1, hle⟩, hpp⟩
    · omega
  · rintro ⟨⟨h1, hN⟩, hpp⟩
    refine ⟨⟨⟨by omega, ?_⟩, hpp⟩, ?_⟩
    · omega
    · rintro ⟨⟨h1', hN'⟩, _⟩
      omega

/-- The set of bad primes of the dyadic block, as a finset. -/
noncomputable def dyadicBadFinset (E : Set ℕ) (k : ℕ) : Finset ℕ := by
  classical
  exact (EllipticCoverage.M3Final.dyadicBlock (2 ^ k)).filter (fun p => p ∈ E)

/-- The bad block count is bounded by the count of bad primes in the corresponding
dyadic block. -/
lemma blockBadCount_le_dyadicBadFinset (E : Set ℕ) (k : ℕ) (hk : 1 ≤ k) :
    EllipticCoverage.M3DensityAssembly.blockBadCount E k ≤ (dyadicBadFinset E k).card := by
  classical
  rw [blockBadCount_eq_card_sdiff]
  refine Finset.card_le_card ?_
  intro p hp
  rw [Finset.mem_sdiff, EllipticCoverage.M3DensityAssembly.mem_primesInUpTo,
    EllipticCoverage.M3DensityAssembly.mem_primesInUpTo, Finset.mem_Icc,
    Finset.mem_Icc] at hp
  obtain ⟨⟨hpIcc, hpp, hpE⟩, hpnot⟩ := hp
  have hp1 : 1 ≤ p := hpIcc.1
  have hpN : p ≤ 2 ^ (k + 1) := hpIcc.2
  have hgt : 2 ^ k < p := by
    by_contra hle
    push Not at hle
    exact hpnot ⟨⟨hp1, hle⟩, hpp, hpE⟩
  rw [dyadicBadFinset, Finset.mem_filter, EllipticCoverage.M3Final.mem_dyadicBlock]
  refine ⟨⟨le_of_lt hgt, ?_, hpp, ?_⟩, hpE⟩
  · rw [pow_succ] at hpN
    rw [Nat.mul_comm]
    rcases lt_or_eq_of_le hpN with h | h
    · exact h
    · exfalso
      have hp2' : Nat.Prime (2 ^ (k + 1)) := by
        rw [pow_succ]; rw [← h]; exact hpp
      exact Nat.Prime.not_prime_pow (by omega) hp2'
  · intro h2
    subst h2
    have hk2 : 2 ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
    omega

/-! ## Lipschitz regularity of the interval error -/

/-- For a prime `p` and fixed `x`, the equation `y^2 = curvePoly a b x` has at most
two solutions `y : ZMod p`; hence every fiber contributes at most `2` points. -/
lemma curvePointCount_le_two (p : ℕ) [Fact p.Prime] (a b : ℤ) (x : ℤ) :
    EllipticCoverage.M2SizeVarianceModel.curvePointCount p a b x ≤ 2 := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [EllipticCoverage.M2SizeVarianceModel.curvePointCount, Set.toFinset_ofPred]
  by_cases hne :
      (Finset.univ.filter
        (fun y : ZMod p =>
          y ^ 2 = (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x : ZMod p))) = ∅
  · rw [hne]; simp
  · obtain ⟨y0, hy0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hy0' : y0 ^ 2 = (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x : ZMod p) :=
      (Finset.mem_filter.mp hy0).2
    have hsub :
        (Finset.univ.filter
          (fun y : ZMod p =>
            y ^ 2 = (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x : ZMod p)))
          ⊆ ({y0, -y0} : Finset (ZMod p)) := by
      intro y hy
      have hy' : y ^ 2 = (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x : ZMod p) :=
        (Finset.mem_filter.mp hy).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h : (y - y0) * (y + y0) = 0 := by
        have e : (y - y0) * (y + y0) = y ^ 2 - y0 ^ 2 := by ring
        rw [e, hy', hy0']; ring
      rcases mul_eq_zero.mp h with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    calc
      (Finset.univ.filter
        (fun y : ZMod p =>
          y ^ 2 = (EllipticCoverage.M2SizeVarianceModel.curvePoly a b x : ZMod p))).card
          ≤ ({y0, -y0} : Finset (ZMod p)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

/-- One-step recursion for the interval point count. -/
lemma intervalPointCount_succ (p : ℕ) [Fact p.Prime] (a b : ℤ) (X : ℕ) :
    EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (X + 1)
      = EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b X +
        EllipticCoverage.M2SizeVarianceModel.curvePointCount p a b ((X : ℤ) + 1) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold EllipticCoverage.M2SizeVarianceModel.intervalPointCount
  rw [show ((X + 1 : ℕ) : ℤ) = (X : ℤ) + 1 by push_cast; ring]
  have hmem : ((X : ℤ) + 1) ∉ Finset.Icc (1 : ℤ) (X : ℤ) := by
    rw [Finset.mem_Icc]; omega
  rw [← insert_Icc_right_eq_Icc_add_one (a := (1 : ℤ)) (b := (X : ℤ)) (by omega),
    Finset.sum_insert hmem, add_comm]

/-- The interval error `card - X` changes by at most `1` per unit step, hence is
`1`-Lipschitz. -/
lemma intervalPointCount_error_lipschitz (p : ℕ) [Fact p.Prime] (a b : ℤ)
    {Y Y' : ℕ} (h : Y ≤ Y') :
    |((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y' : ℤ) - (Y' : ℤ)) -
      ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℤ) - (Y : ℤ))| ≤
      (Y' : ℤ) - (Y : ℤ) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have key : ∀ d Y : ℕ,
      |((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
          ((Y + d : ℕ) : ℤ)) -
        ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℤ) - (Y : ℤ))| ≤
        (d : ℤ) := by
    intro d
    induction d with
    | zero => intro Y; simp
    | succ d ih =>
      intro Y
      have hstep :
          |((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d + 1) : ℤ) -
              ((Y + d + 1 : ℕ) : ℤ)) -
            ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
              ((Y + d : ℕ) : ℤ))| ≤ 1 := by
        have hsucc :
            EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d + 1)
              = EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) +
                EllipticCoverage.M2SizeVarianceModel.curvePointCount p a b
                  (((Y + d : ℕ) : ℤ) + 1) := by
          rw [show Y + d + 1 = (Y + d) + 1 by omega, intervalPointCount_succ]
        rw [hsucc]
        set c : ℕ := EllipticCoverage.M2SizeVarianceModel.curvePointCount p a b
          (((Y + d : ℕ) : ℤ) + 1) with hc
        have hc1 : (c : ℤ) ≤ 2 := by
          rw [hc]; exact_mod_cast curvePointCount_le_two p a b _
        have hc0 : (0 : ℤ) ≤ (c : ℤ) := by positivity
        have hArith :
            ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) + c : ℕ) : ℤ) -
                ((Y + d + 1 : ℕ) : ℤ) -
              ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
                ((Y + d : ℕ) : ℤ)) = (c : ℤ) - 1 := by
          push_cast; ring
        rw [hArith, abs_le]
        constructor <;> linarith
      have hprev := ih Y
      rw [show Y + (d + 1) = Y + d + 1 by omega]
      have harg :
          ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d + 1) : ℤ) -
              ((Y + d + 1 : ℕ) : ℤ)) -
            ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℤ) - (Y : ℤ))
          = (((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d + 1) : ℤ) -
                ((Y + d + 1 : ℕ) : ℤ)) -
              ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
                ((Y + d : ℕ) : ℤ))) +
            (((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
                ((Y + d : ℕ) : ℤ)) -
              ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℤ) - (Y : ℤ))) :=
        by ring
      calc
        |((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d + 1) : ℤ) -
              ((Y + d + 1 : ℕ) : ℤ)) -
            ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℤ) - (Y : ℤ))|
            = |(((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d + 1) : ℤ) -
                  ((Y + d + 1 : ℕ) : ℤ)) -
                ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
                  ((Y + d : ℕ) : ℤ))) +
              (((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
                  ((Y + d : ℕ) : ℤ)) -
                ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℤ) - (Y : ℤ)))|
              := by rw [harg]
        _ ≤ |((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d + 1) : ℤ) -
                  ((Y + d + 1 : ℕ) : ℤ)) -
                ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
                  ((Y + d : ℕ) : ℤ))| +
              |((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b (Y + d) : ℤ) -
                  ((Y + d : ℕ) : ℤ)) -
                ((EllipticCoverage.M2SizeVarianceModel.intervalPointCount p a b Y : ℤ) - (Y : ℤ))|
              := abs_add_le _ _
        _ ≤ 1 + d := add_le_add hstep hprev
        _ = ((d + 1 : ℕ) : ℤ) := by push_cast; ring
  have hYd : ((Y + d : ℕ) : ℤ) - (Y : ℤ) = (d : ℤ) := by push_cast; ring
  rw [hYd]
  exact key d Y

/-! ## Dilation bridge: the dilated interval point set is a plain interval count -/

/-- Goodness is preserved by the dilation `(A, B) ↦ (A u⁴, B u⁶)` as long as `p ∤ u`. -/
lemma isGoodPrime_dilate {A B : ℤ} {p : ℕ} (h : IsGoodPrime A B p)
    {u : ℕ} (hu : ¬ (p : ℤ) ∣ (u : ℤ)) :
    IsGoodPrime (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) p := by
  haveI : Fact p.Prime := ⟨h.1⟩
  refine ⟨h.1, h.2.1, ?_⟩
  intro hdvd
  have hdisc : (4 * (A * (u : ℤ) ^ 4) ^ 3 + 27 * (B * (u : ℤ) ^ 6) ^ 2)
      = (u : ℤ) ^ 12 * (4 * A ^ 3 + 27 * B ^ 2) := by ring
  have hcast : (((4 * (A * (u : ℤ) ^ 4) ^ 3 + 27 * (B * (u : ℤ) ^ 6) ^ 2 : ℤ)) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
  rw [hdisc] at hcast
  push_cast at hcast
  have hu0 : (u : ZMod p) ≠ 0 := by
    intro h0
    apply hu
    have hz : ((u : ℤ) : ZMod p) = 0 := by exact_mod_cast h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (u : ℤ) p).mp hz
  have hd0 : (4 * (A : ZMod p) ^ 3 + 27 * (B : ZMod p) ^ 2) ≠ 0 :=
    goodPrime_disc_ne_zero A B p h
  exact (mul_ne_zero (pow_ne_zero 12 hu0) hd0) hcast

/-- For a good prime, the dilated interval point set is exactly the interval point count
attached to the dilated coefficients. -/
lemma card_dilatedIntervalPoints_eq (A B : ℤ) (p : ℕ) [Fact p.Prime] (u Y : ℕ)
    (h : IsGoodPrime (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) p) (hY : Y < p) :
    (dilatedIntervalPoints A B p u Y).card
      = EllipticCoverage.M2SizeVarianceModel.intervalPointCount p
          (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) Y := by
  unfold dilatedIntervalPoints
  exact card_intervalPoints_eq_intervalPointCount (A * (u : ℤ) ^ 4) (B * (u : ℤ) ^ 6) p h hY

/-! ## The monotone sandwich mesh -/

/-- Mesh step for spanning `[X_minus, X_plus]`: about `X_minus / (4 (log 2P)^2)`. -/
noncomputable def meshStep (T : ℝ) (Xm : ℕ) : ℕ :=
  max 1 (Nat.floor ((Xm : ℝ) / (4 * T ^ 2)))

/-- Number of mesh points in `[X_minus, X_plus]`. -/
noncomputable def meshCount (T : ℝ) (Xm Xp : ℕ) : ℕ :=
  (Xp - Xm) / meshStep T Xm + 1

/-- The `j`-th mesh point. -/
noncomputable def meshPoint (T : ℝ) (Xm j : ℕ) : ℕ :=
  Xm + j * meshStep T Xm

lemma meshStep_pos (T : ℝ) (Xm : ℕ) : 0 < meshStep T Xm :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma meshStep_le (T : ℝ) (Xm : ℕ) (hT : 0 < T) (h4 : 4 * T ^ 2 ≤ (Xm : ℝ)) :
    (meshStep T Xm : ℝ) ≤ (Xm : ℝ) / (4 * T ^ 2) := by
  unfold meshStep
  rw [Nat.cast_max]
  refine max_le ?_ ?_
  · rw [le_div_iff₀ (by positivity)]; simpa using h4
  · exact Nat.floor_le (by positivity)

lemma meshPoint_index_le (T : ℝ) (Xm Y : ℕ) (hXY : Xm ≤ Y) :
    meshPoint T Xm ((Y - Xm) / meshStep T Xm) ≤ Y := by
  unfold meshPoint
  have hdiv : ((Y - Xm) / meshStep T Xm) * meshStep T Xm ≤ Y - Xm :=
    Nat.div_mul_le_self _ _
  omega

lemma lt_meshPoint_index_succ (T : ℝ) (Xm Y : ℕ) :
    Y < meshPoint T Xm ((Y - Xm) / meshStep T Xm + 1) := by
  unfold meshPoint
  have hstep : 0 < meshStep T Xm := meshStep_pos T Xm
  have hkey : Y - Xm < ((Y - Xm) / meshStep T Xm + 1) * meshStep T Xm := by
    have hdm := Nat.div_add_mod (Y - Xm) (meshStep T Xm)
    have hmod := Nat.mod_lt (Y - Xm) hstep
    have hlt : (Y - Xm) % meshStep T Xm < meshStep T Xm := hmod
    have hEq : (Y - Xm) / meshStep T Xm * meshStep T Xm + (Y - Xm) % meshStep T Xm
        = Y - Xm := by rw [mul_comm]; exact hdm
    have hExpand : ((Y - Xm) / meshStep T Xm + 1) * meshStep T Xm
        = (Y - Xm) / meshStep T Xm * meshStep T Xm + meshStep T Xm := by ring
    rw [hExpand]
    omega
  have hbase : Y ≤ Xm + (Y - Xm) := by omega
  nlinarith [hkey, hstep]

lemma meshIndex_lt_count (T : ℝ) (Xm Xp Y : ℕ) (hYX : Y ≤ Xp) :
    (Y - Xm) / meshStep T Xm < meshCount T Xm Xp := by
  unfold meshCount
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hYX Xm))

/-! ## Monotonicity of the dyadic endpoints -/

lemma X_minus_mono {P p m : ℕ} (h : P ≤ p) : X_minus P m ≤ X_minus p m := by
  unfold X_minus
  apply Nat.floor_mono
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)

lemma Xp_le_X_plus {P p m : ℕ} (h : p ≤ 2 * P) :
    Nat.floor ((p : ℝ) ^ (1 / (m : ℝ))) ≤ X_plus P m := by
  unfold X_plus
  apply Nat.floor_mono
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact_mod_cast h

lemma X_minus_pos {P m : ℕ} (hP : 1 ≤ P) (hm : 1 ≤ m) : 0 < X_minus P m := by
  unfold X_minus
  have h1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have h2 : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have hrpow : (1 : ℝ) ≤ (P : ℝ) ^ (1 / (m : ℝ)) := by
    have := Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num) h1 h2
    simpa [Real.one_rpow] using this
  have hfl : (1 : ℕ) ≤ Nat.floor ((P : ℝ) ^ (1 / (m : ℝ))) :=
    Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (P : ℝ) ^ (1 / (m : ℝ)) by simpa using hrpow)
  omega

lemma X_plus_le_four_X_minus {P m : ℕ} (hm : 1 ≤ m) (hXm : 1 ≤ X_minus P m) :
    X_plus P m ≤ 4 * X_minus P m := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hfloor_le : (X_plus P m : ℝ) ≤ ((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ)) := by
    unfold X_plus
    exact Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have hsplit : ((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ))
      = (2 : ℝ) ^ (1 / (m : ℝ)) * (P : ℝ) ^ (1 / (m : ℝ)) := by
    rw [show (((2 * P : ℕ) : ℝ)) = (2 : ℝ) * (P : ℝ) by push_cast; ring]
    exact Real.mul_rpow (by norm_num) (by positivity)
  have htwo : (2 : ℝ) ^ (1 / (m : ℝ)) ≤ 2 := by
    have hle1 : 1 / (m : ℝ) ≤ 1 := by
      rw [div_le_one hmpos]; exact_mod_cast hm
    exact Real.rpow_le_self_of_one_le (by norm_num : (1 : ℝ) ≤ 2) hle1
  have hPle : (P : ℝ) ^ (1 / (m : ℝ)) ≤ (X_minus P m : ℝ) + 1 := by
    have := Nat.lt_floor_add_one ((P : ℝ) ^ (1 / (m : ℝ)))
    unfold X_minus
    linarith
  have hXm1 : (1 : ℝ) ≤ (X_minus P m : ℝ) := by exact_mod_cast hXm
  have hstep : (2 : ℝ) ^ (1 / (m : ℝ)) * (P : ℝ) ^ (1 / (m : ℝ))
      ≤ 2 * ((X_minus P m : ℝ) + 1) := by
    have := mul_le_mul htwo hPle (by positivity) (by norm_num)
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hbound : (X_plus P m : ℝ) ≤ 4 * (X_minus P m : ℝ) := by
    calc (X_plus P m : ℝ) ≤ ((2 * P : ℕ) : ℝ) ^ (1 / (m : ℝ)) := hfloor_le
      _ = (2 : ℝ) ^ (1 / (m : ℝ)) * (P : ℝ) ^ (1 / (m : ℝ)) := hsplit
      _ ≤ 2 * ((X_minus P m : ℝ) + 1) := hstep
      _ ≤ 4 * (X_minus P m : ℝ) := by nlinarith [hXm1]
  exact_mod_cast hbound

end EllipticCoverage.M4Size
