import Solution
import GrhBridge.Statement
import GrhConsequences.PrimRoot.Skeleton
import GrhConsequences.PrimRoot.FromSubgroup

/-!
# Deterministic primitive roots on grh-lean and Rudich–Rousseau

GRH comes from grh-lean (`GrhBridge.grh`). Rudich–Rousseau's Theorem 1 comes from their
`Factoring.subexponentialRate`. One analytic hypothesis remains.
-/

namespace GrhBridge

open PrimRoot CharSum

/-- Rudich–Rousseau's Theorem 1 (their statement) implies the core library's `RRTheorem1`. -/
theorem rrTheorem1 : PrimRoot.RRTheorem1 := by
  obtain ⟨M, hM⟩ := Factoring.subexponentialRate
  obtain ⟨C1, hfin, -⟩ := hM 1 le_rfl
  exact ⟨M, hfin, fun k hk => by
    obtain ⟨C, -, hC⟩ := hM k hk
    exact ⟨C, hC⟩⟩

/-- The Bach-1997 form with GRH discharged; only "GRH ⇒ Bach 1997 Lemma 2.1" remains. -/
theorem deterministic_primRoot_bach_grh
    (hA : CharSum.DirichletLNonvanishingRightOfHalf → ∃ A : ℝ, BachLemma21 A) :
    ∃ A : ℝ, ∀ (p : ℕ) [Fact p.Prime] (spf : ℕ → ℕ),
      (∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) →
        orderOf ((primRoot spf p (bachBound21 A p) : ℕ) : ZMod p) = p - 1 ∧
        (factorize spf (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) ∧
        (oracleCalls spf (Nat.log 2 (p - 1)) (p - 1)).length ≤ Nat.log 2 (p - 1) :=
  deterministic_primRoot_bach grh hA

/-- The same with the analytic gap split into Step A and Steps B/C. -/
theorem deterministic_primRoot_skeleton_grh
    (hStepA : GRHtoLogDerivBound) (hStepBC : LogDerivToSmoothed) :
    ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime] (spf : ℕ → ℕ),
      (∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) →
        orderOf ((primRoot spf p (bachBoundWeak C p) : ℕ) : ZMod p) = p - 1 :=
  deterministic_primRoot_of_skeleton grh hStepA hStepBC

/-- **Final theorem (a conjunction).** Remaining hypothesis: GRH ⇒ Bach 1997 Lemma 2.1 (some
constant `A`); since GRH is proved, this is the same as assuming `∃ A, BachLemma21 A`.
Conjuncts: (1) `primRoot Nat.minFac` returns a primitive root mod every prime `p`, with scans of
fewer than `4A²(1 + log p)² + 2` candidates; (2) at most `log₂(p−1)` scans and oracle calls
(these hold for any oracle); (3) oracle-call accounting instantiated with Rudich–Rousseau's
time bound: their machine `M` computes `Nat.minFac`, has finite stack alphabets, and for every
`k ≥ 1` the machine steps over the oracle queries of factoring `N` (`oracleCalls`, which
`factorize_eq_map_oracleCalls` ties to `factorize`) total at most `log₂ N · C_k · 2^(size N / k)`.
This is not a run of `primRoot` on the machine; division and exponentiation are not costed. -/
theorem primRoot_final
    (hA : CharSum.DirichletLNonvanishingRightOfHalf → ∃ A : ℝ, BachLemma21 A) :
    (∃ A : ℝ, ∀ (p : ℕ) [Fact p.Prime],
        orderOf ((primRoot Nat.minFac p (bachBound21 A p) : ℕ) : ZMod p) = p - 1 ∧
        (factorize Nat.minFac (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) ∧
        (oracleCalls Nat.minFac (Nat.log 2 (p - 1)) (p - 1)).length ≤ Nat.log 2 (p - 1)) ∧
    ∃ M : Turing.TM2ComputableInTime Computability.encodeNat Computability.encodeNat Nat.minFac,
      (∀ k, Finite (M.tm.Γ k)) ∧ ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ N,
        ((oracleCalls Nat.minFac (Nat.log 2 N) N).map
            (fun m => M.time (Computability.encodeNat m).length)).sum
          ≤ Nat.log 2 N * (C * 2 ^ (Nat.size N / k)) := by
  refine ⟨?_, RR_factorize_cost_bits rrTheorem1⟩
  obtain ⟨A, hA'⟩ := deterministic_primRoot_bach grh hA
  exact ⟨A, fun p _ => hA' p Nat.minFac (fun _ _ _ => rfl)⟩

/-- **Final theorem, subgroup-bound form.** Remaining hypothesis: `Miller.BachFromGRH C`
(Bach 1990: `C = 2`). Then `primRoot` with scans of at most `C (log p)²` candidates returns a
primitive root mod every prime `p`; the last conjunct is the same oracle-call accounting as in
`primRoot_final`: Rudich–Rousseau's time bound for `Nat.minFac` applied to the oracle queries
used to factor `N` (not a run of `primRoot` on the machine). -/
theorem primRoot_final_subgroup {C : ℝ} (hB : Miller.BachFromGRH C) :
    (∀ (p : ℕ) [Fact p.Prime],
        orderOf ((primRoot Nat.minFac p (subgroupScanBound C p) : ℕ) : ZMod p) = p - 1 ∧
        (factorize Nat.minFac (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) ∧
        (oracleCalls Nat.minFac (Nat.log 2 (p - 1)) (p - 1)).length ≤ Nat.log 2 (p - 1)) ∧
    ∃ M : Turing.TM2ComputableInTime Computability.encodeNat Computability.encodeNat Nat.minFac,
      (∀ k, Finite (M.tm.Γ k)) ∧ ∀ k : ℕ, 1 ≤ k → ∃ C' : ℕ, ∀ N,
        ((oracleCalls Nat.minFac (Nat.log 2 N) N).map
            (fun m => M.time (Computability.encodeNat m).length)).sum
          ≤ Nat.log 2 N * (C' * 2 ^ (Nat.size N / k)) :=
  ⟨fun p _ => deterministic_primRoot_subgroup grh hB p Nat.minFac (fun _ _ _ => rfl),
    RR_factorize_cost_bits rrTheorem1⟩

end GrhBridge
