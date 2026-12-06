module

public import GrhConsequences.PrimRoot.Analytic
public import GrhConsequences.Miller.Bach

@[expose] public section

/-!
# The primitive-root theorem from a subgroup bound

`Miller.BachSubgroupBound C` says: every proper subgroup of `(ZMod n)ˣ`, `n > 1`, omits some
positive integer `a ≤ C (log n)²` (Ankeny; Bach 1990 with `C = 2`, on GRH). It is a third form
of the open analytic hypothesis, next to `CharSum.SmoothedPsiBound` and `BachLemma21`.
Here we feed it into the primitive-root algorithm. The step is elementary: the subgroup
`{x | x^((p-1)/ℓ) = 1}` is proper (`Miller.powKer_ne_top`).
-/

namespace PrimRoot

open CharSum

variable {p : ℕ} [hp : Fact p.Prime]

/-- A witness `2 ≤ a ≤ C (log p)²` for each prime `ℓ ∣ p − 1`, from the subgroup bound. -/
theorem witness_le_of_subgroupBound {C : ℝ} (hB : Miller.BachSubgroupBound C) (ℓ : ℕ)
    (hℓ : ℓ ∈ (p - 1).primeFactors) :
    ∃ a : ℕ, 2 ≤ a ∧ (a : ℝ) ≤ C * Real.log p ^ 2 ∧
      (a : ZMod p) ≠ 0 ∧ (a : ZMod p) ^ ((p - 1) / ℓ) ≠ 1 := by
  obtain ⟨a, ha0, hab, ha⟩ := Miller.exists_small_nonresidue hB p ℓ
    (Nat.prime_of_mem_primeFactors hℓ) (Nat.dvd_of_mem_primeFactors hℓ)
  by_cases hz : (a : ZMod p) = 0
  · have hpa : p ≤ a := Nat.le_of_dvd ha0 ((ZMod.natCast_eq_zero_iff a p).mp hz)
    obtain ⟨b, h2, hbp, h0, h1⟩ := exists_witness_lt_p ℓ hℓ
    exact ⟨b, h2, le_trans (by exact_mod_cast (hbp.le.trans hpa)) hab, h0, h1⟩
  · refine ⟨a, ?_, hab, hz, ha⟩
    by_contra h
    have h1 : a = 1 := by omega
    subst h1
    simp at ha

/-- The scan bound `⌊C (log p)²⌋ + 1` (candidates `2 ≤ a < B`). -/
noncomputable def subgroupScanBound (C : ℝ) (p : ℕ) : ℕ := ⌊C * Real.log p ^ 2⌋₊ + 1

theorem primRoot_orderOf_of_subgroupBound {C : ℝ} (hB : Miller.BachSubgroupBound C)
    (spf : ℕ → ℕ) (hspf : ∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) :
    orderOf ((primRoot spf p (subgroupScanBound C p) : ℕ) : ZMod p) = p - 1 := by
  apply primRoot_orderOf spf hspf
  intro ℓ hℓ
  obtain ⟨a, h2, hle, h0, h1⟩ := witness_le_of_subgroupBound hB ℓ hℓ
  exact ⟨a, h2, Nat.lt_succ_of_le (Nat.le_floor hle), h0, h1⟩

/-- **Main theorem, subgroup-bound form.** grh-lean's GRH statement plus
`Miller.BachFromGRH C` ("GRH ⇒ every proper subgroup of `(ZMod n)ˣ` omits some
`a ≤ C (log n)²`"; Bach 1990: `C = 2`) give a deterministic primitive root with scans of at
most `C (log p)²` candidates. -/
theorem deterministic_primRoot_subgroup {C : ℝ}
    (hGRH : DirichletLNonvanishingRightOfHalf) (hB : Miller.BachFromGRH C) :
    ∀ (p : ℕ) [Fact p.Prime] (spf : ℕ → ℕ),
      (∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) →
        orderOf ((primRoot spf p (subgroupScanBound C p) : ℕ) : ZMod p) = p - 1 ∧
        (factorize spf (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) ∧
        (oracleCalls spf (Nat.log 2 (p - 1)) (p - 1)).length ≤ Nat.log 2 (p - 1) :=
  fun p _ spf hspf => ⟨primRoot_orderOf_of_subgroupBound (hB hGRH) spf hspf,
    num_scans_le spf p, oracleCalls_length_le spf _ _⟩

end PrimRoot
