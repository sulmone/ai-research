import GrhConsequences.PrimRoot.Group
import GrhConsequences.PrimRoot.Factor

/-!
# The composed primitive-root algorithm (group theorem + factoring, with the witness search)

`primRoot spf p B`:
1. factor `p - 1` with the smallest-prime-factor oracle `spf` (the factoring step, `Factor.lean`);
2. for each prime `ℓ ∣ p - 1`, scan `a = 2, 3, …, B - 1` for the first `a` with `p ∤ a` and
   `a ^ ((p-1)/ℓ) ≢ 1 (mod p)` (Bach 1997's search; `Analytic.lean` bounds where it succeeds);
3. return `∏ a_ℓ ^ ((p-1)/ℓ^e_ℓ) mod p` (the group theorem, `Group.lean`).

Correctness needs only that each scan succeeds below `B`.  With `B = p` this is unconditional
(`primRoot_orderOf_full`); the GRH input is only about how small `B` may be.
-/

namespace PrimRoot

/-- The Bach test for a candidate `a`: `p ∤ a` and `a^((p-1)/ℓ) mod p ≠ 1`. -/
def isWitness (p ℓ a : ℕ) : Bool := a % p != 0 && Nat.powMod a ((p - 1) / ℓ) p != 1

/-- First candidate `a ∈ [2, B)` passing the test. -/
def findWitness (p ℓ B : ℕ) : Option ℕ := (List.range' 2 (B - 2)).find? (isWitness p ℓ)

def witnessOr1 (p ℓ B : ℕ) : ℕ := (findWitness p ℓ B).getD 1

/-- The composed algorithm. -/
def primRoot (spf : ℕ → ℕ) (p B : ℕ) : ℕ :=
  let fs := factorize spf (p - 1)
  (∏ ℓ ∈ fs.toFinset, Nat.powMod (witnessOr1 p ℓ B) ((p - 1) / ℓ ^ fs.count ℓ) p) % p

section Proofs

variable {p : ℕ} [hp : Fact p.Prime]

lemma isWitness_iff (ℓ a : ℕ) :
    isWitness p ℓ a = true ↔ (a : ZMod p) ≠ 0 ∧ (a : ZMod p) ^ ((p - 1) / ℓ) ≠ 1 := by
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.out.one_lt
  simp only [isWitness, Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.powMod_def]
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff', h1,
    ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

/-- If some candidate below `B` passes, the scan returns a passing candidate. -/
lemma witnessOr1_spec (ℓ B : ℕ)
    (h : ∃ a, 2 ≤ a ∧ a < B ∧ (a : ZMod p) ≠ 0 ∧ (a : ZMod p) ^ ((p - 1) / ℓ) ≠ 1) :
    ((witnessOr1 p ℓ B : ℕ) : ZMod p) ≠ 0 ∧
      ((witnessOr1 p ℓ B : ℕ) : ZMod p) ^ ((p - 1) / ℓ) ≠ 1 := by
  obtain ⟨a, ha2, haB, ha⟩ := h
  have hmem : a ∈ List.range' 2 (B - 2) := by
    rw [List.mem_range']; exact ⟨a - 2, by omega, by omega⟩
  have hsome : (findWitness p ℓ B).isSome := by
    unfold findWitness
    rw [List.find?_isSome]
    exact ⟨a, hmem, (isWitness_iff ℓ a).mpr ha⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
  have hw' := List.find?_some hw
  unfold witnessOr1
  rw [hw, Option.getD_some]
  exact (isWitness_iff ℓ w).mp hw'

/-- The unit attached to a candidate. -/
noncomputable def toUnit (a : ℕ) : (ZMod p)ˣ :=
  if h : (a : ZMod p) ≠ 0 then Units.mk0 _ h else 1

lemma toUnit_coe {a : ℕ} (h : (a : ZMod p) ≠ 0) : ((toUnit (p := p) a : (ZMod p)ˣ) : ZMod p) = a := by
  simp [toUnit, h]

/-- **Correctness of the composed algorithm**, given that every scan succeeds below `B`. -/
theorem primRoot_orderOf (spf : ℕ → ℕ) (hspf : ∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac)
    (B : ℕ) (hB : ∀ ℓ ∈ (p - 1).primeFactors,
      ∃ a, 2 ≤ a ∧ a < B ∧ (a : ZMod p) ≠ 0 ∧ (a : ZMod p) ^ ((p - 1) / ℓ) ≠ 1) :
    orderOf ((primRoot spf p B : ℕ) : ZMod p) = p - 1 := by
  have hp1 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
  have hfs := factorize_eq spf hp1 hspf
  set u : ℕ → (ZMod p)ˣ := fun ℓ => toUnit (witnessOr1 p ℓ B)
  have hcast : ((primRoot spf p B : ℕ) : ZMod p) =
      ((∏ ℓ ∈ (p - 1).primeFactors, u ℓ ^ ((p - 1) / ℓ ^ (p - 1).factorization ℓ) :
        (ZMod p)ˣ) : ZMod p) := by
    simp only [primRoot, hfs, Nat.toFinset_factors, Nat.primeFactorsList_count_eq]
    rw [ZMod.natCast_mod, Nat.cast_prod, Units.coe_prod]
    apply Finset.prod_congr rfl
    intro ℓ hℓ
    rw [Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow, Units.val_pow_eq_pow_val]
    rw [toUnit_coe (witnessOr1_spec ℓ B (hB ℓ hℓ)).1]
  rw [hcast, orderOf_units]
  apply orderOf_prod_witnesses_zmod
  intro ℓ hℓ h1
  apply (witnessOr1_spec ℓ B (hB ℓ hℓ)).2
  have := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p)) h1
  simpa [Units.val_pow_eq_pow_val, u, toUnit_coe (witnessOr1_spec ℓ B (hB ℓ hℓ)).1] using this

/-- Unconditionally, a full scan (`B = p`) always succeeds: a generator works. -/
theorem exists_witness_lt_p (ℓ : ℕ) (hℓ : ℓ ∈ (p - 1).primeFactors) :
    ∃ a, 2 ≤ a ∧ a < p ∧ (a : ZMod p) ≠ 0 ∧ (a : ZMod p) ^ ((p - 1) / ℓ) ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hℓp := Nat.prime_of_mem_primeFactors hℓ
  have hℓd := Nat.dvd_of_mem_primeFactors hℓ
  have hp1 : 0 < p - 1 := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hℓ).2.2
  have hlt : (p - 1) / ℓ < p - 1 := Nat.div_lt_self hp1 hℓp.one_lt
  have hpos : 0 < (p - 1) / ℓ := Nat.div_pos (Nat.le_of_dvd hp1 hℓd) hℓp.pos
  have hne : g ^ ((p - 1) / ℓ) ≠ 1 := by
    intro h
    have := orderOf_le_of_pow_eq_one hpos h
    omega
  have hg0 : (g : ZMod p) ≠ 0 := g.ne_zero
  refine ⟨(g : ZMod p).val, ?_, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; exact hg0, ?_⟩
  · by_contra hlt2
    have hv : (g : ZMod p).val = 0 ∨ (g : ZMod p).val = 1 := by omega
    rcases hv with hv | hv
    · exact hg0 ((ZMod.val_eq_zero _).mp hv)
    · have : (g : ZMod p) = 1 := by
        rw [← ZMod.natCast_zmod_val (g : ZMod p), hv, Nat.cast_one]
      have hg1 : g = 1 := Units.ext this
      rw [hg1, orderOf_one] at hord
      have := Nat.le_of_dvd hp1 hℓd
      have := hℓp.two_le
      omega
  · rw [ZMod.natCast_zmod_val]
    intro h
    apply hne
    exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using h)

/-- **Unconditional correctness** of the full-scan algorithm. -/
theorem primRoot_orderOf_full (spf : ℕ → ℕ) (hspf : ∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) :
    orderOf ((primRoot spf p p : ℕ) : ZMod p) = p - 1 :=
  primRoot_orderOf spf hspf p (fun ℓ hℓ => exists_witness_lt_p ℓ hℓ)

end Proofs

/-! ### Executable checks for `p = 103` (`102 = 2 · 3 · 17`) -/

instance fact_prime_103 : Fact (Nat.Prime 103) := ⟨by norm_num⟩

/-- The group theorem on concrete data: witnesses `3, 2, 2` for `ℓ = 2, 3, 17`; every
hypothesis is discharged by `decide`. -/
example : orderOf (∏ ℓ ∈ ({2, 3, 17} : Finset ℕ),
    (ZMod.unitOfCoprime (if ℓ = 2 then 3 else 2) (by split_ifs <;> norm_num) : (ZMod 103)ˣ)
      ^ (102 / ℓ ^ 1)) = 102 := by
  have h := orderOf_prod_witnesses_of_factorization (G := (ZMod 103)ˣ) ({2, 3, 17} : Finset ℕ)
    (fun _ => 1) (by decide) (by decide) (by rw [ZMod.card_units]; decide)
    (fun ℓ => ZMod.unitOfCoprime (if ℓ = 2 then 3 else 2) (by split_ifs <;> norm_num))
    (by
      rw [ZMod.card_units]; intro ℓ hℓ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rcases hℓ with rfl | rfl | rfl <;> decide)
  rwa [ZMod.card_units] at h

-- The composed algorithm, run (compiled evaluation; not part of any proof).
#eval primRoot Nat.minFac 103 103
#eval (factorize Nat.minFac 102, (List.map (fun ℓ => witnessOr1 103 ℓ 103) [2, 3, 17]))
#eval primRoot Nat.minFac 1000003 1000003

/-- The run for `p = 103` as a theorem: the output has order 102 mod 103. -/
example : orderOf ((primRoot Nat.minFac 103 103 : ℕ) : ZMod 103) = 102 := primRoot_orderOf_full Nat.minFac (fun _ _ _ => rfl)

end PrimRoot
