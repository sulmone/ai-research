module

public import GrhConsequences.PrimRoot.Algorithm
public import GrhConsequences.CharSum

@[expose] public section

/-!
# From a smoothed character-sum bound to Bach's nonresidue bound

Everything here is proved, except that the analytic input is an explicit hypothesis:

* `SmoothedPsiBound C` — in the style of Bach 1990: for every modulus `N ≥ 2`, `x ≥ 1`,
  `‖ψ₁(x, χ)‖ ≤ C x √x log N` for `χ ≠ 1`, and `Re ψ₁(x, χ₀) ≥ x²/2 − C x √x log N`,
  where `ψ₁(x, χ) = Σ_{n ≤ x} Λ(n) χ(n) (x − n)`.
* `SmoothedPsiBoundWeak C` — the same with an extra factor `(1 + log x)²`, which is what the
  zero-count-free route (Borel–Carathéodory + Perron + contour shift) is expected to give.

From either, we prove: for prime `p` and prime `ℓ ∣ p − 1`, some integer `a ≥ 2` with
`a ≤ 16 C² (log p)² + 1` (resp. `a ≤ (324 C log p)⁴ + 1`) satisfies `a^((p−1)/ℓ) ≢ 1 (mod p)`.

The hypotheses and `DirichletLNonvanishingRightOfHalf` (grh-lean's statement, verbatim) are
defined once, in `GrhConsequences/CharSum.lean`.
-/

namespace PrimRoot

open Finset CharSum

/-! ### The ℓ-th power character -/

section Char

variable {p : ℕ} [hp : Fact p.Prime]

/-- `u ↦ u^((p-1)/ℓ)` as a homomorphism into the `ℓ`-th roots of unity. -/
def powToRoots (ℓ : ℕ) (hℓ : ℓ ∣ p - 1) : (ZMod p)ˣ →* rootsOfUnity ℓ (ZMod p) :=
  (powMonoidHom ((p - 1) / ℓ)).codRestrict (rootsOfUnity ℓ (ZMod p)) (fun u => by
    rw [mem_rootsOfUnity, powMonoidHom_apply, ← pow_mul, Nat.div_mul_cancel hℓ,
      ZMod.units_pow_card_sub_one_eq_one])

/-- For a prime `ℓ ∣ p − 1` there is a Dirichlet character mod `p`, nonprincipal, which is `1`
at every `a` with `a^((p-1)/ℓ) = 1`. -/
theorem exists_char_of_mem_primeFactors (ℓ : ℕ) (hℓ : ℓ ∈ (p - 1).primeFactors) :
    ∃ χ : DirichletCharacter ℂ p, χ ≠ 1 ∧
      ∀ a : ℕ, (a : ZMod p) ≠ 0 → (a : ZMod p) ^ ((p - 1) / ℓ) = 1 → χ a = 1 := by
  have hd := Nat.dvd_of_mem_primeFactors hℓ
  obtain ⟨a0, -, -, ha0, ha0'⟩ := exists_witness_lt_p ℓ hℓ
  set u0 : (ZMod p)ˣ := Units.mk0 _ ha0
  have hy : powToRoots ℓ hd u0 ≠ 1 := by
    intro h
    apply ha0'
    have := congrArg (fun z : rootsOfUnity ℓ (ZMod p) => ((z : (ZMod p)ˣ) : ZMod p)) h
    simpa [powToRoots, u0] using this
  have : NeZero ((Monoid.exponent (rootsOfUnity ℓ (ZMod p)) : ℕ) : ℂ) :=
    ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨φ, hφ⟩ :=
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (rootsOfUnity ℓ (ZMod p)) ℂ hy
  refine ⟨MulChar.ofUnitHom (φ.comp (powToRoots ℓ hd)), ?_, ?_⟩
  · intro h1
    apply hφ
    have := congrArg (fun χ : DirichletCharacter ℂ p => χ (u0 : ZMod p)) h1
    simp only [MulChar.ofUnitHom_coe, MonoidHom.coe_comp, Function.comp_apply] at this
    rw [MulChar.one_apply_coe] at this
    exact Units.ext this
  · intro a ha h1
    have hu : ((Units.mk0 _ ha : (ZMod p)ˣ) : ZMod p) = a := rfl
    rw [← hu, MulChar.ofUnitHom_coe, MonoidHom.coe_comp, Function.comp_apply]
    have : powToRoots ℓ hd (Units.mk0 _ ha) = 1 := by
      apply Subtype.ext; apply Units.ext
      simpa [powToRoots] using h1
    rw [this, map_one, Units.val_one]

end Char

/-! ### Bach's bound from the hypothesis -/

section Bound

variable {p : ℕ} [hp : Fact p.Prime]

/-- Common step: if no witness `a ≤ X` exists and `X < p`, then the χ of the previous section
is trivial on all primes `≤ X`. -/
lemma trivial_on_primes_of_no_witness (ℓ : ℕ) (χ : DirichletCharacter ℂ p)
    (hχ : ∀ a : ℕ, (a : ZMod p) ≠ 0 → (a : ZMod p) ^ ((p - 1) / ℓ) = 1 → χ a = 1)
    (X : ℝ) (hXp : X < p)
    (hno : ∀ a : ℕ, 2 ≤ a → (a : ℝ) ≤ X → (a : ZMod p) ≠ 0 → (a : ZMod p) ^ ((p - 1) / ℓ) = 1) :
    ∀ q : ℕ, q.Prime → (q : ℝ) ≤ X → χ q = 1 := by
  intro q hq hqX
  have hqp : q < p := by exact_mod_cast lt_of_le_of_lt hqX hXp
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact absurd (Nat.le_of_dvd hq.pos hdvd) (by omega)
  exact hχ q hq0 (hno q hq.two_le hqX hq0)

/-- **Bach's bound (strong form) from `SmoothedPsiBound C`**: a witness `2 ≤ a`,
`a ≤ 16 C² (log p)² + 1`. (The statement does not assert that `a` is prime.) -/
theorem witness_le_of_smoothed (C : ℝ) (hC : SmoothedPsiBound C) (ℓ : ℕ)
    (hℓ : ℓ ∈ (p - 1).primeFactors) :
    ∃ a : ℕ, 2 ≤ a ∧ (a : ℝ) ≤ 16 * C ^ 2 * Real.log p ^ 2 + 1 ∧
      (a : ZMod p) ≠ 0 ∧ (a : ZMod p) ^ ((p - 1) / ℓ) ≠ 1 := by
  set L := Real.log p
  set X : ℝ := 16 * C ^ 2 * L ^ 2 + 1
  by_cases hXp : (p : ℝ) ≤ X
  · obtain ⟨a, h2, hap, h0, h1⟩ := exists_witness_lt_p ℓ hℓ
    exact ⟨a, h2, le_trans (by exact_mod_cast hap.le) hXp, h0, h1⟩
  push Not at hXp
  by_contra hno
  push Not at hno
  obtain ⟨χ, hχ1, hχ⟩ := exists_char_of_mem_primeFactors ℓ hℓ
  have htriv := trivial_on_primes_of_no_witness ℓ χ hχ X hXp hno
  have hX1 : 1 ≤ X := by have := sq_nonneg (C * L); nlinarith
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨hup, hlow⟩ := hC p hp2 X hX1
  have key := sq_le_of_trivial_on_primes χ X _ (hup χ hχ1) hlow htriv
  -- key : X^2 ≤ 4 * (C * (X * √X) * L)
  set s := Real.sqrt X
  have hs0 : 0 ≤ s := Real.sqrt_nonneg X
  have hss : s * s = X := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ s := by rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hX1
  -- X^2 = X * s * s ≤ 4 C X s L  ⇒  s ≤ 4 C L
  have hsle : s ≤ 4 * C * L := by
    have hXs : 0 < X * s := by positivity
    have : X * s * s ≤ X * s * (4 * C * L) := by nlinarith
    exact le_of_mul_le_mul_left this hXs
  have : X ≤ 16 * C ^ 2 * L ^ 2 := by nlinarith
  linarith

/-- **Bach-type polylog bound from the weak hypothesis**: `a ≤ (324 C log p)⁴ + 1`. -/
theorem witness_le_of_smoothed_weak (C : ℝ) (hC : SmoothedPsiBoundWeak C) (ℓ : ℕ)
    (hℓ : ℓ ∈ (p - 1).primeFactors) :
    ∃ a : ℕ, 2 ≤ a ∧ (a : ℝ) ≤ (324 * C * Real.log p) ^ 4 + 1 ∧
      (a : ZMod p) ≠ 0 ∧ (a : ZMod p) ^ ((p - 1) / ℓ) ≠ 1 := by
  set L := Real.log p
  set X : ℝ := (324 * C * L) ^ 4 + 1
  by_cases hXp : (p : ℝ) ≤ X
  · obtain ⟨a, h2, hap, h0, h1⟩ := exists_witness_lt_p ℓ hℓ
    exact ⟨a, h2, le_trans (by exact_mod_cast hap.le) hXp, h0, h1⟩
  push Not at hXp
  by_contra hno
  push Not at hno
  obtain ⟨χ, hχ1, hχ⟩ := exists_char_of_mem_primeFactors ℓ hℓ
  have htriv := trivial_on_primes_of_no_witness ℓ χ hχ X hXp hno
  have hX1 : 1 ≤ X := by have : 0 ≤ (324 * C * L) ^ 4 := by positivity
                         linarith
  have hp2 : 2 ≤ p := hp.out.two_le
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hp.out.one_lt.le)
  obtain ⟨hup, hlow⟩ := hC p hp2 X hX1
  have key := sq_le_of_trivial_on_primes χ X _ (hup χ hχ1) hlow htriv
  -- t = X^(1/8): X = t^8, √X = t^4, 1 + log X ≤ 9 t
  set t : ℝ := X ^ ((1 : ℝ) / 8)
  have hX0 : 0 < X := by linarith
  have ht0 : 0 < t := Real.rpow_pos_of_pos hX0 _
  have ht8 : t ^ 8 = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have ht1 : 1 ≤ t := Real.one_le_rpow hX1 (by norm_num)
  have hsq : Real.sqrt X = t ^ 4 := by
    rw [← ht8, show t ^ 8 = (t ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hlog : 1 + Real.log X ≤ 9 * t := by
    rw [← ht8, Real.log_pow]
    have := Real.log_le_sub_one_of_pos ht0
    push_cast
    linarith
  have hlog0 : 0 ≤ 1 + Real.log X := by have := Real.log_nonneg hX1; linarith
  have hlog2 : (1 + Real.log X) ^ 2 ≤ 81 * t ^ 2 := by nlinarith
  set Y := (1 + Real.log X) ^ 2 with hY
  have hY0 : 0 ≤ Y := sq_nonneg _
  rw [hsq] at key
  have hk1 : X * X ≤ X * (4 * (C * L) * t ^ 4 * Y) := by
    have e : 4 * (C * (X * t ^ 4) * Y * L) = X * (4 * (C * L) * t ^ 4 * Y) := by ring
    have e2 : X ^ 2 = X * X := by ring
    rw [e, e2] at key; exact key
  have hk2 : X ≤ 4 * (C * L) * t ^ 4 * Y := le_of_mul_le_mul_left hk1 hX0
  have ht4 : 0 < t ^ 4 := by positivity
  rcases le_or_gt 0 (C * L) with hCL | hCL
  · have hk3 : t ^ 6 * t ^ 2 ≤ t ^ 6 * (324 * (C * L)) := by
      have h1 : 4 * (C * L) * t ^ 4 * Y ≤ 4 * (C * L) * t ^ 4 * (81 * t ^ 2) :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)
      have e3 : t ^ 6 * t ^ 2 = X := by rw [← ht8]; ring
      have e4 : 4 * (C * L) * t ^ 4 * (81 * t ^ 2) = t ^ 6 * (324 * (C * L)) := by ring
      linarith
    have hk4 : t ^ 2 ≤ 324 * (C * L) := le_of_mul_le_mul_left hk3 (by positivity)
    have hX : X ≤ (324 * C * L) ^ 4 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ t ^ 2) hk4 4
      calc X = (t ^ 2) ^ 4 := by rw [← ht8]; ring
        _ ≤ (324 * (C * L)) ^ 4 := this
        _ = (324 * C * L) ^ 4 := by ring
    linarith
  · have : 4 * (C * L) * t ^ 4 * Y ≤ 0 := by
      have : 4 * (C * L) * t ^ 4 ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg this hY0
    linarith

end Bound

/-! ### Composition: group theorem + nonresidue bound + factoring -/

/-- The scan bound `B(C, p) = ⌊16 C² (log p)² + 1⌋ + 1` (candidates `2 ≤ a < B`). -/
noncomputable def bachBound (C : ℝ) (p : ℕ) : ℕ := ⌊16 * C ^ 2 * Real.log p ^ 2 + 1⌋₊ + 1

/-- The scan bound from the weak hypothesis, `⌊(324 C log p)⁴ + 1⌋ + 1`. -/
noncomputable def bachBoundWeak (C : ℝ) (p : ℕ) : ℕ := ⌊(324 * C * Real.log p) ^ 4 + 1⌋₊ + 1

lemma lt_floor_add_one_of_le {a : ℕ} {y : ℝ} (h : (a : ℝ) ≤ y) : a < ⌊y⌋₊ + 1 :=
  Nat.lt_succ_of_le (Nat.le_floor h)

theorem primRoot_orderOf_of_smoothed (C : ℝ) (hC : SmoothedPsiBound C) {p : ℕ} [Fact p.Prime]
    (spf : ℕ → ℕ) (hspf : ∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) :
    orderOf ((primRoot spf p (bachBound C p) : ℕ) : ZMod p) = p - 1 := by
  apply primRoot_orderOf spf hspf
  intro ℓ hℓ
  obtain ⟨a, h2, hle, h0, h1⟩ := witness_le_of_smoothed C hC ℓ hℓ
  exact ⟨a, h2, lt_floor_add_one_of_le hle, h0, h1⟩

theorem primRoot_orderOf_of_smoothed_weak (C : ℝ) (hC : SmoothedPsiBoundWeak C) {p : ℕ}
    [Fact p.Prime] (spf : ℕ → ℕ) (hspf : ∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) :
    orderOf ((primRoot spf p (bachBoundWeak C p) : ℕ) : ZMod p) = p - 1 := by
  apply primRoot_orderOf spf hspf
  intro ℓ hℓ
  obtain ⟨a, h2, hle, h0, h1⟩ := witness_le_of_smoothed_weak C hC ℓ hℓ
  exact ⟨a, h2, lt_floor_add_one_of_le hle, h0, h1⟩

/-- Number of distinct primes `ℓ` scanned: at most `log₂ (p − 1)`. -/
theorem factorFuel_length_le (spf : ℕ → ℕ) : ∀ fuel N, (factorFuel spf fuel N).length ≤ fuel := by
  intro fuel; induction fuel with
  | zero => intro N; simp [factorFuel]
  | succ fuel ih =>
    intro N; unfold factorFuel
    split_ifs
    · simp
    · simpa using ih _

theorem num_scans_le (spf : ℕ → ℕ) (p : ℕ) :
    (factorize spf (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) :=
  le_trans (List.toFinset_card_le _) (factorFuel_length_le spf _ _)

/-- **Main theorem (composition), `SmoothedPsiBound` form.**  Assume grh-lean's GRH statement and the missing
analytic lemma in the form "GRH ⇒ ∃ C, SmoothedPsiBound C".  Then there is a constant `C`
such that for every prime `p` and every smallest-prime-factor oracle `spf` (e.g. the function
computed by Rudich–Rousseau's machine, which is `Nat.minFac`):
* `primRoot spf p (bachBound C p)` is a primitive root mod `p`;
* the oracle is called at most `log₂ (p − 1)` times, on inputs `≤ p − 1`
  (`oracleCalls_length_le`, `oracleCalls_le`, cost lemma `RR_factorize_cost_bits`);
* at most `log₂ (p − 1)` scans run, each testing fewer than `bachBound C p = O((log p)²)`
  candidates, each test one modular exponentiation. -/
theorem deterministic_primRoot
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : DirichletLNonvanishingRightOfHalf → ∃ C : ℝ, SmoothedPsiBound C) :
    ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime] (spf : ℕ → ℕ),
      (∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) →
        orderOf ((primRoot spf p (bachBound C p) : ℕ) : ZMod p) = p - 1 ∧
        (factorize spf (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) ∧
        (oracleCalls spf (Nat.log 2 (p - 1)) (p - 1)).length ≤ Nat.log 2 (p - 1) := by
  obtain ⟨C, hC⟩ := hA hGRH
  exact ⟨C, fun p _ spf hspf => ⟨primRoot_orderOf_of_smoothed C hC spf hspf,
    num_scans_le spf p, oracleCalls_length_le spf _ _⟩⟩

/-- Same, with the weak analytic hypothesis (polylog `(log p)⁴` scan bound). -/
theorem deterministic_primRoot_weak
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : DirichletLNonvanishingRightOfHalf → ∃ C : ℝ, SmoothedPsiBoundWeak C) :
    ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime] (spf : ℕ → ℕ),
      (∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) →
        orderOf ((primRoot spf p (bachBoundWeak C p) : ℕ) : ZMod p) = p - 1 := by
  obtain ⟨C, hC⟩ := hA hGRH
  exact ⟨C, fun p _ spf hspf => primRoot_orderOf_of_smoothed_weak C hC spf hspf⟩

/-! ### Bach 1997, Lemma 2.1, as printed (prime modulus) -/

/-- Bach's normalised sum `Σ_{n < x} Λ(n) χ(n) (1 − n/x)`. -/
noncomputable def bachSum {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  ∑ n ∈ range ⌈x⌉₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n * (1 - (n : ℂ) / x)

/-- `ψ₁(x, χ) = x · bachSum χ x` (the extra term `n = x`, if any, has weight `0`). -/
theorem psi1_eq_mul_bachSum {N : ℕ} (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 0 < x) :
    psi1 χ x = (x : ℂ) * bachSum χ x := by
  unfold psi1 bachSum
  rw [mul_sum]
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hterm : ∀ n ∈ range ⌈x⌉₊,
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n * ((x : ℂ) - n) =
      (x : ℂ) * (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n * (1 - (n : ℂ) / x)) := by
    intro n _; field_simp
  rw [← sum_congr rfl hterm]
  symm
  apply sum_subset
  · intro n hn
    rw [mem_range] at hn ⊢
    exact lt_of_lt_of_le hn (Nat.ceil_le_floor_add_one x)
  · intro n hn hn'
    rw [mem_range] at hn hn'
    have h1 : (n : ℝ) ≤ x := by
      have : n ≤ ⌊x⌋₊ := by omega
      exact le_trans (by exact_mod_cast this) (Nat.floor_le hx.le)
    have h2 : x ≤ n := Nat.ceil_le.mp (by omega)
    have : (x : ℂ) - n = 0 := by
      rw [sub_eq_zero]; exact_mod_cast le_antisymm h2 h1
    rw [this, mul_zero]

/-- **Bach 1997, Lemma 2.1 [ERH]**, verbatim shape, for prime moduli `p` and real `x ≥ 1`:
`|Σ_{n<x} Λ(n)χ₀(n)(1 − n/x) − x/2| ≤ A√x` and, for `χ ≠ χ₀`,
`|Σ_{n<x} Λ(n)χ(n)(1 − n/x)| ≤ A√x log p`.  Bach: "A = 4 suffices for all cases". -/
def BachLemma21 (A : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∀ x : ℝ, 1 ≤ x →
    (∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → ‖bachSum χ x‖ ≤ A * Real.sqrt x * Real.log p) ∧
    ‖bachSum (1 : DirichletCharacter ℂ p) x - ((x / 2 : ℝ) : ℂ)‖ ≤ A * Real.sqrt x

section BachForm

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Bach's nonresidue bound from Bach 1997 Lemma 2.1**: a witness `2 ≤ a`,
`a ≤ 4 A² (1 + log p)² + 1`, not asserted to be prime (with `A = 4`: `a ≤ 64 (1 + log p)² + 1`). -/
theorem witness_le_of_bach21 (A : ℝ) (hA : BachLemma21 A) (ℓ : ℕ)
    (hℓ : ℓ ∈ (p - 1).primeFactors) :
    ∃ a : ℕ, 2 ≤ a ∧ (a : ℝ) ≤ 4 * A ^ 2 * (1 + Real.log p) ^ 2 + 1 ∧
      (a : ZMod p) ≠ 0 ∧ (a : ZMod p) ^ ((p - 1) / ℓ) ≠ 1 := by
  set L := Real.log p
  set X : ℝ := 4 * A ^ 2 * (1 + L) ^ 2 + 1
  by_cases hXp : (p : ℝ) ≤ X
  · obtain ⟨a, h2, hap, h0, h1⟩ := exists_witness_lt_p ℓ hℓ
    exact ⟨a, h2, le_trans (by exact_mod_cast hap.le) hXp, h0, h1⟩
  push Not at hXp
  by_contra hno
  push Not at hno
  obtain ⟨χ, hχ1, hχ⟩ := exists_char_of_mem_primeFactors ℓ hℓ
  have htriv := trivial_on_primes_of_no_witness ℓ χ hχ X hXp hno
  have hX1 : 1 ≤ X := by have := sq_nonneg (A * (1 + L)); nlinarith
  have hX0 : 0 < X := by linarith
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hp.out.one_lt.le)
  obtain ⟨hup, hlow⟩ := hA p X hX1
  have heq := psi1_eq_psi1_one χ X htriv
  rw [psi1_eq_mul_bachSum χ hX0, psi1_eq_mul_bachSum _ hX0] at heq
  -- so bachSum χ X = bachSum 1 X
  have hb : bachSum χ X = bachSum (1 : DirichletCharacter ℂ p) X :=
    mul_left_cancel₀ (by exact_mod_cast hX0.ne') heq
  have h1 := hup χ hχ1
  rw [hb] at h1
  -- Re (bachSum 1 X) ≥ X/2 − A√X
  have hre : X / 2 - A * Real.sqrt X ≤ (bachSum (1 : DirichletCharacter ℂ p) X).re := by
    have := Complex.abs_re_le_norm (bachSum (1 : DirichletCharacter ℂ p) X - ((X / 2 : ℝ) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at this
    have := le_trans this hlow
    have := neg_abs_le ((bachSum (1 : DirichletCharacter ℂ p) X).re - X / 2)
    linarith
  have hre2 := Complex.re_le_norm (bachSum (1 : DirichletCharacter ℂ p) X)
  -- X/2 ≤ A √X (1 + L)
  have hmain : X / 2 ≤ A * Real.sqrt X * (1 + L) := by nlinarith
  set s := Real.sqrt X
  have hs0 : 0 ≤ s := Real.sqrt_nonneg X
  have hss : s * s = X := Real.mul_self_sqrt hX0.le
  have hs1 : 0 < s := Real.sqrt_pos.mpr hX0
  have hsle : s ≤ 2 * A * (1 + L) := by
    have : s * s ≤ s * (2 * A * (1 + L)) := by nlinarith
    exact le_of_mul_le_mul_left this hs1
  have : X ≤ 4 * A ^ 2 * (1 + L) ^ 2 := by nlinarith
  linarith

end BachForm

noncomputable def bachBound21 (A : ℝ) (p : ℕ) : ℕ := ⌊4 * A ^ 2 * (1 + Real.log p) ^ 2 + 1⌋₊ + 1

theorem primRoot_orderOf_of_bach21 (A : ℝ) (hA : BachLemma21 A) {p : ℕ} [Fact p.Prime]
    (spf : ℕ → ℕ) (hspf : ∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) :
    orderOf ((primRoot spf p (bachBound21 A p) : ℕ) : ZMod p) = p - 1 := by
  apply primRoot_orderOf spf hspf
  intro ℓ hℓ
  obtain ⟨a, h2, hle, h0, h1⟩ := witness_le_of_bach21 A hA ℓ hℓ
  exact ⟨a, h2, Nat.lt_succ_of_le (Nat.le_floor hle), h0, h1⟩

/-- **Main theorem, Bach-1997 form.**  grh-lean's GRH statement plus "GRH ⇒ Bach 1997
Lemma 2.1 with constant `A`" (Bach: `A = 4`) give a deterministic primitive root with
scans of fewer than `4A²(1 + log p)² + 2` candidates. -/
theorem deterministic_primRoot_bach
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : DirichletLNonvanishingRightOfHalf → ∃ A : ℝ, BachLemma21 A) :
    ∃ A : ℝ, ∀ (p : ℕ) [Fact p.Prime] (spf : ℕ → ℕ),
      (∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) →
        orderOf ((primRoot spf p (bachBound21 A p) : ℕ) : ZMod p) = p - 1 ∧
        (factorize spf (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) ∧
        (oracleCalls spf (Nat.log 2 (p - 1)) (p - 1)).length ≤ Nat.log 2 (p - 1) := by
  obtain ⟨A, hA⟩ := hA hGRH
  exact ⟨A, fun p _ spf hspf => ⟨primRoot_orderOf_of_bach21 A hA spf hspf,
    num_scans_le spf p, oracleCalls_length_le spf _ _⟩⟩

end PrimRoot
