module

public import Mathlib
import GrhConsequences

@[expose] public section

/-!
# Palomar Solution Surface (`grh-lean-consequences`)

Discharges all twenty challenge theorems in `GrhConsequences.Challenge` via the
core library `GrhConsequences`, relying strictly on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace GrhConsequences.Challenge

open Finset BigOperators

/-! ## Shared analytic interface -/

/-- `grh-lean`'s statement of GRH for Dirichlet `L`-functions (verbatim from `src/Statements.lean`,
commit `72fead102f663d5c7a407964a13dc0cf9d977207`). -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- The smoothed (Cesàro) prime sum twisted by `χ`: `Σ_{n ≤ x} Λ(n) χ(n) (x − n)`. -/
noncomputable def psi1 {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  ∑ n ∈ range (⌊x⌋₊ + 1), ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n * ((x : ℂ) - n)

/-- Open analytic hypothesis (strong form, in the style of Bach 1990). -/
def SmoothedPsiBound (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ x : ℝ, 1 ≤ x →
    (∀ χ : DirichletCharacter ℂ N, χ ≠ 1 → ‖psi1 χ x‖ ≤ C * (x * Real.sqrt x) * Real.log N) ∧
    x ^ 2 / 2 - C * (x * Real.sqrt x) * Real.log N ≤ (psi1 (1 : DirichletCharacter ℂ N) x).re

/-- Open analytic hypothesis (weak form, with `(1 + log x)²` factor). -/
def SmoothedPsiBoundWeak (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ x : ℝ, 1 ≤ x →
    (∀ χ : DirichletCharacter ℂ N, χ ≠ 1 →
      ‖psi1 χ x‖ ≤ C * (x * Real.sqrt x) * (1 + Real.log x) ^ 2 * Real.log N) ∧
    x ^ 2 / 2 - C * (x * Real.sqrt x) * (1 + Real.log x) ^ 2 * Real.log N
      ≤ (psi1 (1 : DirichletCharacter ℂ N) x).re

/-- Step A (open): log-derivative bound for `L'/L(s, χ)` on `1/2 + ε ≤ Re s ≤ 2`. -/
def LogDerivBound (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : ℝ) (s : ℂ), 0 < ε → ε ≤ 1 → 1 / 2 + ε ≤ s.re → s.re ≤ 2 →
    (∀ χ : DirichletCharacter ℂ N, χ ≠ 1 →
      ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
        ≤ C / ε ^ 2 * Real.log (N * (‖s‖ + 2))) ∧
    (s ≠ 1 → ‖deriv (fun z => (z - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) z) s
        / ((s - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s)‖
        ≤ C / ε ^ 2 * Real.log (N * (‖s‖ + 2)))

/-- Step A as an implication from `DirichletLNonvanishingRightOfHalf`. -/
def GRHtoLogDerivBound : Prop := DirichletLNonvanishingRightOfHalf → ∃ C : ℝ, LogDerivBound C

/-- Steps B and C (Perron + contour shift), as an implication between closed propositions. -/
def LogDerivToSmoothed : Prop := (∃ C : ℝ, LogDerivBound C) → ∃ C : ℝ, SmoothedPsiBoundWeak C

/-! ## Part 1: Primitive roots (`PrimRoot`) -/

/-- Factorization by repeated calls to a smallest-prime-factor oracle, with a call budget. -/
def factorFuel (spf : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, N => if N ≤ 1 then [] else spf N :: factorFuel spf fuel (N / spf N)

/-- The list of inputs on which the oracle is called. -/
def oracleCalls (spf : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, N => if N ≤ 1 then [] else N :: oracleCalls spf fuel (N / spf N)

/-- The complete factorization with the canonical budget `Nat.log 2 N`. -/
def factorize (spf : ℕ → ℕ) (N : ℕ) : List ℕ := factorFuel spf (Nat.log 2 N) N

/-- Rudich–Rousseau Theorem 1 (`subexponentialRate`), stated as an explicit `Prop` hypothesis. -/
def RRTheorem1 : Prop :=
  ∃ M : Turing.TM2ComputableInTime Computability.encodeNat Computability.encodeNat Nat.minFac,
    (∀ k, Finite (M.tm.Γ k)) ∧ ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ n, M.time n ≤ C * 2 ^ (n / k)

/-- The Bach test for a candidate `a`: `p ∤ a` and `a^((p-1)/ℓ) mod p ≠ 1`. -/
def isWitness (p ℓ a : ℕ) : Bool := a % p != 0 && Nat.powMod a ((p - 1) / ℓ) p != 1

/-- First candidate `a ∈ [2, B)` passing the test. -/
def findWitness (p ℓ B : ℕ) : Option ℕ := (List.range' 2 (B - 2)).find? (isWitness p ℓ)

/-- Witness returned by the scan, or `1` if none was found. -/
def witnessOr1 (p ℓ B : ℕ) : ℕ := (findWitness p ℓ B).getD 1

/-- The composed complete-factorization primitive-root algorithm. -/
def primRoot (spf : ℕ → ℕ) (p B : ℕ) : ℕ :=
  let fs := factorize spf (p - 1)
  (∏ ℓ ∈ fs.toFinset, Nat.powMod (witnessOr1 p ℓ B) ((p - 1) / ℓ ^ fs.count ℓ) p) % p

/-- Bach's normalised sum `Σ_{n < x} Λ(n) χ(n) (1 − n/x)`. -/
noncomputable def bachSum {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  ∑ n ∈ range ⌈x⌉₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ n * (1 - (n : ℂ) / x)

/-- Bach 1997, Lemma 2.1 [ERH] for prime moduli `p` and real `x ≥ 1`. -/
def BachLemma21 (A : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∀ x : ℝ, 1 ≤ x →
    (∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → ‖bachSum χ x‖ ≤ A * Real.sqrt x * Real.log p) ∧
    ‖bachSum (1 : DirichletCharacter ℂ p) x - ((x / 2 : ℝ) : ℂ)‖ ≤ A * Real.sqrt x

/-- Scan bound `⌊4 A² (1 + log p)² + 1⌋ + 1`. -/
noncomputable def bachBound21 (A : ℝ) (p : ℕ) : ℕ := ⌊4 * A ^ 2 * (1 + Real.log p) ^ 2 + 1⌋₊ + 1

/-- Scan bound from the weak hypothesis, `⌊(324 C log p)⁴ + 1⌋ + 1`. -/
noncomputable def bachBoundWeak (C : ℝ) (p : ℕ) : ℕ := ⌊(324 * C * Real.log p) ^ 4 + 1⌋₊ + 1

/-- Scan bound from a subgroup bound, `⌊C (log p)²⌋ + 1`. -/
noncomputable def subgroupScanBound (C : ℝ) (p : ℕ) : ℕ := ⌊C * Real.log p ^ 2⌋₊ + 1

/-! ## Part 2: Small Miller witnesses (`Miller`) -/

/-- `a` is a strong liar for `n` with respect to `n - 1 = 2^s d`. -/
def IsStrongLiar (n s d : ℕ) (a : ZMod n) : Prop :=
  a ^ d = 1 ∨ ∃ i < s, a ^ (2 ^ i * d) = -1

/-- `a` is a Miller witness for `n`. -/
def IsMillerWitness (n : ℕ) (a : ZMod n) : Prop :=
  ∀ s d : ℕ, n - 1 = 2 ^ s * d → Odd d → ¬ IsStrongLiar n s d a

/-- Bach 1990, Theorem 2 form of the subgroup bound. -/
def BachSubgroupBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 < n → ∀ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ →
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ C * Real.log n ^ 2 ∧
      ∀ u : (ZMod n)ˣ, (u : ZMod n) = a → u ∉ H

/-- Standard unit form of the subgroup bound. -/
def UnitSubgroupBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n], ∀ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ →
    ∃ a : (ZMod n)ˣ, a ∉ H ∧ ((a : ZMod n).val : ℝ) ≤ C * Real.log n ^ 2

/-- Open analytic implication from GRH to Bach's subgroup bound with constant `C`. -/
def BachFromGRH (C : ℝ) : Prop := DirichletLNonvanishingRightOfHalf → BachSubgroupBound C

/-! ## Part 3: Standalone steps of IACR ePrint 2026/3020 (`Eprint3020`) -/

/-- Reduction modulo `M`, coordinatewise. -/
def red (M N : ℕ) : (Fin N → ℤ) →+ (Fin N → ZMod M) :=
  AddMonoidHom.compLeft (Int.castAddHom (ZMod M)) (Fin N)

/-- The integer linear form `z ↦ aᵀ z`. -/
def dotZ {N : ℕ} (a : Fin N → ℤ) : (Fin N → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun z => ∑ i, a i * z i) (by intro x y; simp [mul_add, sum_add_distrib])

/-- The linear form `x ↦ aᵀ x` modulo `M`. -/
def phi (M : ℕ) {N : ℕ} (a : Fin N → ℤ) : (Fin N → ZMod M) →+ ZMod M :=
  AddMonoidHom.mk' (fun x => ∑ i, (a i : ZMod M) * x i)
    (by intro x y; simp [mul_add, sum_add_distrib])

/-- The lattice `Λ` generated by columns `b i`. -/
def lat {N : ℕ} {ι : Type*} (b : ι → Fin N → ℤ) : AddSubgroup (Fin N → ℤ) :=
  AddSubgroup.closure (Set.range b)

/-- The affine coset `A = (x0 + Λ) mod M`. -/
def coset (M : ℕ) {N : ℕ} {ι : Type*} (x0 : Fin N → ℤ) (b : ι → Fin N → ℤ) :
    Set (Fin N → ZMod M) :=
  {x | ∃ l ∈ lat b, red M N (x0 + l) = x}

/-- The updated coset `A' = {x ∈ A | aᵀ x ≡ c0}`. -/
def update (M : ℕ) {N : ℕ} {ι : Type*} (x0 : Fin N → ℤ) (b : ι → Fin N → ℤ)
    (a : Fin N → ℤ) (c0 : ZMod M) : Set (Fin N → ZMod M) :=
  {x | x ∈ coset M x0 b ∧ phi M a x = c0}

/-- `g* = gcd(aᵀ b_1, …, aᵀ b_k, M)`. -/
def gstar (M : ℕ) {N : ℕ} {ι : Type*} [Fintype ι] (b : ι → Fin N → ℤ) (a : Fin N → ℤ) : ℕ :=
  Int.gcd (univ.gcd (fun i => dotZ a (b i))) (M : ℤ)

/-- Collision potential `Φ = (|G| · C + 64 (W − μ)²) / μ²`. -/
noncomputable def Phi {G : Type*} [Fintype G] (d : G → ℕ) (μ : ℝ) : ℝ :=
  ((Fintype.card G : ℝ) * (∑ g, ((d g : ℝ)) ^ 2) + 64 * ((∑ g, (d g : ℝ)) - μ) ^ 2) / μ ^ 2

/-- Representation count `d_F(g) = #{(A_1..A_m) ∈ Π F_i : Σ A_i = g}`. -/
def dF {G : Type*} [AddCommGroup G] [DecidableEq G] {m : ℕ}
    (F : Fin m → Finset G) (g : G) : ℕ :=
  ((Fintype.piFinset F).filter (fun A => ∑ i, A i = g)).card

/-- Uniform expectation over a finite seed space. -/
noncomputable def avg {S : Type*} [Fintype S] (f : S → ℝ) : ℝ :=
  (Fintype.card S : ℝ)⁻¹ * ∑ s, f s

/-- Pair-inclusion probability `Pr_b[a ∈ F b ∧ a' ∈ F b]`. -/
noncomputable def pr {B G : Type*} [Fintype B] [DecidableEq G]
    (F : B → Finset G) (a a' : G) : ℝ :=
  avg (fun b => if a ∈ F b ∧ a' ∈ F b then (1 : ℝ) else 0)

/-- The hash hypotheses on a block family over the universe `Ω`. -/
def HashHyp {B G : Type*} [Fintype B] [DecidableEq G] {m : ℕ}
    (Ω : Finset G) (F : Fin m → B → Finset G) (θ : ℝ) : Prop :=
  (∀ i b, F i b ⊆ Ω) ∧
  (∀ i, ∀ a ∈ Ω, avg (fun b => if a ∈ F i b then (1 : ℝ) else 0) = θ) ∧
  (∀ i, ∀ a ∈ Ω, ∀ a' ∈ Ω, a ≠ a' → pr (F i) a a' ≤ θ ^ 2)

/-- Agreement on the first `k` coordinates. -/
def Agree {n : ℕ} (k : ℕ) (p x : Fin n → Bool) : Prop := ∀ i : Fin n, i.val < k → x i = p i

instance instDecidableAgree {n : ℕ} (k : ℕ) (p x : Fin n → Bool) : Decidable (Agree k p x) := by
  unfold Agree; infer_instance

/-- Witness count extending the prefix `(p, k)`. -/
def parityCnt {n : ℕ} (S : Finset (Fin n → Bool)) (k : ℕ) (p : Fin n → Bool) : ℕ :=
  #(S.filter (Agree k p))

/-- Pin coordinate `k` of `p` to `b`. -/
def parityPin {n : ℕ} (k : ℕ) (b : Bool) (p : Fin n → Bool) : Fin n → Bool :=
  fun i => if i.val = k then b else p i

/-- One greedy parity-descent step. -/
def parityStep {n : ℕ} (S : Finset (Fin n → Bool)) (k : ℕ) (p : Fin n → Bool) : Fin n → Bool :=
  if Odd (parityCnt S (k + 1) (parityPin k false p)) then parityPin k false p else parityPin k true p

/-- Greedy parity descent after `k` steps. -/
def parityDescend {n : ℕ} (S : Finset (Fin n → Bool)) : ℕ → (Fin n → Bool)
  | 0 => fun _ => false
  | k + 1 => parityStep S k (parityDescend S k)

/-- Number of ordered decompositions of `R` from `F`. -/
def smX {G S : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}
    (F : Fin m → S → Finset G) (R : G) (s : Fin m → S) : ℕ :=
  #(univ.filter fun a : Fin m → G => (∀ i, a i ∈ F i (s i)) ∧ ∑ i, a i = R)

/-- Number of solutions `a ∈ Ω^m` with `∑ a = R`. -/
def smSol {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Ω : Finset G) (m : ℕ) (R : G) : ℕ :=
  #((Fintype.piFinset fun _ : Fin m => Ω).filter fun a => ∑ i, a i = R)

/-- Uniform probability over seed vectors `s : Fin m → S`. -/
noncomputable def smProb {S : Type*} [Fintype S] {m : ℕ}
    (P : (Fin m → S) → Prop) [DecidablePred P] : ℝ :=
  (#(univ.filter P) : ℝ) / (Fintype.card S : ℝ) ^ m

/-- `l_0(u) = 1 - u`, `l_1(u) = u`. -/
def ell {A : Type*} [CommRing A] (y : Bool) (u : A) : A := if y then u else 1 - u

/-- The expanded row form `loc + Σ_Z c_Z · Z`. -/
noncomputable def rowPoly {R 𝓩 : Type*} [CommRing R] [Fintype 𝓩]
    (loc : R) (c : 𝓩 → R) : MvPolynomial 𝓩 R :=
  MvPolynomial.C loc + ∑ z, MvPolynomial.C (c z) * MvPolynomial.X z

/-- Weighted degree `Σ_Z w_Z γ_Z` of a mode monomial. -/
noncomputable def wdeg {𝓩 : Type*} (wt : 𝓩 → ℕ) (γ : 𝓩 →₀ ℕ) : ℕ :=
  Finsupp.weight wt γ

/-! ## Private definitional bridges to `GrhConsequences` -/

private lemma factorFuel_eq (spf : ℕ → ℕ) :
    ∀ fuel N, factorFuel spf fuel N = PrimRoot.factorFuel spf fuel N
  | 0, _ => rfl
  | fuel + 1, N => by
    simp only [factorFuel, PrimRoot.factorFuel, factorFuel_eq spf fuel]

private lemma oracleCalls_eq (spf : ℕ → ℕ) :
    ∀ fuel N, oracleCalls spf fuel N = PrimRoot.oracleCalls spf fuel N
  | 0, _ => rfl
  | fuel + 1, N => by
    simp only [oracleCalls, PrimRoot.oracleCalls, oracleCalls_eq spf fuel]

private lemma factorize_eq_lib (spf : ℕ → ℕ) (N : ℕ) :
    factorize spf N = PrimRoot.factorize spf N :=
  factorFuel_eq spf _ N

private lemma primRoot_eq_lib (spf : ℕ → ℕ) (p B : ℕ) :
    primRoot spf p B = PrimRoot.primRoot spf p B := by
  have hw : witnessOr1 = PrimRoot.witnessOr1 := rfl
  simp only [primRoot, PrimRoot.primRoot, factorize_eq_lib, hw]

private lemma parityStep_eq_lib {n : ℕ} (S : Finset (Fin n → Bool)) (k : ℕ) (p : Fin n → Bool) :
    parityStep S k p = Eprint3020.ParityDescent.step S k p := by
  unfold parityStep Eprint3020.ParityDescent.step parityCnt Eprint3020.ParityDescent.cnt
    parityPin Eprint3020.ParityDescent.pin
  congr!

private lemma parityDescend_eq_lib {n : ℕ} (S : Finset (Fin n → Bool)) :
    ∀ k, parityDescend S k = Eprint3020.ParityDescent.descend S k
  | 0 => rfl
  | k + 1 => by
    simp only [parityDescend, Eprint3020.ParityDescent.descend, parityDescend_eq_lib S k,
      parityStep_eq_lib]

private lemma bachBound21_eq_lib : bachBound21 = PrimRoot.bachBound21 := rfl
private lemma subgroupScanBound_eq_lib : subgroupScanBound = PrimRoot.subgroupScanBound := rfl
private lemma bachBoundWeak_eq_lib : bachBoundWeak = PrimRoot.bachBoundWeak := rfl

/-! ## Challenge theorem statements (20 declarations, all discharged) -/

/-- **1. Unconditional finite commutative group theorem for Bach's primitive-root construction.** -/
theorem orderOf_prod_witnesses_of_factorization {G : Type*} [CommGroup G] [Fintype G]
    (F : Finset ℕ) (e : ℕ → ℕ) (hF : ∀ ℓ ∈ F, ℓ.Prime) (he : ∀ ℓ ∈ F, 0 < e ℓ)
    (hprod : ∏ ℓ ∈ F, ℓ ^ e ℓ = Fintype.card G)
    (a : ℕ → G) (ha : ∀ ℓ ∈ F, a ℓ ^ (Fintype.card G / ℓ) ≠ 1) :
    orderOf (∏ ℓ ∈ F, a ℓ ^ (Fintype.card G / ℓ ^ e ℓ)) = Fintype.card G :=
  PrimRoot.orderOf_prod_witnesses_of_factorization F e hF he hprod a ha

/-- **2. Unconditional correctness of `primRoot spf p B` whenever every scan succeeds below `B`.** -/
theorem primRoot_orderOf {p : ℕ} [Fact p.Prime]
    (spf : ℕ → ℕ) (hspf : ∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac)
    (B : ℕ) (hB : ∀ ℓ ∈ (p - 1).primeFactors,
      ∃ a, 2 ≤ a ∧ a < B ∧ (a : ZMod p) ≠ 0 ∧ (a : ZMod p) ^ ((p - 1) / ℓ) ≠ 1) :
    orderOf ((primRoot spf p B : ℕ) : ZMod p) = p - 1 := by
  rw [primRoot_eq_lib]
  exact PrimRoot.primRoot_orderOf spf hspf B hB

/-- **3. Unconditional correctness of the full-scan algorithm `primRoot spf p p`.** -/
theorem primRoot_orderOf_full {p : ℕ} [Fact p.Prime]
    (spf : ℕ → ℕ) (hspf : ∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) :
    orderOf ((primRoot spf p p : ℕ) : ZMod p) = p - 1 := by
  rw [primRoot_eq_lib]
  exact PrimRoot.primRoot_orderOf_full spf hspf

/-- **4. Oracle-call accounting instantiated with Rudich–Rousseau's Theorem 1.** -/
theorem RR_factorize_cost_bits (hRR : RRTheorem1) :
    ∃ M : Turing.TM2ComputableInTime Computability.encodeNat Computability.encodeNat Nat.minFac,
      (∀ k, Finite (M.tm.Γ k)) ∧ ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ N,
        ((oracleCalls Nat.minFac (Nat.log 2 N) N).map
            (fun m => M.time (Computability.encodeNat m).length)).sum
          ≤ Nat.log 2 N * (C * 2 ^ (Nat.size N / k)) := by
  simpa only [oracleCalls_eq] using PrimRoot.RR_factorize_cost_bits hRR

/-- **5. Conditional deterministic primitive root (Bach 1997 Lemma 2.1 form).** -/
theorem deterministic_primRoot_bach
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : DirichletLNonvanishingRightOfHalf → ∃ A : ℝ, BachLemma21 A) :
    ∃ A : ℝ, ∀ (p : ℕ) [Fact p.Prime] (spf : ℕ → ℕ),
      (∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) →
        orderOf ((primRoot spf p (bachBound21 A p) : ℕ) : ZMod p) = p - 1 ∧
        (factorize spf (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) ∧
        (oracleCalls spf (Nat.log 2 (p - 1)) (p - 1)).length ≤ Nat.log 2 (p - 1) := by
  simpa only [primRoot_eq_lib, factorize_eq_lib, oracleCalls_eq, bachBound21_eq_lib] using
    PrimRoot.deterministic_primRoot_bach hGRH hA

/-- **6. Conditional deterministic primitive root (subgroup-bound form).** -/
theorem deterministic_primRoot_subgroup {C : ℝ}
    (hGRH : DirichletLNonvanishingRightOfHalf) (hB : BachFromGRH C) :
    ∀ (p : ℕ) [Fact p.Prime] (spf : ℕ → ℕ),
      (∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) →
        orderOf ((primRoot spf p (subgroupScanBound C p) : ℕ) : ZMod p) = p - 1 ∧
        (factorize spf (p - 1)).toFinset.card ≤ Nat.log 2 (p - 1) ∧
        (oracleCalls spf (Nat.log 2 (p - 1)) (p - 1)).length ≤ Nat.log 2 (p - 1) := by
  simpa only [primRoot_eq_lib, factorize_eq_lib, oracleCalls_eq, subgroupScanBound_eq_lib] using
    PrimRoot.deterministic_primRoot_subgroup hGRH hB

/-- **7. Conditional deterministic primitive root (two-step skeleton form).** -/
theorem deterministic_primRoot_of_skeleton
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hStepA : GRHtoLogDerivBound) (hStepBC : LogDerivToSmoothed) :
    ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime] (spf : ℕ → ℕ),
      (∀ m, 2 ≤ m → m ≤ p - 1 → spf m = m.minFac) →
        orderOf ((primRoot spf p (bachBoundWeak C p) : ℕ) : ZMod p) = p - 1 := by
  simpa only [primRoot_eq_lib, bachBoundWeak_eq_lib] using
    PrimRoot.deterministic_primRoot_of_skeleton hGRH hStepA hStepBC

/-- **8. Unconditional Miller (1976) group-theoretic reduction: strong liars lie in a proper subgroup.** -/
theorem strongLiars_le_proper_subgroup (n s d : ℕ) (hn : 1 < n) (hodd : Odd n)
    (hnp : ¬ n.Prime) (hsd : n - 1 = 2 ^ s * d) (hd : Odd d) :
    ∃ H : Subgroup (ZMod n)ˣ, H ≠ ⊤ ∧
      ∀ a : (ZMod n)ˣ, IsStrongLiar n s d (a : ZMod n) → a ∈ H :=
  Miller.strongLiars_le_proper_subgroup n s d hn hodd hnp hsd hd

/-- **9. Unit-form subgroup bound implies Bach 1990 Theorem 2 subgroup bound.** -/
theorem bachSubgroupBound_of_unit {C : ℝ} (h : UnitSubgroupBound C) : BachSubgroupBound C :=
  Miller.bachSubgroupBound_of_unit h

/-- **10. Conditional small Miller witness (`≤ 2 (log n)²`) from GRH + `BachFromGRH 2`.** -/
theorem miller_witness_of_grh (hGRH : DirichletLNonvanishingRightOfHalf)
    (hBach : BachFromGRH 2) (n : ℕ) (hn : 1 < n) (hodd : Odd n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ 2 * Real.log n ^ 2 ∧ IsMillerWitness n (a : ZMod n) :=
  Miller.miller_witness_of_grh hGRH hBach n hn hodd hnp

/-- **11. Conditional small Miller witness from GRH + `SmoothedPsiBound`.** -/
theorem miller_witness_of_grh_smoothed (hGRH : DirichletLNonvanishingRightOfHalf)
    (hAn : DirichletLNonvanishingRightOfHalf → ∃ C : ℝ, SmoothedPsiBound C) :
    ∃ C : ℝ, ∀ n : ℕ, 1 < n → Odd n → ¬ n.Prime →
      ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ 16 * C ^ 2 * Real.log n ^ 2 + 1 ∧
        IsMillerWitness n (a : ZMod n) :=
  Miller.miller_witness_of_grh_smoothed hGRH hAn

/-- **12. ePrint 2026/3020 Lemma 4.4(a) algebraic core: cardinality of an affine coset update.** -/
theorem coset_update_lemma_4_4_a {M N : ℕ} [NeZero M] {ι : Type*} [Fintype ι]
    (x0 : Fin N → ℤ) (b : ι → Fin N → ℤ) (a : Fin N → ℤ) (c0 : ZMod M)
    (hne : (update M x0 b a c0).Nonempty) :
    Nat.card (update M x0 b a c0) * M = Nat.card (coset M x0 b) * gstar M b a :=
  Eprint3020.CosetUpdate.lemma_4_4_a x0 b a c0 hne

/-- **13. ePrint 2026/3020 Lemma 4.4(b) algebraic core: halving on congruence violation.** -/
theorem coset_update_lemma_4_4_b {M N : ℕ} [NeZero M] {ι : Type*} [Fintype ι]
    (x0 : Fin N → ℤ) (b : ι → Fin N → ℤ) (a : Fin N → ℤ) (c0 : ZMod M)
    (hne : (update M x0 b a c0).Nonempty)
    (hviol : phi M a (red M N x0) ≠ c0) :
    gstar M b a < M ∧ 2 * Nat.card (update M x0 b a c0) ≤ Nat.card (coset M x0 b) :=
  Eprint3020.CosetUpdate.lemma_4_4_b x0 b a c0 hne hviol

/-- **14. ePrint 2026/3020 Proposition 4.1: soundness of fixed-shift discrete-log certification.** -/
theorem fixed_shift_prop_4_1 {G : Type*} [AddCommGroup G] {M : ℕ} [NeZero M] {T : Type*} {N : ℕ}
    (P : G) (hord : addOrderOf P = M) (hgen : ∀ g : G, ∃ t : ℕ, t • P = g)
    (A : Fin N → G) (jP : Fin N) (hAP : A jP = P)
    (val : T → G) (cnt : T → Fin N → ℕ) (U : Fin N → T) (hU : ∀ j, val (U j) = A j)
    (hcover : ∀ g : G, ∃ X : T, val X = g)
    (y : Fin N → ZMod M)
    (h41P : y jP = 1) (h41 : ∀ j, y j = ∑ i, (cnt (U j) i : ZMod M) * y i)
    (h42 : ∀ X Y : T, val Y = val X + P →
      (∑ i, (cnt Y i : ZMod M) * y i) - (∑ i, (cnt X i : ZMod M) * y i) = 1) :
    ∀ j, (y j).val • P = A j ∧ ∀ lam : ZMod M, lam.val • P = A j → y j = lam :=
  Eprint3020.FixedShift.prop_4_1 P hord hgen A jP hAP val cnt U hU hcover y h41P h41 h42

/-- **15. ePrint 2026/3020 Lemma 3.2: `E[Φ] ≤ 373/336 < 64/57` and `> 7/8` coverage.** -/
theorem coverage_lemma_3_2 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B : Type*} [Fintype B] [Nonempty B] {m : ℕ}
    (Ω : Finset G) (F : Fin m → B → Finset G) (θ : ℝ)
    (h : HashHyp Ω F θ) (hθ : 0 < θ) (hΩ : Ω.Nonempty)
    (hmq : 4096 * (m : ℝ) ≤ Ω.card * θ)
    (hμg : 16 * (Fintype.card G : ℝ) ≤ (Ω.card * θ) ^ m)
    (hgn : (Fintype.card G : ℝ) / Ω.card ≤ 64 / 63) :
    avg (fun s : Fin m → B => Phi (dF (fun i => F i (s i))) ((Ω.card * θ) ^ m)) ≤ 373 / 336 ∧
    (373 / 336 : ℝ) < 64 / 57 ∧
    ∃ s : Fin m → B, Phi (dF (fun i => F i (s i))) ((Ω.card * θ) ^ m) ≤ 373 / 336 ∧
      (7 / 8 : ℝ) * Fintype.card G <
        ((Fintype.piFinset (fun i => F i (s i))).image (fun A => ∑ i, A i)).card ∧
      ∀ X : G, ∃ A ∈ Fintype.piFinset (fun i => F i (s i)),
        ∃ A' ∈ Fintype.piFinset (fun i => F i (s i)), ∑ i, (A i + A' i) = X :=
  Eprint3020.Coverage.lemma_3_2 Ω F θ ⟨h.1, h.2.1, h.2.2⟩ hθ hΩ hmq hμg hgn

/-- **16. Bézout combination extracting `d • P = Q` from two coprime relations.** -/
theorem bezout_combine {G : Type*} [AddCommGroup G]
    (M : ℕ) (hM : ∀ g : G, (M : ℤ) • g = 0) (P Q : G) (U₁ V₁ U₂ V₂ : ℤ)
    (h₁ : U₁ • P + V₁ • Q = 0) (h₂ : U₂ • P + V₂ • Q = 0)
    (hgcd : Int.gcd (Int.gcd V₁ V₂ : ℤ) (M : ℤ) = 1) :
    let g := (Int.gcd V₁ V₂ : ℤ)
    let s := Int.gcdA g (M : ℤ)
    let a := s * Int.gcdA V₁ V₂
    let c := s * Int.gcdB V₁ V₂
    (-a * U₁ - c * U₂) • P = Q :=
  Eprint3020.Bezout.bezout_combine M hM P Q U₁ V₁ U₂ V₂ h₁ h₂ hgcd

/-- **17. Equal fibre cardinality for a primitive linear form mod `M`.** -/
theorem primitive_form_fiber_card {M : ℕ} [NeZero M] {n : ℕ}
    (w : Fin n → ℤ) (hw : univ.gcd w = 1) (t : ZMod M) :
    (univ.filter fun v : Fin n → ZMod M => phi M w v = t).card * M = M ^ n :=
  Eprint3020.Bezout.primitive_form_fiber_card w hw t

/-- **18. Greedy parity descent recovers a witness when `#S` is odd.** -/
theorem parity_descent_mem {n : ℕ} (S : Finset (Fin n → Bool)) (hS : Odd #S) :
    parityDescend S n ∈ S := by
  rw [parityDescend_eq_lib]
  exact Eprint3020.ParityDescent.descend_mem S hS

/-- **19. Finite non-asymptotic second-moment isolation lower bound.** -/
theorem second_moment_main_A {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {S : Type*} [Fintype S] {m : ℕ}
    (Ω : Finset G) (F : Fin m → S → Finset G)
    (hF : ∀ i s, F i s ⊆ Ω) [Nonempty S] (θ : ℝ) (hθ : 0 ≤ θ) (hm : 1 ≤ m)
    (hn : 1 ≤ Ω.card)
    (H1 : ∀ i, ∀ A ∈ Ω, ((univ.filter fun s => A ∈ F i s).card : ℝ) = θ * Fintype.card S)
    (H2 : ∀ i, ∀ A ∈ Ω, ∀ B ∈ Ω, A ≠ B →
      ((univ.filter fun s => A ∈ F i s ∧ B ∈ F i s).card : ℝ) ≤ θ ^ 2 * Fintype.card S)
    (R : G) :
    smProb (fun s : Fin m → S => smX F R s = 1)
      ≥ smSol Ω m R * θ ^ m
        - ((Ω.card * θ) ^ m * ((Ω.card * θ + 1) ^ m - 1)) / (Ω.card : ℝ) ^ 2 :=
  Eprint3020.SecondMoment.main_A Ω F hF θ hθ hm hn H1 H2 R

/-- **20. ePrint 2026/3020 Lemma 5.1(ii) algebraic core: pointwise ring-generic recombination.** -/
theorem recombination_lemma51_ii {R : Type*} [CommRing R]
    {G : Type*} [Fintype G] [DecidableEq G]
    (S : G → Type*) [∀ g, Fintype (S g)] [∀ g, DecidableEq (S g)]
    (Eb : G → Type*) (w : (g : G) → Eb g → S g → R)
    {Z : Type*} [Fintype Z] [DecidableEq Z]
    (tgt src : Z → G) (Lsub : Z → (g : G) → S g → R)
    (Rw : G → Type*) [∀ g, Fintype (Rw g)]
    (yb : (g : G) → Rw g → S g → Bool)
    (loc : (g : G) → Rw g → S g → R)
    (coef : (g : G) → Rw g → {z : Z // tgt z = g} → R)
    (J I : Ideal R) (wt : Z → ℕ) (p : ℕ) (hJI : J ^ p ≤ I)
    (hc : ∀ g x z, coef g x z ∈ J ^ wt z.1)
    (rf : ((g : G) → S g) → (g : G) → Rw g → R)
    (hrf : ∀ σ g x, rf σ g x - (loc g x (σ g) +
      ∑ z : {z : Z // tgt z = g}, coef g x z * Lsub z.1 (src z.1) (σ (src z.1))) ∈ I)
    (η : (g : G) → Eb g) :
    let Q : (g : G) → S g → MvPolynomial {z : Z // tgt z = g} R :=
      fun g s => ∏ x : Rw g, ell (yb g x s) (rowPoly (loc g x s) (coef g x))
    let Bset : (g : G) → Finset ({z : Z // tgt z = g} →₀ ℕ) :=
      fun g => Finset.univ.biUnion fun s => (Q g s).support
    let expo : ((g : G) → ({z : Z // tgt z = g} →₀ ℕ)) → Z → ℕ :=
      fun β z => β (tgt z) ⟨z, rfl⟩
    let child : (g : G) → ((g : G) → ({z : Z // tgt z = g} →₀ ℕ)) → Eb g → R :=
      fun g β e => ∑ s : S g, w g e s * (Q g s).coeff (β g) *
        ∏ z ∈ Finset.univ.filter (fun z => src z = g), Lsub z g s ^ expo β z
    let wtot : ((g : G) → ({z : Z // tgt z = g} →₀ ℕ)) → ℕ :=
      fun β => ∑ g, wdeg (fun z : {z : Z // tgt z = g} => wt z.1) (β g)
    let Fnode : R :=
      ∑ σ : ((g : G) → S g),
        (∏ g, w g (η g) (σ g)) * ∏ g, ∏ x, ell (yb g x (σ g)) (rf σ g x)
    Fnode - ∑ β ∈ (Fintype.piFinset Bset).filter (fun β => wtot β < p),
        ∏ g, child g β (η g) ∈ I :=
  let N : Eprint3020.Recombination.NodeData R :=
    { G := G, S := S, Eb := Eb, w := w, Z := Z, tgt := tgt, src := src,
      Lsub := Lsub, Rw := Rw, yb := yb, loc := loc, coef := coef }
  N.lemma51_ii J I wt p hJI hc rf hrf η

end GrhConsequences.Challenge
