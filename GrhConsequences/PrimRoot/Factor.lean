module

public import Mathlib

@[expose] public section

/-!
# Complete factorization from a smallest-prime-factor oracle

`factorFuel spf fuel N` calls the oracle `spf` and divides out the prime it returns, at most
`fuel` times.  If `spf` agrees with `Nat.minFac` on `[2, N]` (Rudich–Rousseau's machine computes
exactly `Nat.minFac`) and `fuel ≥ Nat.log 2 N`, the output is Mathlib's `Nat.primeFactorsList N`;
hence the factors multiply to `N` and are all prime.  The oracle is called at most
`Nat.log 2 N` times, each time on an input `≤ N` (so of at most as many bits as `N`).
-/

namespace PrimRoot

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

/-- The factorization is exactly the oracle's answers on the inputs listed by `oracleCalls`.
So `oracleCalls` is the list of oracle queries that `factorFuel` needs. (The recursion of
`factorFuel` mentions `spf N` twice per step; the cost accounting charges one query per step,
that is, it assumes an implementation that reuses the answer.) -/
theorem factorFuel_eq_map_oracleCalls (spf : ℕ → ℕ) :
    ∀ fuel N, factorFuel spf fuel N = (oracleCalls spf fuel N).map spf := by
  intro fuel
  induction fuel with
  | zero => intro N; simp [factorFuel, oracleCalls]
  | succ fuel ih =>
    intro N
    by_cases h : N ≤ 1
    · simp [factorFuel, oracleCalls, h]
    · simp [factorFuel, oracleCalls, h, ih]

theorem factorize_eq_map_oracleCalls (spf : ℕ → ℕ) (N : ℕ) :
    factorize spf N = (oracleCalls spf (Nat.log 2 N) N).map spf :=
  factorFuel_eq_map_oracleCalls spf _ N

lemma primeFactorsList_of_two_le {N : ℕ} (hN : 2 ≤ N) :
    N.primeFactorsList = N.minFac :: (N / N.minFac).primeFactorsList := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  rw [Nat.primeFactorsList]

lemma log_div_minFac_lt {N : ℕ} (hN : 2 ≤ N) : Nat.log 2 (N / N.minFac) < Nat.log 2 N := by
  have hq : 2 ≤ N.minFac := (Nat.minFac_prime (by omega)).two_le
  have h1 : N / N.minFac ≤ N / 2 := Nat.div_le_div_left hq (by norm_num)
  have h2 : Nat.log 2 (N / N.minFac) ≤ Nat.log 2 (N / 2) := Nat.log_mono_right h1
  rw [Nat.log_div_base] at h2
  have h3 : 0 < Nat.log 2 N := Nat.log_pos (by norm_num) hN
  omega

/-- **Correctness of the oracle factorization.** -/
theorem factorFuel_eq_primeFactorsList (spf : ℕ → ℕ) :
    ∀ (fuel N : ℕ), (∀ m, 2 ≤ m → m ≤ N → spf m = m.minFac) → 1 ≤ N → Nat.log 2 N ≤ fuel →
      factorFuel spf fuel N = N.primeFactorsList := by
  intro fuel
  induction fuel with
  | zero =>
    intro N _ hN hlog
    have : N < 2 := by
      by_contra h
      have := Nat.log_pos (b := 2) (by norm_num) (by omega : 2 ≤ N)
      omega
    interval_cases N
    simp [factorFuel]
  | succ fuel ih =>
    intro N hspf hN hlog
    by_cases h1 : N ≤ 1
    · have : N = 1 := by omega
      subst this; simp [factorFuel]
    · have hN2 : 2 ≤ N := by omega
      have hq := hspf N hN2 le_rfl
      simp only [factorFuel, h1, ite_false, hq]
      rw [primeFactorsList_of_two_le hN2]
      congr 1
      apply ih
      · intro m hm2 hm
        exact hspf m hm2 (le_trans hm (Nat.div_le_self _ _))
      · exact Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_pos N)
      · have := log_div_minFac_lt hN2
        omega

theorem factorize_eq (spf : ℕ → ℕ) {N : ℕ} (hN : 1 ≤ N)
    (hspf : ∀ m, 2 ≤ m → m ≤ N → spf m = m.minFac) :
    factorize spf N = N.primeFactorsList :=
  factorFuel_eq_primeFactorsList spf _ N hspf hN le_rfl

theorem factorize_prod (spf : ℕ → ℕ) {N : ℕ} (hN : 1 ≤ N)
    (hspf : ∀ m, 2 ≤ m → m ≤ N → spf m = m.minFac) :
    (factorize spf N).prod = N := by
  rw [factorize_eq spf hN hspf]; exact Nat.prod_primeFactorsList (by omega)

theorem factorize_prime (spf : ℕ → ℕ) {N : ℕ} (hN : 1 ≤ N)
    (hspf : ∀ m, 2 ≤ m → m ≤ N → spf m = m.minFac) :
    ∀ q ∈ factorize spf N, q.Prime := by
  rw [factorize_eq spf hN hspf]; exact fun q hq => Nat.prime_of_mem_primeFactorsList hq

/-! ### Call accounting -/

theorem oracleCalls_length_le (spf : ℕ → ℕ) : ∀ fuel N, (oracleCalls spf fuel N).length ≤ fuel := by
  intro fuel; induction fuel with
  | zero => intro N; simp [oracleCalls]
  | succ fuel ih =>
    intro N; unfold oracleCalls
    split_ifs
    · simp
    · simpa using ih _

theorem oracleCalls_le (spf : ℕ → ℕ) : ∀ fuel N, ∀ m ∈ oracleCalls spf fuel N, m ≤ N := by
  intro fuel; induction fuel with
  | zero => intro N; simp [oracleCalls]
  | succ fuel ih =>
    intro N m hm; unfold oracleCalls at hm
    split_ifs at hm
    · simp at hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact le_rfl
      · exact le_trans (ih _ m hm) (Nat.div_le_self _ _)

/-- One oracle call per output factor. -/
theorem oracleCalls_length_eq (spf : ℕ → ℕ) :
    ∀ fuel N, (oracleCalls spf fuel N).length = (factorFuel spf fuel N).length := by
  intro fuel; induction fuel with
  | zero => intro N; simp [oracleCalls, factorFuel]
  | succ fuel ih =>
    intro N; unfold oracleCalls factorFuel
    split_ifs
    · simp
    · simp [ih]

/-- **Cost lemma.**  If one oracle call on input `m` costs at most `T (len m)`, with `T` and the
input length `len` monotone, then the total oracle cost of `factorize` on `N` is at most
`Nat.log 2 N * T (len N)`.  (Division steps are extra, polynomial in the bit length.) -/
theorem factorize_oracle_cost (spf : ℕ → ℕ) (T len : ℕ → ℕ) (hT : Monotone T)
    (hlen : Monotone len) (N : ℕ) :
    ((oracleCalls spf (Nat.log 2 N) N).map (fun m => T (len m))).sum ≤ Nat.log 2 N * T (len N) := by
  calc ((oracleCalls spf (Nat.log 2 N) N).map (fun m => T (len m))).sum
      ≤ ((oracleCalls spf (Nat.log 2 N) N).map (fun _ => T (len N))).sum := by
        apply List.sum_le_sum
        intro m hm
        exact hT (hlen (oracleCalls_le spf _ N m hm))
    _ = (oracleCalls spf (Nat.log 2 N) N).length * T (len N) := by simp
    _ ≤ Nat.log 2 N * T (len N) :=
        Nat.mul_le_mul_right _ (oracleCalls_length_le spf _ N)

/-! ### Rudich–Rousseau's Theorem 1, as a hypothesis

`Factoring.subexponentialRate` from their `Challenge.lean`, restated against Mathlib's TM2
model, with their `FactorsWithin` unfolded. Upstream, the finiteness of the stack alphabets
sits inside `∀ k, ∃ C`; here it is pulled out in front (equivalent, since it does not depend on
`k`; `GrhBridge.rrTheorem1` proves this form from theirs). We do not import their
repository here; this is an explicit hypothesis. -/

open Turing Computability in
/-- Rudich–Rousseau Theorem 1 (`subexponentialRate`), as a `Prop`. -/
def RRTheorem1 : Prop :=
  ∃ M : TM2ComputableInTime encodeNat encodeNat Nat.minFac,
    (∀ k, Finite (M.tm.Γ k)) ∧ ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ n, M.time n ≤ C * 2 ^ (n / k)

/-- Under RR Theorem 1, for every `k ≥ 1` there is `C` such that the oracle part of the
complete factorization of `N`, measured in machine steps with inputs of length `len m`
(any monotone upper bound on the encoding length, e.g. `Nat.size`), costs at most
`log₂ N · C · 2^(len N / k)`. -/
theorem RR_factorize_cost (hRR : RRTheorem1) (len : ℕ → ℕ) (hlen : Monotone len)
    (henc : ∀ m, (Computability.encodeNat m).length ≤ len m) :
    ∃ M : Turing.TM2ComputableInTime Computability.encodeNat Computability.encodeNat Nat.minFac,
      (∀ k, Finite (M.tm.Γ k)) ∧ ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ N,
        ((oracleCalls Nat.minFac (Nat.log 2 N) N).map
            (fun m => M.time (Computability.encodeNat m).length)).sum
          ≤ Nat.log 2 N * (C * 2 ^ (len N / k)) := by
  obtain ⟨M, hfin, hM⟩ := hRR
  refine ⟨M, hfin, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := hM k hk
  refine ⟨C, fun N => ?_⟩
  have hmono : Monotone (fun n => C * 2 ^ (n / k)) := by
    intro a b hab
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right hab))
  calc ((oracleCalls Nat.minFac (Nat.log 2 N) N).map
          (fun m => M.time (Computability.encodeNat m).length)).sum
      ≤ ((oracleCalls Nat.minFac (Nat.log 2 N) N).map (fun m => C * 2 ^ (len m / k))).sum := by
        apply List.sum_le_sum
        intro m _
        exact le_trans (hC _) (hmono (henc m))
    _ ≤ Nat.log 2 N * (C * 2 ^ (len N / k)) :=
        factorize_oracle_cost Nat.minFac (fun n => C * 2 ^ (n / k)) len hmono hlen N

/-- The binary encoding of `m` used by Rudich–Rousseau has exactly `Nat.size m` bits. -/
theorem encodePosNum_length (n : PosNum) : (Computability.encodePosNum n).length = n.natSize := by
  induction n with
  | one => rfl
  | bit0 n ih => simp [Computability.encodePosNum, PosNum.natSize, ih]
  | bit1 n ih => simp [Computability.encodePosNum, PosNum.natSize, ih]

theorem encodeNat_length (m : ℕ) : (Computability.encodeNat m).length = Nat.size m := by
  have : (Computability.encodeNat m).length = (m : Num).natSize := by
    unfold Computability.encodeNat
    cases (m : Num) with
    | zero => rfl
    | pos n => exact encodePosNum_length n
  rw [this, Num.natSize_to_nat, Num.to_of_nat]

/-- **Oracle-call accounting, instantiated with RR's time bound.**  Under RR Theorem 1 there is
a machine `M` computing `Nat.minFac`, with finite stack alphabets, such that for every `k ≥ 1`
there is `C` with:
the oracle steps of the complete factorization of `N` total at most
`log₂ N · C · 2^(b/k)`, where `b = Nat.size N` is the bit length of `N`.  The number of
oracle calls is at most `log₂ N < b`, each on an input of at most `b` bits. -/
theorem RR_factorize_cost_bits (hRR : RRTheorem1) :
    ∃ M : Turing.TM2ComputableInTime Computability.encodeNat Computability.encodeNat Nat.minFac,
      (∀ k, Finite (M.tm.Γ k)) ∧ ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ N,
        ((oracleCalls Nat.minFac (Nat.log 2 N) N).map
            (fun m => M.time (Computability.encodeNat m).length)).sum
          ≤ Nat.log 2 N * (C * 2 ^ (Nat.size N / k)) :=
  RR_factorize_cost hRR Nat.size (fun _ _ h => Nat.size_le_size h)
    (fun m => (encodeNat_length m).le)

end PrimRoot
