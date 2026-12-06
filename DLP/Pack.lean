/-
Copyright 2026 the DLP Path B workers.
Released under the Apache License 2.0 (compatible with Mathlib).

# DLP/Pack.lean — Module M4: the carry-safe Kronecker packing lemma

Formalization of `lem:pack` (§3.3, "Carry-safe Kronecker packing") of `bilinear.tex`
(deterministic discrete log, Path B).

The mathematical content, in the paper's notation: the packed integer `Z(I)` is
the evaluation at the radix `R = 2^s`, `s = 1 + 2b + k·⌈log₂ C⌉`, of a polynomial
`P_I ∈ ℕ[T]` of degree at most `d_*` with every coefficient `≤ M²·C^k < R/2`
(using `M < 2^b` and `C^k ≤ 2^{k·⌈log₂ C⌉}`).  Hence the base-`R` digits of
`Z(I)` — leading zeros included — are exactly the coefficients of `P_I` ("no
carry contamination"), the count is recovered exactly as `Z(I) % R`, and
`Z(I) < 2^B` for `B = 1 + (d_*+1)·s`, matching the strict entry bound
`|·| < 2^B` (with `1 ≤ B`) of `eth`'s `Net.Is`.

We prove:
* uniqueness of base-`R` digit vectors (`ofDigits_inj`);
* exact packing: the base-`R` digits of `P(R)` are the coefficients of `P`
  (`digits_eval`, `digits_getElem`, `coeff_of_packed`, `packed_count`);
* the packing bound `M²·C^k < R/2` (`mul_lt_half_packR`) and the master packing
  theorem `pack`: coefficient bound, exact digit extraction, and the bit bound
  `B = 1 + (d+1)·s` for the packed integer and every entry (`pack_bit_bound`,
  `pack_entry_bound`);
* exact field extraction: reducing the packed polynomial mod `p` and then
  evaluating at the root of `f` (i.e. in `AdjoinRoot f`) gives exactly the field
  sum `S(I)` (`pack_field`);
* the signed/centered variant: a nonzero `ℤ[T]` polynomial with all coefficients
  of absolute value `< R` has `P(R) ≠ 0`, so centered decoding is unique
  (`eval_ne_zero_of_coeff_lt`, `eval_inj_of_coeff_two_lt`), and a `ℤ[T]`
  polynomial with coefficients in `[0, R)` packs and unpacks exactly
  (`digits_eval_int`).

Everything is proved from Mathlib alone: no `sorry`, no `admit`, no custom axioms.
-/
module

public import Mathlib

@[expose] public section

namespace DLP

/-! ## The radix `R = 2^s` -/

/-- Ceiling of the base-2 logarithm.  For powers of two this is one more than
the exact ceiling (e.g. `ceilLog2 4 = 3`); the paper's `⌈log₂ C⌉` is `≤` this
value, so every bound proved with `ceilLog2` also holds verbatim for the
paper's `s = 1 + 2b + k·⌈log₂ C⌉`. -/
def ceilLog2 (C : ℕ) : ℕ := if C ≤ 1 then 0 else Nat.log2 C + 1

lemma le_two_pow_ceilLog2 (C : ℕ) : C ≤ 2 ^ ceilLog2 C := by
  by_cases hC : C ≤ 1
  · simp only [ceilLog2, ite_eq_left hC]
    have : (2:ℕ) ^ 0 = 1 := by norm_num
    omega
  · simp only [ceilLog2, ite_eq_right hC]
    have hC' : 0 < C := by omega
    exact (Nat.log2_lt (n := C) (k := Nat.log2 C + 1) hC'.ne').mp (by omega) |>.le

/-- `s = 1 + 2b + k·⌈log₂ C⌉` (with the harmless slack of `ceilLog2`): `2b` bits
for `M²`, `k·⌈log₂ C⌉` bits for `C^k`, and one extra bit so that every
coefficient is `< R/2`. -/
def packS (b k C : ℕ) : ℕ := 1 + 2 * b + k * ceilLog2 C

/-- The packing radix `R = 2 ^ packS b k C`. -/
def packR (b k C : ℕ) : ℕ := 2 ^ packS b k C

lemma one_le_packS (b k C : ℕ) : 1 ≤ packS b k C := by
  simp only [packS]
  omega

lemma one_lt_packR (b k C : ℕ) : 1 < packR b k C := by
  have h1 : (2:ℕ) ^ 1 ≤ packR b k C := by
    refine Nat.pow_le_pow_right (by decide) ?_
    have := one_le_packS b k C
    omega
  have h2 : (2:ℕ) ^ 1 = 2 := by norm_num
  omega

lemma two_le_packR (b k C : ℕ) : 2 ≤ packR b k C := by
  have := one_lt_packR b k C
  omega

/-- `2^s = 2 · 2^(s-1)` for `s ≥ 1`. -/
lemma two_pow_succ_sub_one (s : ℕ) (hs : 1 ≤ s) : (2:ℕ) ^ s = 2 * 2 ^ (s - 1) := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hs
  subst ht
  rw [Nat.add_comm, Nat.pow_succ, Nat.add_sub_cancel, Nat.mul_comm]

/-- `R/2 = 2 ^ (s - 1)`. -/
lemma packR_div_two (b k C : ℕ) : packR b k C / 2 = 2 ^ (packS b k C - 1) := by
  rw [packR, two_pow_succ_sub_one _ (one_le_packS b k C),
    Nat.mul_div_cancel_left _ (by decide : (0:ℕ) < 2)]

/-- The key strict inequality `M²·C^k < R/2` of `lem:pack`, from `M < 2^b` and
`C^k ≤ 2^{k·⌈log₂ C⌉}`. -/
lemma mul_lt_half_packR (b k C M : ℕ) (hC : 1 ≤ C) (hM : M < 2 ^ b) :
    M * M * C ^ k < packR b k C / 2 := by
  have hCk : 0 < C ^ k := Nat.pow_pos (show (0:ℕ) < C by omega)
  have h1 : M * M * C ^ k < 2 ^ b * 2 ^ b * C ^ k := by
    rcases Nat.eq_zero_or_pos M with hm | hm
    · subst hm
      have hp : 0 < 2 ^ b * 2 ^ b * C ^ k := Nat.mul_pos (Nat.mul_pos
        (Nat.pow_pos (show (0:ℕ) < 2 by omega)) (Nat.pow_pos
          (show (0:ℕ) < 2 by omega))) hCk
      simpa using hp
    · calc M * M * C ^ k < 2 ^ b * M * C ^ k :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hM hm) hCk
      _ ≤ 2 ^ b * 2 ^ b * C ^ k := by
          refine Nat.mul_le_mul ?_ (le_rfl : C ^ k ≤ C ^ k)
          exact Nat.mul_le_mul (le_rfl : 2 ^ b ≤ 2 ^ b) (Nat.le_of_lt hM)
  have h2 : C ^ k ≤ 2 ^ (k * ceilLog2 C) := by
    rw [Nat.pow_mul']
    exact Nat.pow_le_pow_left (le_two_pow_ceilLog2 C) k
  have h3 : 2 ^ b * 2 ^ b * 2 ^ (k * ceilLog2 C) = packR b k C / 2 := by
    rw [← Nat.pow_add, ← Nat.pow_add, packR_div_two]
    congr 1
    simp only [packS]
    omega
  calc M * M * C ^ k < 2 ^ b * 2 ^ b * C ^ k := h1
    _ ≤ 2 ^ b * 2 ^ b * 2 ^ (k * ceilLog2 C) :=
        Nat.mul_le_mul (le_rfl : 2 ^ b * 2 ^ b ≤ 2 ^ b * 2 ^ b) h2
    _ = packR b k C / 2 := h3

/-- The paper's bit budget: `B = 1 + (d+1)·s` satisfies `1 ≤ B` (the `eth`
`Net.Is` side condition). -/
lemma packB_pos (b k C d : ℕ) : 1 ≤ 1 + (d + 1) * packS b k C := by omega

/-! ## Coefficient sums and evaluation bounds -/

/-- Sum of the coefficients of a polynomial with natural coefficients. -/
def coeffSum (P : Polynomial ℕ) : ℕ := ∑ i ∈ P.support, P.coeff i

lemma coeff_le_coeffSum (P : Polynomial ℕ) (i : ℕ) : P.coeff i ≤ coeffSum P := by
  by_cases hi : i ∈ P.support
  · refine Finset.single_le_sum (f := fun j => P.coeff j) (fun j _ => Nat.zero_le _) hi
  · rw [Polynomial.mem_support_iff] at hi
    rw [not_not.mp hi]
    exact Nat.zero_le _

/-- A geometric identity used to bound evaluations from above. -/
lemma geom_sub_one (R : ℕ) (hR : 2 ≤ R) (m : ℕ) :
    (R - 1) * ∑ i ∈ Finset.range m, R ^ i + 1 = R ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ, Nat.mul_add]
    have h1 : (R - 1) * R ^ m + R ^ m = R ^ m * R := by
      have h2 : R ^ m ≤ R * R ^ m :=
        Nat.le_mul_of_pos_left (R ^ m) (show (0:ℕ) < R by omega)
      rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel h2, Nat.mul_comm]
    omega

/-- If every coefficient of `P` is `≤ B` with `2·B ≤ R` (the carry-safe regime),
then `P(R) < R^(d+1)` whenever `P` has degree `≤ d`. -/
lemma eval_lt_of_coeff_le (P : Polynomial ℕ) (R d B : ℕ) (hR : 2 ≤ R)
    (hB : ∀ i, P.coeff i ≤ B) (hBB : 2 * B ≤ R) (hd : P.natDegree ≤ d) :
    P.eval R < R ^ (d + 1) := by
  have h1 : P.eval R ≤ ∑ i ∈ Finset.range (d + 1), P.coeff i * R ^ i := by
    rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by omega)]
  have h2 : ∑ i ∈ Finset.range (d + 1), P.coeff i * R ^ i
      ≤ ∑ i ∈ Finset.range (d + 1), B * R ^ i :=
    Finset.sum_le_sum fun i _ => Nat.mul_le_mul (hB i) le_rfl
  have h3 : ∑ i ∈ Finset.range (d + 1), B * R ^ i
      = B * ∑ i ∈ Finset.range (d + 1), R ^ i := by rw [← Finset.mul_sum]
  have h4 : B * ∑ i ∈ Finset.range (d + 1), R ^ i
      ≤ (R - 1) * ∑ i ∈ Finset.range (d + 1), R ^ i :=
    Nat.mul_le_mul (show B ≤ R - 1 by omega) le_rfl
  have h5 := geom_sub_one R hR (d + 1)
  omega

/-! ## `Nat.ofDigits` / `Nat.digits` uniqueness -/

/-- The base-`R` value of a coefficient vector `c 0, …, c d` is the evaluation
of the corresponding polynomial at `R`. -/
lemma ofDigits_range_map (R : ℕ) (c : ℕ → ℕ) (d : ℕ) :
    Nat.ofDigits R ((List.range (d + 1)).map c)
      = ∑ i ∈ Finset.range (d + 1), c i * R ^ i := by
  induction d with
  | zero => simp [Nat.ofDigits_cons]
  | succ d ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, List.length_map,
      List.length_range, Finset.sum_range_succ, ih]
    simp [Nat.mul_comm]

/-- **Uniqueness of base-`R` representations.**  Digit vectors with all entries
strictly `< R` and nonzero last (most significant) entry are determined by
their value. -/
theorem ofDigits_inj (R : ℕ) (hR : 1 < R) (L₁ L₂ : List ℕ)
    (h₁ : ∀ x ∈ L₁, x < R) (h₂ : ∀ x ∈ L₂, x < R)
    (hn₁ : L₁ ≠ []) (hn₂ : L₂ ≠ [])
    (hz₁ : L₁.getLast hn₁ ≠ 0) (hz₂ : L₂.getLast hn₂ ≠ 0)
    (h : Nat.ofDigits R L₁ = Nat.ofDigits R L₂) : L₁ = L₂ := by
  rw [← Nat.digits_ofDigits R hR L₁ h₁ (fun _ => hz₁),
    ← Nat.digits_ofDigits R hR L₂ h₂ (fun _ => hz₂), h]

/-! ## Base-`R` digits of a polynomial evaluation -/

/-- The packed integer is nonzero whenever the packed polynomial is. -/
lemma eval_ne_zero_of_ne_zero (P : Polynomial ℕ) (R : ℕ) (hR : 1 < R) (hP : P ≠ 0) :
    P.eval R ≠ 0 := by
  have key : P.coeff P.natDegree * R ^ P.natDegree ≤ P.eval R := by
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.single_le_sum (f := fun i => P.coeff i * R ^ i)
      (fun i _ => Nat.zero_le _) (by simp)
  have hc : P.coeff P.natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  have hp : 0 < R ^ P.natDegree := Nat.pow_pos (show (0:ℕ) < R by omega)
  have hpos : 0 < P.coeff P.natDegree * R ^ P.natDegree :=
    Nat.mul_pos (Nat.pos_of_ne_zero hc) hp
  omega

/-- **Exact packing.**  If every coefficient of `P ∈ ℕ[T]` is `< R` (and `P ≠ 0`),
the base-`R` digits of `P(R)` are exactly the coefficients of `P`, least
significant first, leading zeros included: no carry contamination. -/
theorem digits_eval (R : ℕ) (hR : 1 < R) (P : Polynomial ℕ) (hP : P ≠ 0)
    (h : ∀ i, P.coeff i < R) :
    Nat.digits R (P.eval R) = (List.range (P.natDegree + 1)).map P.coeff := by
  have hval : Nat.ofDigits R ((List.range (P.natDegree + 1)).map P.coeff) = P.eval R := by
    rw [ofDigits_range_map, Polynomial.eval_eq_sum_range]
  have hmem : ∀ x ∈ (List.range (P.natDegree + 1)).map P.coeff, x < R := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact h i
  have hne : (List.range (P.natDegree + 1)).map P.coeff ≠ [] := by
    simp
  have hlast : ((List.range (P.natDegree + 1)).map P.coeff).getLast hne ≠ 0 := by
    rw [List.getLast_map, List.getLast_range (by simp : List.range (P.natDegree + 1) ≠ [])]
    rw [show (P.natDegree + 1 - 1 : ℕ) = P.natDegree by omega]
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  rw [← hval]
  exact Nat.digits_ofDigits R hR _ hmem (fun _ => hlast)

/-- The `i`-th base-`R` digit of `n` (least significant first) is `n / R^i % R`. -/
theorem digits_getD (R : ℕ) (hR : 1 < R) (n : ℕ) (i : ℕ) :
    (Nat.digits R n).getD i 0 = n / R ^ i % R := by
  induction i generalizing n with
  | zero =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · rw [Nat.digits_def' hR hn]
      simp
  | succ i ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · rw [Nat.digits_def' hR hn, List.getD_cons_succ, ih,
        Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- The `i`-th entry of the coefficient vector, as a digit. -/
lemma getD_range_map (c : ℕ → ℕ) (d i : ℕ) (hi : i < d + 1) :
    ((List.range (d + 1)).map c).getD i 0 = c i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
  simp
  exact hi

/-- **Exact unpacking.**  With all coefficients `< R`, coefficient `i` of `P` is
recovered arithmetically from the packed integer `Z = P(R)`: `cᵢ = Z / Rⁱ % R`. -/
theorem coeff_of_packed (R : ℕ) (hR : 1 < R) (P : Polynomial ℕ) (hP : P ≠ 0)
    (h : ∀ i, P.coeff i < R) (i : ℕ) :
    P.coeff i = P.eval R / R ^ i % R := by
  rcases le_or_gt i P.natDegree with hi | hi
  · have hd : (Nat.digits R (P.eval R)).length = P.natDegree + 1 := by
      rw [digits_eval R hR P hP h, List.length_map, List.length_range]
    have hget : (Nat.digits R (P.eval R)).getD i 0 = P.coeff i := by
      rw [digits_eval R hR P hP h, getD_range_map P.coeff P.natDegree i (by omega)]
    exact hget.symm.trans (digits_getD R hR (P.eval R) i)
  · have hz : P.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hi
    have hlt : P.eval R < R ^ i := by
      have h1 : P.eval R < R ^ (P.natDegree + 1) := by
        have h2 := Nat.lt_base_pow_length_digits (b := R) (m := P.eval R) hR
        rw [digits_eval R hR P hP h, List.length_map, List.length_range] at h2
        exact h2
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    rw [hz, Nat.div_eq_of_lt hlt, Nat.zero_mod]

/-- The count is the constant coefficient: `c = Z % R`. -/
theorem packed_count (R : ℕ) (hR : 1 < R) (P : Polynomial ℕ) (hP : P ≠ 0)
    (h : ∀ i, P.coeff i < R) :
    P.coeff 0 = P.eval R % R := by
  have := coeff_of_packed R hR P hP h 0
  simpa using this

/-! ## The packing lemma -/

/-- Weight data for the packing lemma: one weight polynomial (the product of at
most `k` on/off tables) per permitted pair, at most `M²` permitted pairs, each
of degree `≤ d` and coefficient sum `≤ C^k`. -/
structure PackData (b k C M d : ℕ) where
  /-- The permitted pairs. -/
  pairs : Finset (ℕ × ℕ)
  /-- The weight polynomial of each pair. -/
  W : ℕ × ℕ → Polynomial ℕ
  /-- At most `M²` permitted pairs. -/
  card_le : pairs.card ≤ M * M
  /-- Degree bound. -/
  deg_le : ∀ q ∈ pairs, (W q).natDegree ≤ d
  /-- Coefficient-sum bound. -/
  sum_le : ∀ q ∈ pairs, coeffSum (W q) ≤ C ^ k

/-- Coefficientwise bound for the packed polynomial. -/
lemma pack_coeff_bound (b k C M d : ℕ) (_hC : 1 ≤ C) (D : PackData b k C M d) (i : ℕ) :
    (∑ q ∈ D.pairs, D.W q).coeff i ≤ M * M * C ^ k := by
  rw [Polynomial.finsetSum_coeff]
  calc ∑ q ∈ D.pairs, (D.W q).coeff i
      ≤ ∑ q ∈ D.pairs, coeffSum (D.W q) := Finset.sum_le_sum fun q _ => coeff_le_coeffSum _ i
    _ ≤ D.pairs.card * C ^ k := by
        have h : ∀ q ∈ D.pairs, coeffSum (D.W q) ≤ C ^ k := fun q hq => D.sum_le q hq
        calc ∑ q ∈ D.pairs, coeffSum (D.W q)
            ≤ ∑ _q ∈ D.pairs, C ^ k := Finset.sum_le_sum h
          _ = D.pairs.card * C ^ k := by
              rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ M * M * C ^ k := Nat.mul_le_mul D.card_le le_rfl

/-- **Carry-safe bound.**  Every coefficient of the packed polynomial is
strictly below `R/2`. -/
theorem pack_carry_safe (b k C M d : ℕ) (hC : 1 ≤ C) (hM : M < 2 ^ b)
    (D : PackData b k C M d) (i : ℕ) :
    (∑ q ∈ D.pairs, D.W q).coeff i < packR b k C / 2 :=
  lt_of_le_of_lt (pack_coeff_bound b k C M d hC D i) (mul_lt_half_packR b k C M hC hM)

/-- **Master packing lemma (`lem:pack`).**  For `R = 2^s`, `s = 1 + 2b + k·⌈log₂C⌉`,
a family of at most `M²` weight polynomials of degree `≤ d` and coefficient sum
`≤ C^k`, with `M < 2^b`:
* every coefficient of the packed polynomial `P = ∑ W` is `< R/2`
  (no carry contamination),
* the base-`R` digits of `Z = P(R)` are exactly the coefficients of `P`
  (`cᵢ = Z / Rⁱ % R`, leading zeros included, count `= Z % R`),
* `Z < 2 ^ (1 + (d+1)·s)` and every entry `(W q)(R) < 2 ^ (1 + (d+1)·s)`,
  i.e. everything fits the strict bound `|·| < 2^B` with `B = 1 + (d+1)·s`,
  `1 ≤ B`. -/
theorem pack (b k C M d : ℕ) (hC : 1 ≤ C) (hM : M < 2 ^ b) (D : PackData b k C M d) :
    (∀ i, (∑ q ∈ D.pairs, D.W q).coeff i < packR b k C / 2) ∧
    (∀ i, (∑ q ∈ D.pairs, D.W q).coeff i
        = (∑ q ∈ D.pairs, D.W q).eval (packR b k C) / (packR b k C) ^ i % packR b k C) ∧
    ((∑ q ∈ D.pairs, D.W q).eval (packR b k C) < 2 ^ (1 + (d + 1) * packS b k C)) ∧
    (∀ q ∈ D.pairs, (D.W q).eval (packR b k C) < 2 ^ (1 + (d + 1) * packS b k C)) ∧
    (1 ≤ 1 + (d + 1) * packS b k C) := by
  refine ⟨pack_carry_safe b k C M d hC hM D, ?_, ?_, ?_, packB_pos b k C d⟩
  · by_cases hz : (∑ q ∈ D.pairs, D.W q) = 0
    · rw [hz]; simp
    · have hlt : ∀ i, (∑ q ∈ D.pairs, D.W q).coeff i < packR b k C := fun j =>
        lt_of_le_of_lt (pack_coeff_bound b k C M d hC D j)
          (lt_of_lt_of_le (mul_lt_half_packR b k C M hC hM) (Nat.div_le_self _ _))
      exact fun i => coeff_of_packed (packR b k C) (one_lt_packR b k C) _ hz hlt i
  · have hlt := mul_lt_half_packR b k C M hC hM
    rw [packR_div_two] at hlt
    have hev : packR b k C = 2 * 2 ^ (packS b k C - 1) := by
      rw [packR, two_pow_succ_sub_one _ (one_le_packS b k C)]
    have hBB : 2 * (M * M * C ^ k) ≤ packR b k C := by omega
    have h1 : (∑ q ∈ D.pairs, D.W q).eval (packR b k C) < (packR b k C) ^ (d + 1) := by
      refine eval_lt_of_coeff_le _ (packR b k C) d (M * M * C ^ k)
        (two_le_packR b k C) (pack_coeff_bound b k C M d hC D) hBB ?_
      exact Polynomial.natDegree_sum_le_of_forall_le D.pairs D.W (fun q hq => D.deg_le q hq)
    refine lt_of_lt_of_le h1 ?_
    have h2 : (packR b k C) ^ (d + 1) = 2 ^ (packS b k C * (d + 1)) := by
      rw [packR, Nat.pow_mul]
    rw [h2]
    have hle : packS b k C * (d + 1) ≤ 1 + (d + 1) * packS b k C := by
      rw [Nat.mul_comm]
      omega
    exact Nat.pow_le_pow_right (by decide) hle
  · intro q hq
    have hBB : 2 * C ^ k ≤ packR b k C := by
      have h1 : C ^ k ≤ 2 ^ (k * ceilLog2 C) := by
        rw [Nat.pow_mul']
        exact Nat.pow_le_pow_left (le_two_pow_ceilLog2 C) k
      have h2 : 2 ^ (k * ceilLog2 C) ≤ 2 ^ (packS b k C - 1) := by
        refine Nat.pow_le_pow_right (by decide) ?_
        have h3 : packS b k C - 1 = 2 * b + k * ceilLog2 C := by
          simp only [packS]; omega
        omega
      have hR2 : packR b k C = 2 * 2 ^ (packS b k C - 1) := by
        rw [packR, two_pow_succ_sub_one _ (one_le_packS b k C)]
      omega
    have h1 : (D.W q).eval (packR b k C) < (packR b k C) ^ (d + 1) := by
      refine eval_lt_of_coeff_le _ (packR b k C) d (C ^ k) (two_le_packR b k C)
        (fun i => le_trans (coeff_le_coeffSum _ i) (D.sum_le q hq)) hBB ?_
      exact D.deg_le q hq
    refine lt_of_lt_of_le h1 ?_
    have h2 : (packR b k C) ^ (d + 1) = 2 ^ (packS b k C * (d + 1)) := by
      rw [packR, Nat.pow_mul]
    rw [h2]
    have hle : packS b k C * (d + 1) ≤ 1 + (d + 1) * packS b k C := by
      rw [Nat.mul_comm]
      omega
    exact Nat.pow_le_pow_right (by decide) hle

/-- Reading the count off the packed integer, exactly. -/
theorem pack_count (b k C M d : ℕ) (hC : 1 ≤ C) (hM : M < 2 ^ b)
    (D : PackData b k C M d) (hne : ∑ q ∈ D.pairs, D.W q ≠ 0) :
    (∑ q ∈ D.pairs, D.W q).coeff 0
      = (∑ q ∈ D.pairs, D.W q).eval (packR b k C) % packR b k C := by
  exact packed_count (packR b k C) (one_lt_packR b k C) _ hne
    (fun j => lt_of_le_of_lt (pack_coeff_bound b k C M d hC D j)
      (lt_of_lt_of_le (mul_lt_half_packR b k C M hC hM) (Nat.div_le_self _ _)))

/-! ## Field extraction -/

/-- Evaluation distributes over finite sums. -/
lemma eval_sum_map {ι : Type*} {F : Type*} [CommRing F] (α : F) (g : ℕ →+* F)
    (S : Finset ι) (W : ι → Polynomial ℕ) :
    (∑ q ∈ S, (W q).map g).eval α = ∑ q ∈ S, ((W q).map g).eval α :=
  map_sum (Polynomial.evalRingHom α) (fun q => (W q).map g) S

/-- **Field extraction (`P_I(α) = S(I)`).**  Reducing the packed polynomial's
coefficients modulo `p` and then evaluating at the root `α` of `f`
(`AdjoinRoot.of f`, i.e. reducing the polynomial modulo `f` as well) gives
exactly the field sum `S(I) = ∑ w q`, provided each weight polynomial evaluates
at `α` to exactly `w q` (the table consistency `Wᵢⱼ(α) = h^j (a^{-1})^{ij}` of
the paper, which follows from `z = ij` as integers). -/
theorem pack_field (b k C M d p : ℕ) (_hC : 1 ≤ C) (_hM : M < 2 ^ b)
    (f : Polynomial (ZMod p)) (D : PackData b k C M d) (w : ℕ × ℕ → ZMod p)
    (hcons : ∀ q ∈ D.pairs,
      (D.W q).eval₂ (((AdjoinRoot.of f).comp (Nat.castRingHom (ZMod p))))
        (AdjoinRoot.root f) = w q) :
    (∑ q ∈ D.pairs, D.W q).eval₂ (((AdjoinRoot.of f).comp (Nat.castRingHom (ZMod p))))
        (AdjoinRoot.root f)
      = ∑ q ∈ D.pairs, w q := by
  calc (∑ q ∈ D.pairs, D.W q).eval₂
        ((AdjoinRoot.of f).comp (Nat.castRingHom (ZMod p))) (AdjoinRoot.root f)
      = (Polynomial.eval₂RingHom ((AdjoinRoot.of f).comp (Nat.castRingHom (ZMod p)))
          (AdjoinRoot.root f)) (∑ q ∈ D.pairs, D.W q) := rfl
    _ = ∑ q ∈ D.pairs, (Polynomial.eval₂RingHom
          ((AdjoinRoot.of f).comp (Nat.castRingHom (ZMod p))) (AdjoinRoot.root f)) (D.W q) :=
        map_sum (Polynomial.eval₂RingHom
          ((AdjoinRoot.of f).comp (Nat.castRingHom (ZMod p))) (AdjoinRoot.root f))
          D.W D.pairs
    _ = ∑ q ∈ D.pairs, (D.W q).eval₂
          ((AdjoinRoot.of f).comp (Nat.castRingHom (ZMod p))) (AdjoinRoot.root f) := rfl
    _ = ∑ q ∈ D.pairs, w q := by
        rw [map_sum (AdjoinRoot.of f) w D.pairs]
        exact Finset.sum_congr rfl fun q hq => hcons q hq

/-! ## The signed / centered variant -/

/-- A geometric identity over the integers. -/
lemma geom_sub_one_int (R : ℤ) (_hR : 2 ≤ R) (m : ℕ) :
    (R - 1) * ∑ i ∈ Finset.range m, R ^ i = R ^ m - 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ, mul_add]
    have h1 : (R - 1) * R ^ m = R ^ m * R - R ^ m := by ring
    omega

/-- `natAbs` is subadditive on finite sums. -/
lemma natAbs_sum_le {ι : Type*} (f : ι → ℤ) (s : Finset ι) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le (f a) (∑ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

/-- **Signed variant.**  A nonzero `ℤ[T]` polynomial with all coefficients of
absolute value `< R` (here measured by `natAbs`) has a nonzero evaluation at
`R`: no carry contamination in the signed regime either, so signed decoding is
injective. -/
theorem eval_ne_zero_of_coeff_lt (R : ℕ) (hR : 2 ≤ R) (P : Polynomial ℤ)
    (hP : P ≠ 0) (h : ∀ i, (P.coeff i).natAbs < R) :
    P.eval (R : ℤ) ≠ 0 := by
  set m := P.natDegree with hm
  have hc : P.coeff m ≠ 0 := by
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
  have hcm : 1 ≤ (P.coeff m).natAbs := by omega
  -- split the evaluation sum
  have hev : P.eval (R : ℤ)
      = (∑ i ∈ Finset.range m, P.coeff i * (R : ℤ) ^ i) + P.coeff m * (R : ℤ) ^ m := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
  set S : ℤ := ∑ i ∈ Finset.range m, P.coeff i * (R : ℤ) ^ i with hS
  set T : ℕ := ∑ i ∈ Finset.range m, (P.coeff i).natAbs * R ^ i with hT
  -- natAbs S ≤ T
  have hST : S.natAbs ≤ T := by
    have h1 : S.natAbs ≤ ∑ i ∈ Finset.range m, (P.coeff i * (R : ℤ) ^ i).natAbs :=
      natAbs_sum_le _ _
    have h2 : ∑ i ∈ Finset.range m, (P.coeff i * (R : ℤ) ^ i).natAbs
        = ∑ i ∈ Finset.range m, (P.coeff i).natAbs * R ^ i :=
      Finset.sum_congr rfl fun i _ => by
        rw [Int.natAbs_mul,
          show ((R : ℤ) ^ i) = ((R ^ i : ℕ) : ℤ) from (Nat.cast_pow R i).symm,
          Int.natAbs_natCast]
    rw [hT]
    omega
  -- T ≤ R^m - 1 (over the integers)
  have hTB : ((T : ℤ)) ≤ (R : ℤ) ^ m - 1 := by
    have hstep : ∀ i ∈ Finset.range m, ((P.coeff i).natAbs : ℤ) ≤ (R : ℤ) - 1 := by
      intro i hi
      have h3 := h i
      omega
    have h1 : ((T : ℤ)) = ∑ i ∈ Finset.range m, ((P.coeff i).natAbs : ℤ) * (R : ℤ) ^ i := by
      rw [hT, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_mul, Nat.cast_pow]
    have h2 : ∑ i ∈ Finset.range m, ((P.coeff i).natAbs : ℤ) * (R : ℤ) ^ i
        ≤ ((R : ℤ) - 1) * ∑ i ∈ Finset.range m, (R : ℤ) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (hstep i hi) (by positivity)
    have h3 : ∑ i ∈ Finset.range m, ((P.coeff i).natAbs : ℤ) * (R : ℤ) ^ i
        ≤ (R : ℤ) ^ m - 1 := h2.trans (by
          rw [geom_sub_one_int (R : ℤ) (by omega : (2:ℤ) ≤ (R : ℤ)) m])
    rw [h1]
    exact h3
  -- leading term dominates
  have hlead : (R : ℤ) ^ m ≤ ((P.coeff m * (R : ℤ) ^ m).natAbs : ℤ) := by
    have h1 : (P.coeff m * (R : ℤ) ^ m).natAbs = (P.coeff m).natAbs * R ^ m := by
      rw [Int.natAbs_mul,
        show ((R : ℤ) ^ m) = ((R ^ m : ℕ) : ℤ) from (Nat.cast_pow R m).symm,
        Int.natAbs_natCast]
    have h2 : R ^ m ≤ (P.coeff m).natAbs * R ^ m :=
      Nat.le_mul_of_pos_left (R ^ m) (show (0:ℕ) < (P.coeff m).natAbs by omega)
    have h3 : ((R ^ m : ℕ) : ℤ) = (R : ℤ) ^ m := by norm_cast
    have h4 : (R : ℤ) ^ m ≤ ((P.coeff m).natAbs : ℤ) * (R : ℤ) ^ m := by
      have h5 : ((R ^ m : ℕ) : ℤ) ≤ (((P.coeff m).natAbs * R ^ m : ℕ) : ℤ) := by
        exact_mod_cast h2
      rwa [Nat.cast_mul, h3] at h5
    rw [h1, Nat.cast_mul, ← h3]
    exact h4
  -- triangle inequality
  have hsplit : P.coeff m * (R : ℤ) ^ m = P.eval (R : ℤ) - S := by rw [hev]; ring
  have htri : (P.coeff m * (R : ℤ) ^ m).natAbs
      ≤ (P.eval (R : ℤ)).natAbs + S.natAbs := by
    calc (P.coeff m * (R : ℤ) ^ m).natAbs = (P.eval (R : ℤ) - S).natAbs := by rw [hsplit]
      _ = (P.eval (R : ℤ) + (-S)).natAbs := by rw [Int.sub_eq_add_neg]
      _ ≤ (P.eval (R : ℤ)).natAbs + (-S).natAbs := Int.natAbs_add_le _ _
      _ = (P.eval (R : ℤ)).natAbs + S.natAbs := by rw [Int.natAbs_neg]
  have hRm : (1:ℤ) ≤ (R : ℤ) ^ m := by
    have h4 : 0 < R ^ m := Nat.pow_pos (show (0:ℕ) < R by omega)
    have h5 : ((R ^ m : ℕ) : ℤ) = (R : ℤ) ^ m := by norm_cast
    omega
  have habs : 1 ≤ (P.eval (R : ℤ)).natAbs := by omega
  intro hev0
  omega

/-- **Centered uniqueness.**  In the centered regime (every coefficient of
absolute value `< R/2`, written `natAbs c · 2 < R`), evaluation at `R` is
injective: two centered polynomials with the same packed value are equal. -/
theorem eval_inj_of_coeff_two_lt (R : ℕ) (hR : 2 ≤ R) (P Q : Polynomial ℤ)
    (hP : ∀ i, (P.coeff i).natAbs * 2 < R) (hQ : ∀ i, (Q.coeff i).natAbs * 2 < R)
    (h : P.eval (R : ℤ) = Q.eval (R : ℤ)) : P = Q := by
  by_cases hD : P - Q = 0
  · exact sub_eq_zero.mp hD
  · have h0 : (P - Q).eval (R : ℤ) = 0 := by
      rw [Polynomial.eval_sub, h]; simp
    have hcb : ∀ i, ((P - Q).coeff i).natAbs < R := by
      intro i
      have h1 : ((P - Q).coeff i).natAbs ≤ (P.coeff i).natAbs + (Q.coeff i).natAbs := by
        rw [Polynomial.coeff_sub]
        have h2 : P.coeff i - Q.coeff i = P.coeff i + (-(Q.coeff i)) := by ring
        calc (P.coeff i - Q.coeff i).natAbs
            = (P.coeff i + (-(Q.coeff i))).natAbs := by rw [h2]
          _ ≤ (P.coeff i).natAbs + (-(Q.coeff i)).natAbs := Int.natAbs_add_le _ _
          _ = (P.coeff i).natAbs + (Q.coeff i).natAbs := by rw [Int.natAbs_neg]
      have ha := hP i
      have hb := hQ i
      omega
    exact absurd h0 (eval_ne_zero_of_coeff_lt R hR (P - Q) hD hcb)

/-! ## The `ℤ[T]` variant with nonnegative coefficients -/

/-- Evaluation of a natural-coefficient polynomial commutes with the cast to `ℤ`. -/
lemma eval₂_cast (Q : Polynomial ℕ) (R : ℕ) :
    Q.eval₂ (Nat.castRingHom ℤ) (R : ℤ) = ((Q.eval R : ℕ) : ℤ) := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Nat.cast_mul, Nat.cast_pow]
    rfl

/-- **Exact packing for `ℤ[T]`.**  If `P ∈ ℤ[T]` has all coefficients in `[0, R)`
(and `P ≠ 0`), the base-`R` digits of `P(R)` are exactly the coefficients of
`P` (least significant first, leading zeros included). -/
theorem digits_eval_int (R : ℕ) (hR : 1 < R) (P : Polynomial ℤ) (hP : P ≠ 0)
    (hnn : ∀ i, 0 ≤ P.coeff i) (h : ∀ i, P.coeff i < (R : ℤ)) :
    Nat.digits R (P.eval (R : ℤ)).toNat
      = (List.range (P.natDegree + 1)).map (fun i => (P.coeff i).toNat) := by
  -- the natural-coefficient polynomial with the same coefficients
  set Q : Polynomial ℕ := ∑ i ∈ P.support, Polynomial.monomial i ((P.coeff i).toNat) with hQ
  have hcoeffQ : ∀ i, Q.coeff i = (P.coeff i).toNat := by
    intro i
    rw [hQ, Polynomial.finsetSum_coeff]
    by_cases hci : P.coeff i = 0
    · have hz : ∀ j ∈ P.support, (Polynomial.monomial j ((P.coeff j).toNat)).coeff i = 0 := by
        intro j hj
        simp only [Polynomial.coeff_monomial]
        by_cases hij : i = j
        · subst hij
          rw [Polynomial.mem_support_iff] at hj
          exact (hj hci).elim
        · exact ite_eq_right (Ne.symm hij)
      rw [Finset.sum_eq_zero hz]
      simp [hci]
    · have him : i ∈ P.support := by
        rw [Polynomial.mem_support_iff]; exact hci
      rw [Finset.sum_eq_single i
        (fun j _ hne => by simp only [Polynomial.coeff_monomial, ite_eq_right hne])
        (fun h => (h him).elim)]
      simp
  have hPQ : P = Q.map (Nat.castRingHom ℤ) := by
    ext i
    rw [Polynomial.coeff_map, hcoeffQ]
    exact (Int.toNat_of_nonneg (hnn i)).symm
  have hQne : Q ≠ 0 := fun hz => hP (by rw [hPQ, hz, Polynomial.map_zero])
  have hQh : ∀ i, Q.coeff i < R := by
    intro i
    rw [hcoeffQ]
    have h1 := h i
    have h2 := hnn i
    have h3 : (P.coeff i).toNat = P.coeff i := Int.toNat_of_nonneg h2
    omega
  have hdeg : P.natDegree = Q.natDegree := by
    rw [hPQ, Polynomial.natDegree_map_eq_of_injective
      (fun a b hab => Nat.cast_injective (by exact_mod_cast hab))]
  have hval : (P.eval (R : ℤ)).toNat = Q.eval R := by
    have h1 : P.eval (R : ℤ) = ((Q.eval R : ℕ) : ℤ) := by
      rw [hPQ, ← Polynomial.eval₂_eq_eval_map, eval₂_cast]
    rw [h1, Int.toNat_natCast]
  rw [hval, hdeg, digits_eval R hR Q hQne hQh]
  exact List.map_congr_left (fun i _ => hcoeffQ i)

end DLP

-- Axiom check (compile-time output; must be exactly propext, Classical.choice, Quot.sound)
#print axioms DLP.pack
#print axioms DLP.pack_field
#print axioms DLP.digits_eval
#print axioms DLP.digits_eval_int
#print axioms DLP.eval_inj_of_coeff_two_lt
#print axioms DLP.ofDigits_inj
#print axioms DLP.pack_count
#print axioms DLP.coeff_of_packed
#print axioms DLP.digits_getD
#print axioms DLP.mul_lt_half_packR
#print axioms DLP.pack_carry_safe
#print axioms DLP.eval_ne_zero_of_coeff_lt
#print axioms DLP.pack_coeff_bound
