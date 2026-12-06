module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

namespace DLP.Space

open Finset MvPolynomial

private noncomputable def differencePower (D k : ℕ) : ℚ :=
  ∑ j ∈ range (D + 1), (-1 : ℚ) ^ (D - j) * D.choose j * (j : ℚ) ^ k

private theorem differencePower_eq_iter (D k : ℕ) :
    differencePower D k = ((fwdDiff (1 : ℚ))^[D] (fun x : ℚ => x ^ k)) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  unfold differencePower
  simp [zsmul_eq_mul]

private theorem differencePower_self (D : ℕ) : differencePower D D = (D.factorial : ℚ) := by
  rw [differencePower_eq_iter, fwdDiff_iter_eq_factorial]
  rfl

private theorem differencePower_zero {D k : ℕ} (h : k < D) : differencePower D k = 0 := by
  rw [differencePower_eq_iter, fwdDiff_iter_pow_eq_zero_of_lt h]
  rfl

/-- Difference nodes for each coordinate of a target exponent. -/
def differenceGrid {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) :
    Finset (ι → ℕ) :=
  Fintype.piFinset fun i => range (d i + 1)

def differenceWeight {ι : Type} [Fintype ι] (d x : ι → ℕ) : ℤ :=
  ∏ i, (-1 : ℤ) ^ (d i - x i) * (d i).choose (x i)

def differenceScale {ι : Type} [Fintype ι] (d : ι → ℕ) : ℕ :=
  ∏ i, (d i).factorial

theorem differenceGrid_card {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) :
    (differenceGrid d).card = ∏ i, (d i + 1) := by
  simp [differenceGrid]

private theorem prod_fdSum_monomial {ι : Type} [Fintype ι] [DecidableEq ι]
    (d e : ι →₀ ℕ) (h : ∑ i, e i ≤ ∑ i, d i) :
    ∏ i, differencePower (d i) (e i) = if d = e then (differenceScale d : ℚ) else 0 := by
  classical
  by_cases he : d = e
  · subst e
    simp [differencePower_self, differenceScale]
  · rw [ite_eq_right he]
    have hex : ∃ i, e i < d i := by
      by_contra! hle
      have hsum : (∑ i, d i) = ∑ i, e i := le_antisymm (sum_le_sum fun i _ => hle i) h
      have heq := (sum_eq_sum_iff_of_le fun i _ => hle i).mp hsum
      exact he (Finsupp.ext fun i => heq i (mem_univ i))
    obtain ⟨i, hi⟩ := hex
    exact prod_eq_zero (mem_univ i) (differencePower_zero hi)

private theorem grid_sum_monomial {ι : Type} [Fintype ι] [DecidableEq ι]
    (d e : ι →₀ ℕ) :
    ∑ x ∈ differenceGrid d, (differenceWeight d x : ℚ) * (∏ i, (x i : ℚ) ^ e i) =
      ∏ i, differencePower (d i) (e i) := by
  simp only [differenceWeight, Int.cast_prod, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, ← prod_mul_distrib]
  exact (prod_univ_sum (fun i => range (d i + 1))
    (fun i j => (-1 : ℚ) ^ (d i - j) * (d i).choose j * (j : ℚ) ^ e i)).symm

/-- The tensor product of one-variable difference functionals extracts any coefficient
whose degree is at least the total degree of the polynomial. -/
theorem difference_coefficient {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : MvPolynomial ι ℚ) (d : ι →₀ ℕ) (hd : p.totalDegree ≤ ∑ i, d i) :
    ∑ x ∈ differenceGrid d, (differenceWeight d x : ℚ) * eval (fun i => (x i : ℚ)) p =
      (differenceScale d : ℚ) * p.coeff d := by
  classical
  have heval (x : ι → ℕ) : eval (fun i => (x i : ℚ)) p =
      ∑ e ∈ p.support, p.coeff e * ∏ i, (x i : ℚ) ^ e i := by
    conv_lhs => rw [p.as_sum]
    rw [eval_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [eval_monomial, Finsupp.prod_of_support_subset e (subset_univ _) _ (by simp)]
  have hdegree {e : ι →₀ ℕ} (he : e ∈ p.support) : ∑ i, e i ≤ ∑ i, d i := by
    have h := (le_totalDegree he).trans hd
    rwa [Finsupp.sum_of_support_subset e (subset_univ _) _ (by simp)] at h
  simp_rw [heval, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ e ∈ p.support, p.coeff e *
        ∑ x ∈ differenceGrid d, (differenceWeight d x : ℚ) * ∏ i, (x i : ℚ) ^ e i := by
      refine sum_congr rfl fun e he => ?_
      rw [mul_sum]
      exact sum_congr rfl fun x hx => by ring
    _ = ∑ e ∈ p.support, (if d = e then (differenceScale d : ℚ) * p.coeff e else 0) := by
      refine sum_congr rfl fun e he => ?_
      rw [grid_sum_monomial, prod_fdSum_monomial d e (hdegree he)]
      split <;> ring
    _ = _ := by
      simp only [eq_comm (a := d), sum_ite_eq', mem_support_iff]
      split <;> simp_all

/-- Integer specialization for a product of linear forms. The right side uses only
integer point evaluations and difference weights. -/
theorem difference_linear_product {ι : Type} [Fintype ι] [DecidableEq ι]
    (forms : List (ι → ℤ)) (d : ι →₀ ℕ) (hd : forms.length ≤ ∑ i, d i) :
    ∑ x ∈ differenceGrid d, differenceWeight d x *
        (forms.map fun a => ∑ i, a i * (x i : ℤ)).prod =
      (differenceScale d : ℤ) *
        ((forms.map fun a => ∑ i, C (a i) * X i).prod : MvPolynomial ι ℤ).coeff d := by
  let linear (a : ι → ℤ) : MvPolynomial ι ℚ := ∑ i, C ((a i : ℤ) : ℚ) * X i
  let p := (forms.map linear).prod
  have hl (a : ι → ℤ) : (linear a).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])
  have hlen (L : List (ι → ℤ)) : (L.map linear).prod.totalDegree ≤ L.length := by
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      exact (totalDegree_mul _ _).trans (by have := hl a; omega)
  have hf (x : ι → ℕ) : eval (fun i => (x i : ℚ)) p =
      (forms.map fun a => ∑ i, (a i : ℚ) * (x i : ℚ)).prod := by
    rw [show p = (forms.map linear).prod by rfl, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    simp [linear]
  have hc : p = map (Int.castRingHom ℚ)
      ((forms.map fun a => ∑ i, C (a i) * X i).prod : MvPolynomial ι ℤ) := by
    rw [show p = (forms.map linear).prod by rfl, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a ha
    simp [linear]
  have h := difference_coefficient p d ((hlen forms).trans hd)
  simp_rw [hf] at h
  rw [hc, coeff_map] at h
  have hcast (z : ℤ) : (Int.castRingHom ℚ) z = (z : ℚ) := rfl
  rw [hcast] at h
  apply Int.cast_injective (α := ℚ)
  push_cast
  simpa only [List.map_map, Function.comp_def, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    using h

/-- Exponent recording how often each variable was selected. -/
noncomputable def selectedExponent {ι J : Type} [DecidableEq ι] [Fintype J] (pick : J → ι) : ι →₀ ℕ :=
  ∑ j, Finsupp.single (pick j) 1

private theorem monomial_prod {ι J : Type} [DecidableEq ι] [DecidableEq J]
    (s : Finset J) (d : J → ι →₀ ℕ) (a : J → ℤ) :
    ∏ j ∈ s, (monomial (d j) (a j) : MvPolynomial ι ℤ) =
      monomial (∑ j ∈ s, d j) (∏ j ∈ s, a j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj, prod_insert hj, ih, monomial_mul_monomial]

/-- Each linear factor chooses one distinguished mode. The coefficient adds exactly
the weights of the assignments with the requested multiplicities. -/
theorem coeff_linear_selections {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (a : J → ι → ℤ) (d : ι →₀ ℕ) :
    (∏ j, ∑ i, C (a j i) * X i : MvPolynomial ι ℤ).coeff d =
      ∑ pick : J → ι, if selectedExponent pick = d then ∏ j, a j (pick j) else 0 := by
  classical
  rw [Finset.prod_univ_sum (fun _ : J => (univ : Finset ι))
    (fun j i => C (a j i) * X i)]
  have hall : Fintype.piFinset (fun _ : J => (univ : Finset ι)) = univ := by
    ext pick
    simp
  rw [hall, coeff_sum]
  refine sum_congr rfl fun pick _ => ?_
  have h (j : J) : C (a j (pick j)) * X (pick j) =
      (monomial (Finsupp.single (pick j) 1) (a j (pick j)) : MvPolynomial ι ℤ) := by
    rw [X, C_mul_monomial, mul_one]
  simp_rw [h]
  rw [monomial_prod, coeff_monomial]
  rfl

end DLP.Space
