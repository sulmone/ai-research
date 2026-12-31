module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic

@[expose] public section

namespace ParsevalPrimeStrip

open Finset

section Parseval

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {α : Type*}

/-- Number of pairs `(b, v) ∈ B_set × V_set` with `f b = r + g v`. -/
def countHits (B_set V_set : Finset α) (f g : α → G) (r : G) : ℝ :=
  (((B_set ×ˢ V_set).filter (fun bv => f bv.1 = r + g bv.2)).card : ℝ)

/-- First-moment / full-period partition identity: `∑_{r ∈ G} countHits r = |B_set| * |V_set|`. -/
theorem sum_countHits_eq (B_set V_set : Finset α) (f g : α → G) :
    ∑ r : G, countHits B_set V_set f g r = (B_set.card : ℝ) * (V_set.card : ℝ) := by
  unfold countHits
  have h1 : ∀ r : G,
      (((B_set ×ˢ V_set).filter (fun bv => f bv.1 = r + g bv.2)).card : ℝ) =
        ∑ bv ∈ B_set ×ˢ V_set, if f bv.1 = r + g bv.2 then (1 : ℝ) else 0 := by
    intro r
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ bv ∈ B_set ×ˢ V_set,
      (∑ r : G, if f bv.1 = r + g bv.2 then (1 : ℝ) else 0) = 1 := by
    intro bv _
    have hrew : ∀ r : G, (if f bv.1 = r + g bv.2 then (1 : ℝ) else 0) =
        if r = f bv.1 - g bv.2 then (1 : ℝ) else 0 := by
      intro r
      have hiff : (f bv.1 = r + g bv.2) ↔ (r = f bv.1 - g bv.2) := by
        constructor
        · intro h
          calc r = (r + g bv.2) - g bv.2 := by abel
            _ = f bv.1 - g bv.2 := by rw [h]
        · intro h
          rw [h]
          abel
      by_cases ha : f bv.1 = r + g bv.2
      · have hb : r = f bv.1 - g bv.2 := hiff.1 ha
        simp only [eq_true ha, eq_true hb, ↓reduceIte]
      · have hnb : ¬ (r = f bv.1 - g bv.2) := fun hb => ha (hiff.2 hb)
        simp only [eq_false ha, eq_false hnb, ↓reduceIte]
    simp_rw [hrew]
    rw [Finset.sum_ite_eq']
    simp
  rw [Finset.sum_congr rfl h2]
  simp [Finset.card_product]

/-- Second-moment / Parseval collision identity over `G`. -/
theorem sum_countHits_sq_eq (B_set V_set : Finset α) (f g : α → G) :
    ∑ r : G, (countHits B_set V_set f g r) ^ 2 =
      ∑ b1 ∈ B_set, ∑ b2 ∈ B_set,
        (((V_set ×ˢ V_set).filter
          (fun vv => f b1 - g vv.1 = f b2 - g vv.2)).card : ℝ) := by
  unfold countHits
  have hcard : ∀ r : G,
      (((B_set ×ˢ V_set).filter (fun bv => f bv.1 = r + g bv.2)).card : ℝ) =
        ∑ bv ∈ B_set ×ˢ V_set, if f bv.1 = r + g bv.2 then (1 : ℝ) else 0 := by
    intro r
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    simp
  have hsq : ∀ r : G,
      ((((B_set ×ˢ V_set).filter (fun bv => f bv.1 = r + g bv.2)).card : ℝ)) ^ 2 =
        ∑ bv1 ∈ B_set ×ˢ V_set, ∑ bv2 ∈ B_set ×ˢ V_set,
          if (f bv1.1 = r + g bv1.2 ∧ f bv2.1 = r + g bv2.2) then (1 : ℝ) else 0 := by
    intro r
    rw [hcard r, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun bv1 _ => Finset.sum_congr rfl (fun bv2 _ => ?_))
    by_cases h1 : f bv1.1 = r + g bv1.2 <;> by_cases h2 : f bv2.1 = r + g bv2.2 <;>
      simp [h1, h2]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hswap : ∀ bv1 ∈ B_set ×ˢ V_set,
      (∑ r : G, ∑ bv2 ∈ B_set ×ˢ V_set,
        if (f bv1.1 = r + g bv1.2 ∧ f bv2.1 = r + g bv2.2) then (1 : ℝ) else 0) =
      ∑ bv2 ∈ B_set ×ˢ V_set,
        ∑ r : G, if (f bv1.1 = r + g bv1.2 ∧ f bv2.1 = r + g bv2.2) then (1 : ℝ) else 0 := by
    intro _ _
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl hswap]
  have hinner : ∀ bv1 bv2 : α × α,
      (∑ r : G, if (f bv1.1 = r + g bv1.2 ∧ f bv2.1 = r + g bv2.2) then (1 : ℝ) else 0) =
        if f bv1.1 - g bv1.2 = f bv2.1 - g bv2.2 then (1 : ℝ) else 0 := by
    intro bv1 bv2
    have hr : ∀ r : G,
        (if (f bv1.1 = r + g bv1.2 ∧ f bv2.1 = r + g bv2.2) then (1 : ℝ) else 0) =
        if r = f bv1.1 - g bv1.2 then
          (if f bv1.1 - g bv1.2 = f bv2.1 - g bv2.2 then (1 : ℝ) else 0) else 0 := by
      intro r
      by_cases hr_eq : r = f bv1.1 - g bv1.2
      · by_cases hcoll : f bv1.1 - g bv1.2 = f bv2.1 - g bv2.2
        · have hboth : f bv1.1 = r + g bv1.2 ∧ f bv2.1 = r + g bv2.2 :=
            ⟨by rw [hr_eq]; abel, by rw [hr_eq, hcoll]; abel⟩
          simp only [eq_true hboth, eq_true hr_eq, eq_true hcoll, ↓reduceIte]
        · have hnb : ¬ (f bv1.1 = r + g bv1.2 ∧ f bv2.1 = r + g bv2.2) := by
            rintro ⟨_, h2⟩
            apply hcoll
            calc f bv1.1 - g bv1.2 = r := hr_eq.symm
              _ = (r + g bv2.2) - g bv2.2 := by abel
              _ = f bv2.1 - g bv2.2 := by rw [h2]
          simp only [eq_false hnb, eq_true hr_eq, eq_false hcoll, ↓reduceIte]
      · have hnb : ¬ (f bv1.1 = r + g bv1.2 ∧ f bv2.1 = r + g bv2.2) := by
          rintro ⟨h1, _⟩
          apply hr_eq
          calc r = (r + g bv1.2) - g bv1.2 := by abel
            _ = f bv1.1 - g bv1.2 := by rw [h1]
        simp only [eq_false hnb, eq_false hr_eq, ↓reduceIte]
    simp_rw [hr]
    rw [Finset.sum_ite_eq']
    simp
  simp_rw [hinner]
  have hcard2 : ∀ b1 b2 : α,
      (∑ v1 ∈ V_set, ∑ v2 ∈ V_set,
        if f b1 - g v1 = f b2 - g v2 then (1 : ℝ) else 0) =
      (((V_set ×ˢ V_set).filter (fun vv => f b1 - g vv.1 = f b2 - g vv.2)).card : ℝ) := by
    intro b1 b2
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    push_cast
    refine Finset.sum_congr rfl (fun v1 _ => Finset.sum_congr rfl (fun v2 _ => ?_))
    simp
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun b1 _ => ?_)
  simp_rw [Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b2 _ => hcard2 b1 b2)

end Parseval

section PrimeDivisor

/-- Off-diagonal Stage-3A uniqueness: at most one prime `> M` divides any `0 < d < (M+1)^2`. -/
theorem at_most_one_prime_dvd_of_lt_sq (p1 p2 d M : ℕ)
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hM1 : M < p1) (hM2 : M < p2)
    (hd0 : 0 < d) (hd : d < (M + 1) ^ 2)
    (hdiv1 : p1 ∣ d) (hdiv2 : p2 ∣ d) : p1 = p2 := by
  by_contra hne
  have hcop : Nat.Coprime p1 p2 := (Nat.coprime_primes hp1 hp2).2 hne
  have hmul : p1 * p2 ∣ d := hcop.mul_dvd_of_dvd_of_dvd hdiv1 hdiv2
  have hle : p1 * p2 ≤ d := Nat.le_of_dvd hd0 hmul
  have hsq : (M + 1) * (M + 1) ≤ p1 * p2 := Nat.mul_le_mul hM1 hM2
  have : (M + 1) ^ 2 ≤ d := by
    rw [sq]
    exact le_trans hsq hle
  omega

end PrimeDivisor

section BadSlopes

/-- Bad slopes: those with hit count `N s ≤ μ / 2`. -/
noncomputable def badSlopes {α : Type*} (S : Finset α) (N : α → ℝ) (μ : ℝ) : Finset α :=
  S.filter (fun s => N s ≤ μ / 2)

/-- Chebyshev bad-slope count bound: `|badSlopes| * (μ/2)^2 ≤ ∑_{s ∈ S} (N s - μ)^2`. -/
theorem badSlopes_card_mul_sq_le {α : Type*} (S : Finset α) (N : α → ℝ) (μ : ℝ) (hμ : 0 < μ) :
    ((badSlopes S N μ).card : ℝ) * (μ / 2) ^ 2 ≤ ∑ s ∈ S, (N s - μ) ^ 2 := by
  calc
    ((badSlopes S N μ).card : ℝ) * (μ / 2) ^ 2
        = ∑ _s ∈ S.filter (fun s => N s ≤ μ / 2), (μ / 2) ^ 2 := by
            unfold badSlopes
            rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ S.filter (fun s => N s ≤ μ / 2), (N s - μ) ^ 2 := by
            apply Finset.sum_le_sum
            intro s hs
            have hle : N s ≤ μ / 2 := (Finset.mem_filter.mp hs).2
            nlinarith
    _ ≤ ∑ s ∈ S, (N s - μ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)

end BadSlopes

section ExponentMargin

/-- Exact two-term Link 1(2) source-to-bulk slope coupling margin (`≥ 2/5`, matching `0.70086 ≥ 0.4` and `0.82591 ≥ 0.4`
from `PeelingStepValidAt` in `CoppersmithUnaryPeeling.lean`):
both the `1`-per-slope term (`3B - 2a1 - 2/(3κP)`) and the `|S_rat|/q'`-per-slope term (`2B - a1 - 1/(3κP)`)
exceed `2/5` once the `1/q'` algebraic divisibility factor `q' ∣ F_{m,k}(a*, b*)` is included. -/
theorem slope_coupling_both_terms_ge_two_fifths (B a1 inv3kP : ℝ)
    (hcoup : 2 * a1 + 2 * inv3kP + 2 / 5 ≤ 3 * B)
    (hB : 2 / 5 ≤ B) :
    3 * B - 2 * a1 - 2 * inv3kP ≥ 2 / 5 ∧
    2 * B - a1 - inv3kP ≥ 2 / 5 := by
  constructor <;> linarith

/-- Bulk-strip `P_{L-1}` variant (`2B - 2a1 - 1/(3κP_L) ≥ 2/5` when `2a1 + inv3kP + 2/5 ≤ 2B`). -/
theorem slope_coupling_loss_ge_two_fifths (B a1 inv3kP inv3kP_L : ℝ)
    (h : 2 * a1 + inv3kP + 2 / 5 ≤ 2 * B)
    (hL : inv3kP_L ≤ inv3kP) :
    (2 * B - inv3kP_L) - 2 * a1 ≥ 2 / 5 := by
  linarith

/-- Strict margin when `inv3kP_L < inv3kP`. -/
theorem slope_coupling_loss_gt_two_fifths (B a1 inv3kP inv3kP_L : ℝ)
    (h : 2 * a1 + inv3kP + 2 / 5 ≤ 2 * B)
    (hL : inv3kP_L < inv3kP) :
    (2 * B - inv3kP_L) - 2 * a1 > 2 / 5 := by
  linarith

end ExponentMargin

end ParsevalPrimeStrip

#print axioms ParsevalPrimeStrip.sum_countHits_eq
#print axioms ParsevalPrimeStrip.sum_countHits_sq_eq
#print axioms ParsevalPrimeStrip.at_most_one_prime_dvd_of_lt_sq
#print axioms ParsevalPrimeStrip.badSlopes_card_mul_sq_le
#print axioms ParsevalPrimeStrip.slope_coupling_both_terms_ge_two_fifths
#print axioms ParsevalPrimeStrip.slope_coupling_loss_ge_two_fifths
#print axioms ParsevalPrimeStrip.slope_coupling_loss_gt_two_fifths
