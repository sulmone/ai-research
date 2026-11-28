/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- Port to Formalpedia for Lean 4.33.1. See the accompanying SOURCE-NOTES.md.
import Mathlib
open scoped WithZero

namespace Rat

variable (p : ℕ) [Fact p.Prime]

/-! ### Valuations of integers -/

/-- The `p`-adic valuation of a nonzero integer. -/
theorem padicValuation_intCast_of_ne_zero {x : ℤ} (hx : x ≠ 0) :
    Rat.padicValuation p (x : ℚ) = WithZero.exp (-(padicValInt p x : ℤ)) := by
  simp [Rat.padicValuation, hx, padicValRat.of_int]

/-- The `p`-adic valuation of a power of `p`. -/
theorem padicValuation_pow_self (k : ℕ) :
    Rat.padicValuation p ((p : ℚ) ^ k) = WithZero.exp (-(k : ℤ)) := by
  rw [map_pow, Rat.padicValuation_self, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_one]

variable {p}

/-- **A nonzero integer below `p ^ (a + 1)` in absolute value has at most `a` factors of `p`.** -/
theorem padicValuation_pow_le_of_abs_lt {a : ℕ} {x : ℤ} (hx : x ≠ 0)
    (hlt : |x| < (p : ℤ) ^ (a + 1)) :
    Rat.padicValuation p ((p : ℚ) ^ a) ≤ Rat.padicValuation p (x : ℚ) := by
  rw [padicValuation_pow_self, padicValuation_intCast_of_ne_zero p hx, WithZero.exp_le_exp,
    neg_le_neg_iff]
  by_contra h
  have hdvd : (p : ℤ) ^ (a + 1) ∣ x := (padicValInt_dvd_iff (a + 1) x).mpr (Or.inr (by omega))
  exact absurd (Int.le_of_dvd (abs_pos.mpr hx) ((dvd_abs _ _).mpr hdvd)) (not_le.mpr hlt)

/-- **Adding `p ^ (a + 1)` to a nonzero integer below it in absolute value keeps its valuation.** -/
theorem padicValuation_add_pow_of_abs_lt {a : ℕ} {x : ℤ} (hx : x ≠ 0)
    (hlt : |x| < (p : ℤ) ^ (a + 1)) :
    Rat.padicValuation p ((x : ℚ) + (p : ℚ) ^ (a + 1)) = Rat.padicValuation p (x : ℚ) := by
  refine (Rat.padicValuation p).map_add_eq_of_lt_left (lt_of_lt_of_le ?_
    (padicValuation_pow_le_of_abs_lt hx hlt))
  rw [padicValuation_pow_self, padicValuation_pow_self, WithZero.exp_lt_exp]
  omega

variable (p)

/-! ### Reduction modulo `p ^ n` -/

/-- The inclusion of the `p`-integral rationals `ℤ_(p)` in the `p`-adic integers. -/
noncomputable def padicIntegerToPadicInt : (Rat.padicValuation p).integer →+* ℤ_[p] where
  toFun x := ⟨(x : ℚ), Padic.norm_rat_le_one (Rat.padicValuation_le_one_iff.mp x.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by push_cast; rfl)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by push_cast; rfl)

/-- Reduction of the `p`-integral rationals modulo `p ^ n`. -/
noncomputable def padicIntegerToZModPow (n : ℕ) : (Rat.padicValuation p).integer →+* ZMod (p ^ n) :=
  (PadicInt.toZModPow n).comp (padicIntegerToPadicInt p)

/-- **The reduction of `a / b` is `a * b⁻¹`**: multiplied by the denominator it gives the
numerator. -/
theorem padicIntegerToZModPow_mul_den (n : ℕ) (x : (Rat.padicValuation p).integer) :
    padicIntegerToZModPow p n x * ((x : ℚ).den : ZMod (p ^ n)) = ((x : ℚ).num : ZMod (p ^ n)) := by
  have h : x * ((x : ℚ).den : (Rat.padicValuation p).integer) =
      ((x : ℚ).num : (Rat.padicValuation p).integer) :=
    Subtype.ext (by push_cast; exact Rat.mul_den_eq_num _)
  simpa only [map_mul, map_natCast, map_intCast] using congrArg (padicIntegerToZModPow p n) h

end Rat

namespace Cslib.Circuits.Frontier
open Polynomial
/-- The interpolation grid `S = {-L, …, L - 1}` of a packet with `L` slots. -/
noncomputable def cauchyGrid (L : ℕ) : Finset ℤ :=
  Finset.Ico (-L : ℤ) L

theorem mem_cauchyGrid {L : ℕ} {t : ℤ} : t ∈ cauchyGrid L ↔ -(L : ℤ) ≤ t ∧ t < L :=
  Finset.mem_Ico

/-- The difference of two slots of a packet lies on the grid. -/
theorem sub_mem_cauchyGrid {L : ℕ} {x y : ℕ} (hx : x < L) (hy : y < L) :
    (y : ℤ) - x ∈ cauchyGrid L := by
  rw [mem_cauchyGrid]
  omega

/-- The *Cauchy kernel* at `d` on the grid of `L` slots: `C(T) / (C'(0) (T - d))`, where
`C(T) = ∏_{t ∈ S} (T - t)`. For `d ∈ S` it is the polynomial `C'(0)⁻¹ ∏_{t ∈ S, t ≠ d} (T - t)`
of degree `2 L - 1`; here `C'(0) = ∏_{t ∈ S, t ≠ 0} (0 - t)`. -/
noncomputable def cauchyKernel (L : ℕ) (d : ℤ) : ℚ[X] :=
  C ((Lagrange.nodal ((cauchyGrid L).erase 0) (Int.cast : ℤ → ℚ)).eval 0)⁻¹ *
    Lagrange.nodal ((cauchyGrid L).erase d) (Int.cast : ℤ → ℚ)
end Cslib.Circuits.Frontier
namespace Cslib.Circuits.Frontier

open Polynomial
open scoped WithZero

/-! ### Two-adic valuations on the grid -/

/-- The `2`-adic valuation of a power of two. -/
private theorem padicValuation_two_pow (k : ℕ) :
    Rat.padicValuation 2 ((2 : ℚ) ^ k) = WithZero.exp (-(k : ℤ)) := by
  exact_mod_cast Rat.padicValuation_pow_self 2 k

private theorem padicValuation_two_pow_le {a : ℕ} {x : ℤ} (hx : x ≠ 0)
    (hlt : |x| < 2 ^ (a + 1)) :
    Rat.padicValuation 2 ((2 : ℚ) ^ a) ≤ Rat.padicValuation 2 (x : ℚ) := by
  exact_mod_cast Rat.padicValuation_pow_le_of_abs_lt (p := 2) hx (by exact_mod_cast hlt)

private theorem padicValuation_add_two_pow {a : ℕ} {x : ℤ} (hx : x ≠ 0)
    (hlt : |x| < 2 ^ (a + 1)) :
    Rat.padicValuation 2 ((x : ℚ) + 2 ^ (a + 1)) = Rat.padicValuation 2 (x : ℚ) := by
  exact_mod_cast Rat.padicValuation_add_pow_of_abs_lt (p := 2) hx (by exact_mod_cast hlt)

/-- **The grid is a complete residue system.** For `t` on the grid of `L = 2 ^ a` slots, the
nonzero differences `t - q`, `q ∈ S`, have the valuations of `1, …, 2 L - 1`: send `q` to the
residue of `t - q` modulo `2 L`. -/
theorem padicValuation_prod_sub_eq_prod_Ioo {a : ℕ} {t : ℤ} (ht : t ∈ cauchyGrid (2 ^ a)) :
    Rat.padicValuation 2 (∏ q ∈ (cauchyGrid (2 ^ a)).erase t, ((t : ℚ) - q)) =
      ∏ r ∈ Finset.Ioo (0 : ℤ) (2 ^ (a + 1)), Rat.padicValuation 2 (r : ℚ) := by
  rw [map_prod]
  set L : ℤ := 2 ^ a with hL
  have hL2 : (2 : ℤ) ^ (a + 1) = 2 * L := by rw [hL, pow_succ, mul_comm]
  have hLpos : 0 < L := by positivity
  rw [mem_cauchyGrid] at ht
  simp only [cauchyGrid, Nat.cast_pow, Nat.cast_ofNat, ← hL] at ht ⊢
  rw [hL2]
  refine Finset.prod_nbij' (fun q => if q < t then t - q else t - q + 2 * L)
    (fun r => if -L ≤ t - r then t - r else t - r + 2 * L) ?_ ?_ ?_ ?_ ?_
  iterate 4
    intro x hx
    simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_Ioo] at hx ⊢
    split_ifs <;> omega
  intro q hq
  simp only [Finset.mem_erase, Finset.mem_Ico] at hq
  have hne : t - q ≠ 0 := by omega
  have habs : |t - q| < 2 ^ (a + 1) := by rw [hL2, abs_lt]; omega
  have h2L : (2 : ℚ) * (L : ℚ) = 2 ^ (a + 1) := by exact_mod_cast hL2.symm
  have hadd := padicValuation_add_two_pow hne habs
  push_cast at hadd
  split_ifs
  · push_cast; rfl
  · push_cast
    rw [h2L]
    exact hadd.symm

/-- **`v₂(C'(t)) = v₂(C'(0))` on the grid** of `L = 2 ^ a` slots, where
`C'(t) = ∏_{q ∈ S, q ≠ t} (t - q)`. -/
theorem padicValuation_prod_sub_eq {a : ℕ} {t : ℤ} (ht : t ∈ cauchyGrid (2 ^ a)) :
    Rat.padicValuation 2 (∏ q ∈ (cauchyGrid (2 ^ a)).erase t, ((t : ℚ) - q)) =
      Rat.padicValuation 2 (∏ q ∈ (cauchyGrid (2 ^ a)).erase 0, ((0 : ℚ) - q)) := by
  have h0 : (0 : ℤ) ∈ cauchyGrid (2 ^ a) := by
    have : (0 : ℤ) < ((2 ^ a : ℕ) : ℤ) := by positivity
    rw [mem_cauchyGrid]
    exact ⟨by linarith, this⟩
  rw [padicValuation_prod_sub_eq_prod_Ioo ht]
  exact_mod_cast (padicValuation_prod_sub_eq_prod_Ioo h0).symm

/-- Distinct grid points of `L = 2 ^ a` slots differ by at most `a` factors of two. -/
theorem padicValuation_two_pow_le_sub {a : ℕ} {t q : ℤ} (ht : t ∈ cauchyGrid (2 ^ a))
    (hq : q ∈ cauchyGrid (2 ^ a)) (hne : q ≠ t) :
    Rat.padicValuation 2 ((2 : ℚ) ^ a) ≤ Rat.padicValuation 2 ((t : ℚ) - q) := by
  rw [mem_cauchyGrid] at ht hq
  push_cast at ht hq
  have hlt : |t - q| < 2 ^ (a + 1) := by
    rw [pow_succ, abs_lt]
    constructor <;> linarith
  exact_mod_cast padicValuation_two_pow_le (sub_ne_zero.mpr hne.symm) hlt

/-! ### The kernel in local coordinates -/

namespace TensorNetwork

/-- The subring `ℤ_(2)` of rationals with odd denominator,
`Valuation.integer (Rat.padicValuation 2)`. Scoped to `Cslib.Circuits.Frontier.TensorNetwork`. -/
scoped notation "ℤ₍₂₎" => Valuation.integer (Rat.padicValuation 2)

end TensorNetwork

open scoped TensorNetwork

private theorem C_mem_lifts_of_le_one {c : ℚ} (hc : Rat.padicValuation 2 c ≤ 1) :
    C c ∈ lifts (ℤ₍₂₎).subtype :=
  C_mem_lifts (ℤ₍₂₎).subtype (⟨c, hc⟩ : ℤ₍₂₎)

/-- A shifted factor `t + α z - q` with `q ≠ t` is `(t - q) (1 + α / (t - q) z)`. -/
private theorem shift_factor {t q α : ℚ} (h : t - q ≠ 0) :
    C t + C α * X - C q = C (t - q) * (1 + C (α / (t - q)) * X) := by
  rw [mul_add, mul_one, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ h, C_sub]
  ring

/-- The kernel in local coordinates, as a product of the shifted factors. -/
private theorem cauchyKernel_comp (L : ℕ) (d : ℤ) (t α : ℚ) :
    (cauchyKernel L d).comp (C t + C α * X) =
      C ((∏ q ∈ (cauchyGrid L).erase 0, ((0 : ℚ) - q))⁻¹) *
        ∏ q ∈ (cauchyGrid L).erase d, (C t + C α * X - C (q : ℚ)) := by
  rw [cauchyKernel, Lagrange.eval_nodal, mul_comp, C_comp, Lagrange.nodal, prod_comp]
  simp only [sub_comp, X_comp, C_comp]

/-- The unit factors `1 + α / (t - q) z` with `q ≠ t` are integral. -/
private theorem prod_one_add_mem_lifts {a : ℕ} {t : ℤ} (ht : t ∈ cauchyGrid (2 ^ a))
    (s : Finset ℤ) (hs : s ⊆ (cauchyGrid (2 ^ a)).erase t) :
    ∏ q ∈ s, (1 + C ((2 : ℚ) ^ (a + 1) / ((t : ℚ) - q)) * X) ∈ lifts (ℤ₍₂₎).subtype := by
  refine Subsemiring.prod_mem _ fun q hq => ?_
  obtain ⟨hqt, hqS⟩ := Finset.mem_erase.mp (hs hq)
  refine add_mem (one_mem _) (mul_mem (C_mem_lifts_of_le_one ?_) (X_mem_lifts _))
  have hle := padicValuation_two_pow_le_sub ht hqS hqt
  have hne : ((t : ℚ) - q) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hqt.symm)
  rw [map_div₀, div_le_one₀ ((Rat.padicValuation 2).pos_iff.mpr hne)]
  refine le_trans ?_ hle
  rw [padicValuation_two_pow, padicValuation_two_pow, WithZero.exp_le_exp]
  omega

/-- A product of differences `t - q` over points `q ≠ t` is nonzero. -/
private theorem prod_sub_ne_zero {t : ℤ} {s : Finset ℤ} (hs : t ∉ s) :
    ∏ q ∈ s, ((t : ℚ) - q) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q hq =>
    sub_ne_zero.mpr fun h => hs (by rw [show t = q by exact_mod_cast h]; exact hq)

/-- Shifted factors at points `q ≠ t` split into a constant and the unit factors. -/
private theorem prod_shift {t : ℤ} (α : ℚ) {s : Finset ℤ} (hs : t ∉ s) :
    ∏ q ∈ s, (C (t : ℚ) + C α * X - C (q : ℚ)) =
      C (∏ q ∈ s, ((t : ℚ) - q)) * ∏ q ∈ s, (1 + C (α / ((t : ℚ) - q)) * X) := by
  calc
    ∏ q ∈ s, (C (t : ℚ) + C α * X - C (q : ℚ)) =
        ∏ q ∈ s, (C ((t : ℚ) - q) * (1 + C (α / ((t : ℚ) - q)) * X)) :=
      Finset.prod_congr rfl fun (q : ℤ) hq => shift_factor
        (sub_ne_zero.mpr fun h => hs (by rw [show t = q by exact_mod_cast h]; exact hq))
    _ = _ := by rw [Finset.prod_mul_distrib, map_prod]

/-- **Lemma D.4, divisibility.** Away from its own node, `d ≠ t`, the Cauchy kernel in local
coordinates `z ↦ W_d(t + α z)`, `α = 2 ^ (a + 1)`, is twice a polynomial with `2`-integral
coefficients: the factor `α z` survives, and `α / (t - d)` is divisible by `2`. -/
theorem exists_cauchyKernel_comp_eq_two_mul {a : ℕ} {t d : ℤ} (ht : t ∈ cauchyGrid (2 ^ a))
    (hd : d ∈ cauchyGrid (2 ^ a)) (hdt : d ≠ t) :
    ∃ P ∈ lifts (ℤ₍₂₎).subtype,
      (cauchyKernel (2 ^ a) d).comp (C (t : ℚ) + C ((2 : ℚ) ^ (a + 1)) * X) = C 2 * P := by
  have htd : t ∈ (cauchyGrid (2 ^ a)).erase d := Finset.mem_erase.mpr ⟨hdt.symm, ht⟩
  set s := ((cauchyGrid (2 ^ a)).erase d).erase t with hs_def
  have hts : t ∉ s := Finset.notMem_erase t _
  have hs : s ⊆ (cauchyGrid (2 ^ a)).erase t := fun q hq => by
    simp only [s, Finset.mem_erase] at hq ⊢
    exact ⟨hq.1, hq.2.2⟩
  have htd' : ((t : ℚ) - d) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hdt.symm)
  have hdt' : d ∈ (cauchyGrid (2 ^ a)).erase t := Finset.mem_erase.mpr ⟨hdt, hd⟩
  have hCt : ∏ q ∈ (cauchyGrid (2 ^ a)).erase t, ((t : ℚ) - q) =
      ((t : ℚ) - d) * ∏ q ∈ s, ((t : ℚ) - q) := by
    rw [hs_def, Finset.erase_right_comm]
    exact (Finset.mul_prod_erase _ (fun q : ℤ => (t : ℚ) - q) hdt').symm
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℚ, C₀ = ∏ q ∈ (cauchyGrid (2 ^ a)).erase 0, ((0 : ℚ) - q) :=
    ⟨_, rfl⟩
  have hC₀ : C₀ ≠ 0 := by
    have := prod_sub_ne_zero (Finset.notMem_erase (0 : ℤ) (cauchyGrid (2 ^ a)))
    push_cast at this
    rwa [hC₀def]
  obtain ⟨c, hc⟩ : ∃ c : ℚ, c = C₀⁻¹ * (2 ^ (a + 1) * ∏ q ∈ s, ((t : ℚ) - q)) := ⟨_, rfl⟩
  refine ⟨C (c / 2) * X * ∏ q ∈ s, (1 + C ((2 : ℚ) ^ (a + 1) / ((t : ℚ) - q)) * X), ?_, ?_⟩
  · refine mul_mem (mul_mem (C_mem_lifts_of_le_one ?_) (X_mem_lifts _))
      (prod_one_add_mem_lifts ht s hs)
    have hc2 : c / 2 =
        2 ^ a * (C₀⁻¹ * ∏ q ∈ (cauchyGrid (2 ^ a)).erase t, ((t : ℚ) - q)) / ((t : ℚ) - d) := by
      rw [hc, hCt, pow_succ]
      field_simp
    have hval :
        Rat.padicValuation 2 (C₀⁻¹ * ∏ q ∈ (cauchyGrid (2 ^ a)).erase t, ((t : ℚ) - q)) = 1 := by
      rw [map_mul, map_inv₀, padicValuation_prod_sub_eq ht, ← hC₀def,
        inv_mul_cancel₀ ((Rat.padicValuation 2).ne_zero_iff.mpr hC₀)]
    rw [hc2, map_div₀, map_mul, hval, mul_one,
      div_le_one₀ ((Rat.padicValuation 2).pos_iff.mpr htd')]
    exact padicValuation_two_pow_le_sub ht hd hdt
  · rw [cauchyKernel_comp, ← Finset.mul_prod_erase _ _ htd, prod_shift _ hts, ← hC₀def,
      show C (t : ℚ) + C ((2 : ℚ) ^ (a + 1)) * X - C (t : ℚ) = C ((2 : ℚ) ^ (a + 1)) * X by ring]
    have h2 : C (2 : ℚ) * C (c / 2) = C c := by rw [← C_mul, mul_div_cancel₀ _ two_ne_zero]
    have hcC : C c = C C₀⁻¹ * (C ((2 : ℚ) ^ (a + 1)) * C (∏ q ∈ s, ((t : ℚ) - q))) := by
      rw [hc, C_mul, C_mul]
    linear_combination
      (-(X * ∏ q ∈ s, (1 + C ((2 : ℚ) ^ (a + 1) / ((t : ℚ) - q)) * X))) * h2 -
        (X * ∏ q ∈ s, (1 + C ((2 : ℚ) ^ (a + 1) / ((t : ℚ) - q)) * X)) * hcC

/-- **Lemma D.4, integrality.** For grid points `t, d` of `L = 2 ^ a` slots, the Cauchy kernel in
local coordinates `z ↦ W_d(t + α z)`, `α = 2 ^ (a + 1)`, has coefficients in `ℤ_(2)`. At its own
node, `d = t`, its constant term is `C'(t) / C'(0)`, of valuation one, and the other factors are
`1 + α / (t - q) z`. -/
theorem cauchyKernel_comp_mem_lifts {a : ℕ} {t d : ℤ} (ht : t ∈ cauchyGrid (2 ^ a))
    (hd : d ∈ cauchyGrid (2 ^ a)) :
    (cauchyKernel (2 ^ a) d).comp (C (t : ℚ) + C ((2 : ℚ) ^ (a + 1)) * X) ∈
      lifts (ℤ₍₂₎).subtype := by
  rcases eq_or_ne d t with rfl | hdt
  · have hts : d ∉ (cauchyGrid (2 ^ a)).erase d := Finset.notMem_erase d _
    rw [cauchyKernel_comp, prod_shift _ hts, ← mul_assoc, ← C_mul]
    refine mul_mem (C_mem_lifts_of_le_one (le_of_eq ?_)) (prod_one_add_mem_lifts ht _ subset_rfl)
    have hC₀ := prod_sub_ne_zero (Finset.notMem_erase (0 : ℤ) (cauchyGrid (2 ^ a)))
    push_cast at hC₀
    rw [map_mul, map_inv₀, padicValuation_prod_sub_eq ht,
      inv_mul_cancel₀ ((Rat.padicValuation 2).ne_zero_iff.mpr hC₀)]
  · obtain ⟨P, hP, h⟩ := exists_cauchyKernel_comp_eq_two_mul ht hd hdt
    rw [h]
    refine mul_mem (C_mem_lifts_of_le_one ?_) hP
    have h2 := padicValuation_two_pow 1
    rw [pow_one] at h2
    rw [h2, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num

end Cslib.Circuits.Frontier
namespace Cslib.Circuits.Frontier

open Polynomial Finset
open scoped TensorNetwork

/-! ### Local kernels over `ℤ_(2)` -/

/-- The Cauchy kernel `W_d` on the grid of `2 ^ a` slots in local coordinates
`z ↦ W_d(t + α z)`, `α = 2 ^ (a + 1)`, as a polynomial over `ℤ_(2)` (Lemma D.4 of
[OpenAI2026ETH]); zero when `t` or `d` is off the grid. -/
noncomputable def localKernel (a : ℕ) (t d : ℤ) : ℤ₍₂₎[X] :=
  if h : t ∈ cauchyGrid (2 ^ a) ∧ d ∈ cauchyGrid (2 ^ a) then
    ((mem_lifts _).mp (cauchyKernel_comp_mem_lifts h.1 h.2)).choose
  else 0

/-- The local kernel is the Cauchy kernel composed with `t + α z`. -/
theorem map_localKernel {a : ℕ} {t d : ℤ} (ht : t ∈ cauchyGrid (2 ^ a))
    (hd : d ∈ cauchyGrid (2 ^ a)) :
    (localKernel a t d).map (ℤ₍₂₎).subtype =
      (cauchyKernel (2 ^ a) d).comp (C (t : ℚ) + C ((2 : ℚ) ^ (a + 1)) * X) := by
  rw [localKernel, dif_pos ⟨ht, hd⟩]
  exact ((mem_lifts _).mp (cauchyKernel_comp_mem_lifts ht hd)).choose_spec

private theorem map_subtype_injective :
    Function.Injective (Polynomial.map (ℤ₍₂₎).subtype) :=
  Polynomial.map_injective _ Subtype.val_injective

/-- **Lemma D.4, divisibility, over `ℤ_(2)`.** Away from its node, the local kernel is twice a
polynomial over `ℤ_(2)`. -/
theorem exists_localKernel_eq_two_mul {a : ℕ} {t d : ℤ} (ht : t ∈ cauchyGrid (2 ^ a))
    (hd : d ∈ cauchyGrid (2 ^ a)) (hdt : d ≠ t) : ∃ Q : ℤ₍₂₎[X], localKernel a t d = C 2 * Q := by
  obtain ⟨P, hP, h⟩ := exists_cauchyKernel_comp_eq_two_mul ht hd hdt
  obtain ⟨Q, rfl⟩ := (mem_lifts _).mp hP
  refine ⟨Q, map_subtype_injective ?_⟩
  rw [map_localKernel ht hd, h, Polynomial.map_mul, Polynomial.map_C]
  congr 2

/-- Every kernel on the grid is `C(T) / C'(0)` divided by `T - d`. -/
private theorem cauchyKernel_mul_X_sub {L : ℕ} {d : ℤ} (hd : d ∈ cauchyGrid L) :
    cauchyKernel L d * (X - C (d : ℚ)) =
      C ((Lagrange.nodal ((cauchyGrid L).erase 0) (Int.cast : ℤ → ℚ)).eval 0)⁻¹ *
        Lagrange.nodal (cauchyGrid L) (Int.cast : ℤ → ℚ) := by
  rw [cauchyKernel, Lagrange.nodal_eq_mul_nodal_erase hd]
  ring

/-- **The kernels of a tile.** For grid points `d₀` and `d = d₀ + 2 ^ (i + 1) j`, with
`t - d₀ = 2 ^ v u₀` and `v ≤ i ≤ a`, the local kernels satisfy
`W_d (u₀ + 2 ^ (a + 1 - v) z - 2 ^ (i + 1 - v) j) = W_{d₀} (u₀ + 2 ^ (a + 1 - v) z)`: both sides
are `C(t + α z) / (C'(0) 2 ^ v)`. -/
theorem localKernel_mul_eq {a i v : ℕ} {t d₀ d j u₀ : ℤ} (ht : t ∈ cauchyGrid (2 ^ a))
    (hd₀ : d₀ ∈ cauchyGrid (2 ^ a)) (hd : d ∈ cauchyGrid (2 ^ a))
    (hdd : d = d₀ + 2 ^ (i + 1) * j) (htd : t - d₀ = 2 ^ v * u₀) (hvi : v ≤ i) (hia : i ≤ a) :
    localKernel a t d * (C (u₀ : ℤ₍₂₎) + C ((2 : ℤ₍₂₎) ^ (a + 1 - v)) * X -
        C ((2 ^ (i + 1 - v) * j : ℤ) : ℤ₍₂₎)) =
      localKernel a t d₀ * (C (u₀ : ℤ₍₂₎) + C ((2 : ℤ₍₂₎) ^ (a + 1 - v)) * X) := by
  refine map_subtype_injective ?_
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_C,
    Polynomial.map_X]
  simp only [map_mul, map_intCast, map_pow, map_ofNat, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    map_localKernel ht hd, map_localKernel ht hd₀]
  set Y : ℚ[X] := (t : ℚ[X]) + 2 ^ (a + 1) * X
  -- Multiply both sides by `2 ^ v`, which turns the linear factors into `Y - d` and `Y - d₀`.
  have h1 : (2 : ℚ[X]) ^ v * u₀ = t - d₀ := by exact_mod_cast htd.symm
  have h2 : (2 : ℚ[X]) ^ v * 2 ^ (a + 1 - v) = 2 ^ (a + 1) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have h3 : (2 : ℚ[X]) ^ v * (2 ^ (i + 1 - v) * j) = d - d₀ := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
    exact_mod_cast (sub_eq_of_eq_add' hdd).symm
  have hYd : C ((2 : ℚ) ^ v) * ((u₀ : ℚ[X]) + 2 ^ (a + 1 - v) * X - 2 ^ (i + 1 - v) * (j : ℚ[X])) =
      Y - C (d : ℚ) := by
    simp only [Y, map_pow, map_ofNat, map_intCast]
    linear_combination h1 + h2 * X - h3
  have hYd₀ : C ((2 : ℚ) ^ v) * ((u₀ : ℚ[X]) + 2 ^ (a + 1 - v) * X) = Y - C (d₀ : ℚ) := by
    simp only [Y, map_pow, map_ofNat, map_intCast]
    linear_combination h1 + h2 * X
  have hcomp {e} (he : e ∈ cauchyGrid (2 ^ a)) :
      (cauchyKernel (2 ^ a) e).comp Y * (Y - C (e : ℚ)) =
        (C ((Lagrange.nodal ((cauchyGrid (2 ^ a)).erase 0) (Int.cast : ℤ → ℚ)).eval 0)⁻¹ *
          Lagrange.nodal (cauchyGrid (2 ^ a)) (Int.cast : ℤ → ℚ)).comp Y := by
    rw [← cauchyKernel_mul_X_sub he, mul_comp, sub_comp, X_comp, C_comp]
  refine mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero (n := v) two_ne_zero)) ?_
  rw [mul_left_comm, hYd, mul_left_comm, hYd₀, hcomp hd, hcomp hd₀]

/-! ### Values in a ring where `2` is nilpotent -/

variable {R : Type*} [CommRing R]

/-- The value `W_d(t + α ζ)` of the Cauchy kernel at `T = t + α ζ`, `α = 2 ^ (a + 1)`, in a ring `R`
receiving `ℤ_(2)` through `κ`. -/
noncomputable def kernelValue (κ : ℤ₍₂₎ →+* R) (ζ : R) (a : ℕ) (t d : ℤ) : R :=
  (localKernel a t d).eval₂ κ ζ

/-- The *cross ratio* `ρ = 2 ^ (i + 1) / (T - d₀)` at `T = t + α ζ`: with `t - d₀ = 2 ^ v u₀`, `u₀`
odd, it is `2 ^ (i + 1 - v)` times the inverse of `u₀ + 2 ^ (a + 1 - v) ζ`. -/
noncomputable def crossRatio (a i : ℕ) (t d₀ : ℤ) (ζ : R) : R :=
  2 ^ (i + 1 - padicValInt 2 (t - d₀)) *
    Ring.inverse ((((t - d₀) / 2 ^ padicValInt 2 (t - d₀) : ℤ) : R) +
      2 ^ (a + 1 - padicValInt 2 (t - d₀)) * ζ)

/-- An integer not divisible by `2 ^ (i + 1)` is `2 ^ v` times an odd integer, with `v ≤ i`:
`v` is its `2`-adic valuation. -/
private theorem two_adic_split {n : ℤ} {i : ℕ} (hn : ¬ (2 : ℤ) ^ (i + 1) ∣ n) :
    padicValInt 2 n ≤ i ∧ Odd (n / 2 ^ padicValInt 2 n) ∧
      n = 2 ^ padicValInt 2 n * (n / 2 ^ padicValInt 2 n) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  have hdvd : (2 : ℤ) ^ padicValInt 2 n ∣ n := by exact_mod_cast padicValInt_dvd (p := 2) n
  have hsplit := (Int.mul_ediv_cancel' hdvd).symm
  refine ⟨?_, ?_, hsplit⟩
  · by_contra h
    exact hn (by exact_mod_cast (padicValInt_dvd_iff (p := 2) (i + 1) n).mpr (Or.inr (by omega)))
  · rw [← Int.not_even_iff_odd, even_iff_two_dvd]
    rintro ⟨c, hc⟩
    have : (2 : ℤ) ^ (padicValInt 2 n + 1) ∣ n := ⟨c, by
      calc n = 2 ^ padicValInt 2 n * (n / 2 ^ padicValInt 2 n) := hsplit
        _ = 2 ^ padicValInt 2 n * (2 * c) := by rw [hc]
        _ = 2 ^ (padicValInt 2 n + 1) * c := by ring⟩
    have h := (padicValInt_dvd_iff (p := 2) (padicValInt 2 n + 1) n).mp (by exact_mod_cast this)
    omega

/-- The cross ratio is even when `2 ^ (i + 1) ∤ t - d₀`: the `2`-adic valuation `v` of `t - d₀`
is then at most `i`. -/
private theorem two_dvd_crossRatio {a i : ℕ} {t d₀ : ℤ} (ζ : R)
    (hcross : ¬ (2 : ℤ) ^ (i + 1) ∣ t - d₀) : (2 : R) ∣ crossRatio a i t d₀ ζ := by
  have hvi := (two_adic_split hcross).1
  have heq : i + 1 - padicValInt 2 (t - d₀) = i - padicValInt 2 (t - d₀) + 1 := by omega
  rw [crossRatio, heq, pow_succ]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

/-- Write `t - d₀ = 2 ^ v u₀` with `u₀` odd. If `2` is nilpotent, `2 ^ (i + 1) ∤ t - d₀` and
`i ≤ a`, then the element `u₀ + 2 ^ (a + 1 - v) ζ` that `crossRatio a i t d₀ ζ` inverts is a unit:
`v ≤ i ≤ a`, so it is `1` plus a nilpotent multiple of `2`. -/
theorem isUnit_crossRatio_denom {p a i : ℕ} (hp : (2 : R) ^ p = 0) (hia : i ≤ a) {t d₀ : ℤ}
    (hcross : ¬ (2 : ℤ) ^ (i + 1) ∣ t - d₀) (ζ : R) :
    IsUnit ((((t - d₀) / 2 ^ padicValInt 2 (t - d₀) : ℤ) : R) +
      2 ^ (a + 1 - padicValInt 2 (t - d₀)) * ζ) := by
  obtain ⟨hvi, ⟨c, hc⟩, -⟩ := two_adic_split hcross
  have heq : a + 1 - padicValInt 2 (t - d₀) = a - padicValInt 2 (t - d₀) + 1 := by omega
  rw [hc, heq, pow_succ]
  convert (IsNilpotent.isUnit_one_add (r := 2 * ((c : R) + 2 ^ (a - padicValInt 2 (t - d₀)) * ζ))
    ⟨p, by rw [mul_pow, hp, zero_mul]⟩) using 1
  push_cast
  ring

/-- **The geometric expansion (D.12).** Let `2 ^ p = 0` in `R`, and let `d₀` and
`d = d₀ + 2 ^ (i + 1) j` be grid points of `2 ^ a` slots with `2 ^ (i + 1) ∤ t - d₀` and `i ≤ a`.
Then
`W_d(T) = ∑_{b < p} W_{d₀}(T) ρ ^ b j ^ b` at `T = t + α ζ`, with `ρ = crossRatio a i t d₀ ζ`. -/
theorem kernelValue_eq_sum (κ : ℤ₍₂₎ →+* R) (ζ : R) {p a i : ℕ} (hp : (2 : R) ^ p = 0)
    {t d₀ d j : ℤ} (ht : t ∈ cauchyGrid (2 ^ a)) (hd₀ : d₀ ∈ cauchyGrid (2 ^ a))
    (hd : d ∈ cauchyGrid (2 ^ a)) (hdd : d = d₀ + 2 ^ (i + 1) * j)
    (hcross : ¬ (2 : ℤ) ^ (i + 1) ∣ t - d₀) (hia : i ≤ a) :
    kernelValue κ ζ a t d =
      ∑ b ∈ range p, kernelValue κ ζ a t d₀ * crossRatio a i t d₀ ζ ^ b * (j : R) ^ b := by
  obtain ⟨hvi, -, hsplit⟩ := two_adic_split hcross
  have hU := isUnit_crossRatio_denom hp hia hcross ζ
  set v := padicValInt 2 (t - d₀)
  set u₀ := (t - d₀) / 2 ^ v
  have h : kernelValue κ ζ a t d * ((u₀ : R) + 2 ^ (a + 1 - v) * ζ - 2 ^ (i + 1 - v) * j) =
      kernelValue κ ζ a t d₀ * ((u₀ : R) + 2 ^ (a + 1 - v) * ζ) := by
    have h0 := congrArg (eval₂ κ ζ) (localKernel_mul_eq ht hd₀ hd hdd hsplit hvi hia)
    simp only [eval₂_mul, eval₂_sub, eval₂_add, eval₂_C, eval₂_X] at h0
    simpa only [kernelValue, map_mul, map_pow, map_ofNat, map_intCast, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat] using h0
  -- The unit `U = u₀ + 2 ^ (a + 1 - v) ζ`.
  set U : R := (u₀ : R) + 2 ^ (a + 1 - v) * ζ
  set ρ := crossRatio a i t d₀ ζ
  have hρ : ρ = 2 ^ (i + 1 - v) * Ring.inverse U := rfl
  have hUρ : U * ρ = 2 ^ (i + 1 - v) := by
    rw [hρ, mul_left_comm, Ring.mul_inverse_cancel U hU, mul_one]
  -- Cancel `U`: `W_d (1 - ρ j) = W_{d₀}`.
  have hcancel : kernelValue κ ζ a t d * (1 - ρ * j) = kernelValue κ ζ a t d₀ := by grind
  -- The geometric series inverts `1 - ρ j`, as `(ρ j) ^ p = 0`.
  have hnil : (ρ * j) ^ p = 0 := by
    obtain ⟨c, hc⟩ : (2 : R) ∣ ρ := two_dvd_crossRatio ζ hcross
    rw [hc, mul_assoc, mul_pow, hp, zero_mul]
  have hgeom := mul_neg_geom_sum (ρ * (j : R)) p
  rw [hnil, sub_zero] at hgeom
  calc kernelValue κ ζ a t d
      = kernelValue κ ζ a t d * ((1 - ρ * j) * ∑ b ∈ range p, (ρ * (j : R)) ^ b) := by
        rw [hgeom, mul_one]
    _ = kernelValue κ ζ a t d₀ * ∑ b ∈ range p, (ρ * (j : R)) ^ b := by rw [← mul_assoc, hcancel]
    _ = _ := by simp only [mul_sum, mul_pow, mul_assoc]

/-- **The coefficients of (D.12) have weight `b + 1`.** When `d₀ ≠ t`, the coefficient
`W_{d₀}(T) ρ ^ b` of `j ^ b` is divisible by `2 ^ (b + 1)`. -/
theorem two_pow_dvd_kernelValue_mul_crossRatio_pow (κ : ℤ₍₂₎ →+* R) (ζ : R) {a i : ℕ}
    {t d₀ : ℤ} (ht : t ∈ cauchyGrid (2 ^ a)) (hd₀ : d₀ ∈ cauchyGrid (2 ^ a))
    (hcross : ¬ (2 : ℤ) ^ (i + 1) ∣ t - d₀) (b : ℕ) :
    (2 : R) ^ (b + 1) ∣ kernelValue κ ζ a t d₀ * crossRatio a i t d₀ ζ ^ b := by
  have hd₀t : d₀ ≠ t := by rintro rfl; exact hcross (by rw [sub_self]; exact dvd_zero _)
  obtain ⟨Q, hQ⟩ := exists_localKernel_eq_two_mul ht hd₀ hd₀t
  have hk : kernelValue κ ζ a t d₀ = 2 * Q.eval₂ κ ζ := by
    rw [kernelValue, hQ, eval₂_mul, eval₂_C, map_ofNat]
  obtain ⟨c, hρ⟩ := two_dvd_crossRatio (a := a) ζ hcross
  rw [hk, hρ, mul_pow, pow_succ']
  exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)

/-! ### The modes of a packing -/

/-- A row and a column slot with the same binary digit `i`, at a grid point `t` of valuation `i`:
`t - (y₀ - x)` is not divisible by `2 ^ (i + 1)`, for the residue `y₀ < 2 ^ (i + 1)` of the column
slot. (Otherwise `y₀ ≡ x + 2 ^ i` modulo `2 ^ (i + 1)`, which flips digit `i`.) -/
theorem not_dvd_sub_sub_of_testBit_eq {t : ℤ} {i x y₀ : ℕ} (hti : (2 : ℤ) ^ i ∣ t)
    (hti' : ¬ (2 : ℤ) ^ (i + 1) ∣ t) (hy₀ : y₀ < 2 ^ (i + 1)) (hbit : x.testBit i = y₀.testBit i) :
    ¬ (2 : ℤ) ^ (i + 1) ∣ t - ((y₀ : ℤ) - x) := by
  rintro ⟨n, hn⟩
  obtain ⟨m, rfl⟩ := hti
  have hm : ¬ (2 : ℤ) ∣ m := fun ⟨c, hc⟩ => hti' ⟨c, by rw [hc, pow_succ]; ring⟩
  obtain ⟨c, rfl⟩ : ∃ c, m = 2 * c + 1 := ⟨m / 2, by omega⟩
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide] at hbit
  set K := 2 ^ i with hK
  have hKpos : 0 < K := by positivity
  have hpow : (2 : ℤ) ^ i = K := mod_cast hK.symm
  have hy₀' : y₀ < K * 2 := by simpa only [pow_succ, ← hK] using hy₀
  rw [pow_succ, hpow, mul_comm (K : ℤ) 2] at hn
  -- Digit `i` of both is `h`; write `x = K (2 q + h) + lx` and `y₀ = K h + ly`.
  have hy₀K : y₀ / K < 2 := Nat.div_lt_of_lt_mul hy₀'
  have hh : x / K % 2 = y₀ / K := by grind
  have hx : K * (2 * (x / K / 2) + y₀ / K) + x % K = x := by
    rw [← hh, Nat.div_add_mod (x / K) 2, Nat.div_add_mod x K]
  have hy := Nat.div_add_mod y₀ K
  have hlx := Nat.mod_lt x hKpos
  have hly := Nat.mod_lt y₀ hKpos
  generalize x / K / 2 = q, y₀ / K = h, x % K = lx, y₀ % K = ly at hx hy hlx hly
  subst hx hy
  -- Then `0 < K + lx - ly < 2 K` would be a multiple of `2 K`.
  push_cast at hn
  have hlx' : (lx : ℤ) < K := mod_cast hlx
  have hly' : (ly : ℤ) < K := mod_cast hly
  have h2K : (0 : ℤ) ≤ 2 * K := by positivity
  have hw : (K : ℤ) + lx - ly = 2 * K * (n - c - q) := by linear_combination hn
  have h1 : 0 < n - c - q :=
    pos_of_mul_pos_right (by linarith [Int.natCast_nonneg lx]) h2K
  have h2 : n - c - q < 1 :=
    lt_of_mul_lt_mul_left (by linarith [Int.natCast_nonneg ly] :
      2 * (K : ℤ) * (n - c - q) < 2 * K * 1) h2K
  omega

namespace TensorNetwork
variable {E P : Type*}
noncomputable def cauchyValueMatrix [DecidableEq P] (κ : ℤ₍₂₎ →+* R) (ζ : R) (a : ℕ)
    (t : ℤ) (packet : E → P) (slot : E → ℕ) : Matrix E E R :=
  fun e e' => if packet e = packet e' then kernelValue κ ζ a t ((slot e' : ℤ) - slot e) else 0
end TensorNetwork
end Cslib.Circuits.Frontier
