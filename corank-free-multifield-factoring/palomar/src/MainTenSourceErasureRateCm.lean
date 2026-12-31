/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainTenSourceErasureCm
public import MainMarkedHarmonicCm

@[expose] public section

/-! The checked marked recursion absorbs any fixed polynomial
pooled-load norm and the actual finite child harmonic sum. -/
noncomputable section
namespace MainTenSourceErasureRateCm

open Filter Real Finset IntegerInputScales
open FifthWindowCase (topBits)
open MainMarkedLateTotalErasureCm (Key children)
open scoped Topology Classical BigOperators

set_option autoImplicit false

private theorem allowance (C : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ x y : ℝ,x≤(D N)^(3:ℝ) →
      y≤(D N)^(-(5/2:ℝ)*IntegerInputScales.B N) →
      (D N)^C*sqrt x*sqrt y≤(D N)^(-IntegerInputScales.B N) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (max 1 (4*C+6))
  have m1 : (1:ℝ) ≤ (m:ℝ) := (le_max_left _ _).trans hm
  filter_upwards [(InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop).eventually_ge_atTop m,
    geometry] with N size geo
  intro x y hx hy
  let d := D N
  let s := IntegerInputScales.B N
  have dp := zero_lt_one.trans_le geo.1
  have enough : 4*C+6≤ s := by
    have h : (m:ℝ)≤N.size.size := Nat.cast_le.mpr size
    have ds : (1:ℝ) ≤ 10 + (N.size.size:ℝ) := by linarith only [Nat.cast_nonneg (α:=ℝ) N.size.size]
    have z := le_self_pow₀ ds (n:=3) (by decide)
    have h' : (m:ℝ)≤10+N.size.size := by linarith only [h]
    exact ((le_max_right _ _).trans hm).trans (h'.trans z)
  calc
    _ ≤ d^C*sqrt (d^(3:ℝ))*sqrt (d^(-(5/2:ℝ)*s)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hx) (rpow_nonneg dp.le _))
        (sqrt_le_sqrt hy) (sqrt_nonneg _) (mul_nonneg (rpow_nonneg dp.le _) (sqrt_nonneg _))
    _ = d^(C+3/2-(5/4:ℝ)*s) := by
      rw [sqrt_eq_rpow,sqrt_eq_rpow,←rpow_mul dp.le,←rpow_mul dp.le,←rpow_add dp,←rpow_add dp]
      congr 1
      ring
    _ ≤ _ := rpow_le_rpow_of_exponent_le geo.1 (by linarith only [enough])

theorem measured (C : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ (B : ℚ) e' (m : Key B N e'→ℝ),
      e'≤topBits N →
      (∑q : Key B N e',m q/q.val)≤(D N)^(-(5/2:ℝ)*IntegerInputScales.B N) →
      (D N)^C*sqrt (∑q : Key B N e',(1:ℝ)/q.val)*sqrt (∑q : Key B N e',m q/q.val)≤
        (D N)^(-IntegerInputScales.B N) := by
  filter_upwards [allowance C,MainMarkedHarmonicCm.rate] with N rate harmonic
  intro B e' m bound h
  let S := children B N e'
  have sub : S⊆Icc 1 (2^e') := fun q hq=>mem_Icc.mpr
    ⟨(mem_filter.mp hq).2.pos,(mem_Ioc.mp (mem_filter.mp hq).1).2⟩
  have amount : (∑q : Key B N e',(1:ℝ)/q.val)≤(D N)^(3:ℝ) := by
    rw [show (univ : Finset (Key B N e'))=S.attach from Finset.univ_eq_attach S,
      sum_attach S (fun q=>(1:ℝ)/q)]
    exact harmonic e' bound S sub
  exact rate _ _ amount h

end MainTenSourceErasureRateCm

#print axioms MainTenSourceErasureRateCm.measured
