/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctavePricedCm

@[expose] public section

/-! Bound all remaining marked Main levels at the actual binary
level-stack length. The analytic constants may be any fixed powers. -/
noncomputable section
namespace MainMarkedIterationCm

open Filter Real IntegerInputScales
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 5300000

theorem finite (M : ℕ→ℝ) (h : ℕ) {ε g : ℝ} (ε0 : 0 ≤ ε) (g1 : 1 ≤ g)
    (base : M h ≤ 0) (step : ∀ j < h,M j ≤ ε+g*M (j+1)) :
    ∀ t ≤ h,M (h-t) ≤ (t:ℝ)*ε*g^t := by
  intro t
  induction t with
  | zero => simpa using base
  | succ t ih =>
    intro le
    have advance : h-(t+1)+1=h-t := by omega
    have small : h-(t+1) < h := by omega
    have gt : 0 ≤ g := zero_le_one.trans g1
    have tNonneg := Nat.cast_nonneg (α:=ℝ) t
    have gPow : 1 ≤ g^(t+1) := one_le_pow₀ g1
    have εPow := mul_le_mul_of_nonneg_left gPow ε0
    calc
      _ ≤ ε+g*M (h-(t+1)+1) := step _ small
      _ ≤ ε+g*((t:ℝ)*ε*g^t) := by
        rw [advance]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (ih (by omega)) gt) ε
      _ = ε+(t:ℝ)*ε*g^(t+1) := by rw [pow_succ]; ring
      _ ≤ ((t+1:ℕ):ℝ)*ε*g^(t+1) := by push_cast; nlinarith only [εPow]

theorem amplification (c : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      let h := N.size.size
      let g := (D N)^c
      (h:ℝ)*g^h ≤ (D N)^(B N/4) := by
  let K : ℕ := ⌈4*(c+1)⌉₊+1
  filter_upwards [Dtop.eventually_ge_atTop 2,
      (InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop).eventually_ge_atTop K] with N big many
  intro h g
  let d := D N
  have dp : 0 < d := by linarith only [big]
  have one : 1 ≤ d := by linarith only [big]
  have h0 : 0 ≤ (h:ℝ) := Nat.cast_nonneg _
  have hk : (K:ℝ) ≤ h := Nat.cast_le.mpr many
  have Klow : 4*(c+1) ≤ (K:ℝ) := by
    unfold K
    push_cast
    linarith only [Nat.le_ceil (4*(c+1))]
  have h2 : 4*(c+1)*(h:ℝ) ≤ (h:ℝ)^2 := by
    have w := mul_le_mul_of_nonneg_right (Klow.trans hk) h0
    simpa only [pow_two] using w
  have Bbound : (h:ℝ)^2 ≤ B N := by
    unfold B
    change (h:ℝ)^2 ≤ (10+(h:ℝ))^3
    nlinarith only [h0,sq_nonneg (h:ℝ),pow_nonneg h0 3]
  have power : (h:ℝ) ≤ d^h :=
    (show (h:ℝ) ≤ (2:ℝ)^h by exact_mod_cast (Nat.lt_two_pow_self (n:=h)).le).trans
      (pow_le_pow_left₀ (by norm_num) big h)
  have g0 : 0 ≤ g := rpow_nonneg dp.le _
  calc
    _ ≤ d^h*g^h := mul_le_mul_of_nonneg_right power (pow_nonneg g0 _)
    _ = d^((c+1)*(h:ℝ)) := by
      have sum : d*g=d^(c+1) := by
        change d*d^c=d^(c+1)
        calc
          _ = d^c*d := mul_comm _ _
          _ = d^(c+1) := by nth_rw 2 [←rpow_one d]; rw [←rpow_add dp]
      rw [←mul_pow,sum,←rpow_natCast,←rpow_mul dp.le]
    _ ≤ _ := rpow_le_rpow_of_exponent_le one (by linarith only [h2,Bbound])

theorem rate (c : ℝ) (c0 : 0 ≤ c) :
    ∀ᶠ N : ℕ in atTop,∀ M : ℕ→ℝ,∀ h ≤ N.size.size,
      M h ≤ 0 →
      (∀ j < h,M j ≤ (D N)^(-(11/4:ℝ)*B N)+(D N)^c*M (j+1)) →
      ∀ j ≤ h,M j ≤ (D N)^(-(5/2:ℝ)*B N) := by
  filter_upwards [amplification c,geometry] with N amplifier geo
  intro M h hh base step j jh
  let d := D N
  let ε := d^(-(11/4:ℝ)*B N)
  let g := d^c
  have dp := zero_lt_one.trans_le geo.1
  have ε0 : 0 ≤ ε := rpow_nonneg dp.le _
  have g1 : 1 ≤ g := one_le_rpow geo.1 c0
  have t := finite M h ε0 g1 base step (h-j) (Nat.sub_le _ _)
  rw [show h-(h-j)=j by omega] at t
  have index : h-j ≤ N.size.size := (Nat.sub_le _ _).trans hh
  have large : ((h-j:ℕ):ℝ)*g^(h-j) ≤ d^(B N/4) :=
    (mul_le_mul (Nat.cast_le.mpr index) (pow_le_pow_right₀ g1 index)
      (pow_nonneg (zero_le_one.trans g1) _) (Nat.cast_nonneg _)).trans amplifier
  calc
    _ ≤ ((h-j:ℕ):ℝ)*ε*g^(h-j) := t
    _ = ε*(((h-j:ℕ):ℝ)*g^(h-j)) := by ring
    _ ≤ ε*d^(B N/4) := mul_le_mul_of_nonneg_left large ε0
    _ = _ := by unfold ε; rw [←rpow_add dp]; congr 1; ring

end MainMarkedIterationCm

#print axioms MainMarkedIterationCm.rate
