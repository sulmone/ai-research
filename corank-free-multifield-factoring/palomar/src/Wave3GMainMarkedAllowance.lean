/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's MainRoutedPoolPrices.
Copyright (c) 2026 Adam Brown.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Wave3GMainPooledCells
import all MainRoutedPoolPrices

@[expose] public section

noncomputable section
namespace Wave3GMainMarkedAllowance

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthIncoming
open scoped Classical Topology
open private finiteTagAllowance from MainRoutedPoolPrices
set_option maxHeartbeats 4600000
set_option maxRecDepth 15000

/-- Sum the principal discrepancy over the actual tagged
numerators and the same retained denominator set. -/
theorem allowance {C : ℝ} (C0 : 0≤C) {q y M V P Q J : ℕ} (qp : 0<q)
    (M32 : 32≤M) (V32 : 32≤V) (J0 : 0<J) (hQ : Q∈fieldPrimes M) (yP : y≤P)
    (den : (V:ℝ)/(8*log (V:ℝ))≤(FifthOwnRationalPopulation.dens V).card)
    (qLarge : 16*log (V:ℝ)≤(q:ℝ))
    (tags : ∀p∈sourcePrimes P,
      32*(C*(J:ℝ)^2)*(q:ℝ)^(33/32:ℝ)*(tops M V p:ℝ)^(17/32:ℝ)≤
        ((tagNumerators q y M V p).card:ℝ)) :
    sourceAllowance C q M V P Q ≤ sourceReference q y M V P/(J:ℝ)^2 := by
  have Jp : 0<(J:ℝ) := Nat.cast_pos.mpr J0
  have q0 : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr qp.ne'
  have M0 : 0<M := (by decide : 0<32).trans_le M32
  have each p (hp : p∈sourcePrimes P) :
      OriginalSmoothRationalGrid.allowance C Q q (tops M V p) (V+1)
        (FifthOwnRationalPopulation.dens V) ≤
      ((tagNumerators q y M V p).card:ℝ)*(FifthOwnRationalPopulation.dens V).card/
        (M:ℝ)/(q:ℝ)/(J:ℝ)^2 := by
    have bound := finiteTagAllowance (X:=tops M V p) (M:=M) (V:=V) (q:=q) (Q:=Q)
      (mul_nonneg C0 (sq_nonneg (J:ℝ))) ((tagNumerators q y M V p).card:ℝ)
      M32 V32 qp hQ den qLarge (tags p hp)
    have scale : OriginalSmoothRationalGrid.allowance (C*(J:ℝ)^2) Q q (tops M V p) (V+1)
        (FifthOwnRationalPopulation.dens V) =
        OriginalSmoothRationalGrid.allowance C Q q (tops M V p) (V+1)
          (FifthOwnRationalPopulation.dens V)*(J:ℝ)^2 := by
      unfold OriginalSmoothRationalGrid.allowance
      ring
    rw [scale] at bound
    exact (le_div_iff₀ (sq_pos_of_pos Jp)).mpr bound
  unfold sourceAllowance
  apply (sum_le_sum each).trans_eq
  simp_rw [←sum_div]
  have id := Wave3GMainPooledCells.poolByTag (V:=V) qp M0 yP
  rw [←sum_div] at id
  rw [←id,mul_div_cancel_left₀ _ q0]

/-- The exponent margin at the actual cofactor endpoint pays one
marked tag, its denominator loss, and both mesh powers. -/
theorem tag_price (C : ℝ) (_C0 : 0≤C) :
    ∀ᶠ N in atTop, ∀ (q X : ℕ) (A : ℝ),0<q → 0<X →
    (2/5:ℝ)*workScale N≤log (X:ℝ) →
    log (q:ℝ)≤(2/5:ℝ)*log (X:ℝ) →
    (X:ℝ)*exp (-(4*H N))≤2*A →
    32*(C*(mesh N:ℝ)^2)*(q:ℝ)^(33/32:ℝ)*(X:ℝ)^(17/32:ℝ)≤A := by
  let K := max (64*C) 1
  have Kp : 0<K := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [meshRanges,scaleTop.eventually_ge_atTop 10000,
    timeTop.eventually_ge_atTop 0,workTop.eventually_ge_atTop (1000*log K)]
    with N mesh aBig H0 Wbig
  intro q X A qp Xp XL qL floor
  let J := (FifthOwnRationalPopulation.mesh N:ℝ)
  have jp : 0<J := Nat.cast_pos.mpr ((by decide : 0<2).trans_le mesh.1)
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have x0 : 0<(X:ℝ) := Nat.cast_pos.mpr Xp
  have WH := mul_le_mul_of_nonneg_right aBig H0
  change 10000*H N≤workScale N at WH
  have lg := mesh.2.1
  change log J≤workScale N/10000 at lg
  have h : log K+2*log J+(33/32:ℝ)*log (q:ℝ)+(17/32:ℝ)*log (X:ℝ)+4*H N≤log (X:ℝ) := by
    linarith only [lg,Wbig,WH,XL,qL,H0]
  have e := exp_le_exp.mpr h
  have jId : exp (2*log J)=J^2 := by
    have jlog : log (J^2)=2*log J := by rw [log_pow,Nat.cast_ofNat]
    rw [←jlog,exp_log (sq_pos_of_pos jp)]
  rw [exp_add,exp_add,exp_add,exp_add,exp_log Kp,jId,exp_log x0] at e
  have paid :
      K*J^2*(q:ℝ)^(33/32:ℝ)*(X:ℝ)^(17/32:ℝ)≤(X:ℝ)*exp (-(4*H N)) := by
    rw [rpow_def_of_pos q0,rpow_def_of_pos x0]
    rw [exp_neg,←div_eq_mul_inv]
    apply (le_div_iff₀ (exp_pos _)).mpr
    simpa only [mul_comm (log (q:ℝ)),mul_comm (log (X:ℝ))] using e
  have lead : (64:ℝ)*C≤K := le_max_left _ _
  let D := J^2*(q:ℝ)^(33/32:ℝ)*(X:ℝ)^(17/32:ℝ)
  have D0 : 0≤D := by dsimp only [D]; positivity
  have term := mul_le_mul_of_nonneg_right lead D0
  change 32*(C*J^2)*(q:ℝ)^(33/32:ℝ)*(X:ℝ)^(17/32:ℝ)≤A
  dsimp only [D] at term
  nlinarith only [term,paid,floor]


end Wave3GMainMarkedAllowance

#print axioms Wave3GMainMarkedAllowance.allowance

#print axioms Wave3GMainMarkedAllowance.tag_price
