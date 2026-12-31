/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's OriginalUniformGaussianEnvelope.axis.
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

public import OriginalUniformGaussianEnvelope
import all OriginalUniformGaussianEnvelope

@[expose] public section

noncomputable section
namespace Wave3GMainFloorGaussian

open Filter Real IntegerInputScales OriginalUniformSignedScales
open scoped Topology

private theorem thetaTwo : GaussianFibres.thetaError 2≤1/2 := by
  let v := exp (-Real.pi*(2:ℝ)^2)
  have piOne : 1≤Real.pi := by linarith only [Real.pi_gt_three]
  have v4 : v≤exp (-4) := exp_le_exp.mpr (by norm_num;linarith only [piOne])
  have five : (5:ℝ)≤exp 4 := by linarith only [add_one_le_exp (4:ℝ)]
  have s : v≤1/5 := by
    have p := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<5) five
    rw [one_div,←exp_neg] at p
    exact v4.trans p
  change 2*(v/(1-v))≤1/2
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by linarith only [s] : 0<1-v)).mpr
  linarith only [s]

theorem axis (κ C : ℝ) (κ0 : 0<κ) (C0 : 256≤C) :
    ∀ᶠ N : ℕ in atTop,∀(e m P : ℕ) (T τ : ℝ),
    0<m → 0<P → 0<T → 0<τ → τ≤1 → (47/50:ℝ)*H N≤levelY e →
    let X := 8*(N.size:ℝ)^11*T
    κ*(ShortDescent.work N+(D N)^(1/3:ℝ)*levelY e)≤
      15*log X-33*log ((m:ℝ)/τ)-15*log (P:ℝ) →
    let L := 2*X/(((2^e:ℕ):ℝ)^C)
    0≤L ∧ (N.size:ℝ)*T≤X/2 ∧
    GaussianFibres.thetaError (1*T/m)≤1/2 ∧ GaussianFibres.thetaError (τ*T/m)≤1/2 ∧
    8*((m:ℝ)+2*L)/T≤exp (-(100*H N)) := by
  have top := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [geometry,top.eventually_ge_atTop (4000/κ),
    InputDegreeScale.logTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)]
    with N g large logN np
  intro e m P T τ mp _pp Tp τp τ1 cut X strict L
  let a := (D N)^(1/3:ℝ)
  let Y := levelY e
  let W := ShortDescent.work N
  have dp := zero_lt_one.trans_le g.1
  have ap : 0<a := rpow_pos_of_pos dp _
  have h1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow g.1 (by norm_num)) g.2.1
  have Hp := zero_lt_one.trans_le h1
  have Yp : 0<Y := (mul_pos (by norm_num : (0:ℝ)<47/50) Hp).trans_le cut
  have js : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have j1 : (1:ℝ)≤N.size := Nat.one_le_cast.mpr (Nat.size_pos.mpr np)
  have jlog : log (N.size:ℝ)≤3*lam N := by
    change 1≤log (N:ℝ) at logN
    have b := logSize np
    have jBound : (N.size:ℝ)≤3*log (N:ℝ) := by linarith only [b,logN]
    have a := log_le_log js jBound
    rw [log_mul (by norm_num) (zero_lt_one.trans_le logN).ne'] at a
    change log (N.size:ℝ)≤log 3+lam N at a
    linarith only [a,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),g.2.1]
  have lamH : lam N≤H N := le_mul_of_one_le_left (zero_le_one.trans g.2.1)
    (one_le_rpow g.1 (by norm_num : (0:ℝ)≤1/3))
  have z8 : 0<8*(N.size:ℝ)^11 := mul_pos (by norm_num) (pow_pos js 11)
  have z32 : 0<32*(N.size:ℝ)^11 := mul_pos (by norm_num) (pow_pos js 11)
  have w8 : log (8*(N.size:ℝ)^11)≤40*H N := by
    rw [log_mul (by norm_num) (pow_pos js 11).ne',log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [jlog,lamH,h1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have w32 : log (32*(N.size:ℝ)^11)≤64*H N := by
    rw [log_mul (by norm_num) (pow_pos js 11).ne',log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [jlog,lamH,h1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)]
  have mr : 0<(m:ℝ) := Nat.cast_pos.mpr mp
  have mt : 1≤(m:ℝ)/τ := (one_le_div τp).mpr (τ1.trans (Nat.one_le_cast.mpr mp))
  have mtlog := log_nonneg mt
  have logX : log X=log (8*(N.size:ℝ)^11)+log T := log_mul z8.ne' Tp.ne'
  have aDebt : 4000≤κ*a := by
    have b : 4000/κ≤a := large
    rw [mul_comm κ a]
    exact (div_le_iff₀ κ0).mp b
  have excess : 4000*H N≤κ*W := by
    change 4000*H N≤κ*(a*H N)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right aDebt Hp.le
  have trim0 := mul_nonneg κ0.le (mul_nonneg ap.le Yp.le)
  have pay : log ((m:ℝ)/(τ*T))≤ -(200*H N) := by
    rw [←div_div,log_div (div_pos mr τp).ne' Tp.ne']
    change κ*(W+a*Y)≤15*log X-33*log ((m:ℝ)/τ)-15*log (P:ℝ) at strict
    rw [mul_add] at strict
    nlinarith only [excess,trim0,strict,mtlog,logX,w8,log_natCast_nonneg P,h1,mul_assoc κ a Y]
  have small : (m:ℝ)/(τ*T)≤exp (-(200*H N)) := (log_le_iff_le_exp (div_pos mr (mul_pos τp Tp))).mp pay
  have two : 2≤τ*T/m := by
    have eg := exp_le_exp.mpr (show -(200*H N)≤ -log 2 by
      linarith only [h1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    rw [exp_neg (log 2),exp_log (by norm_num : (0:ℝ)<2),inv_eq_one_div] at eg
    have t := (div_le_iff₀ (mul_pos τp Tp)).mp (small.trans eg)
    exact (le_div_iff₀ mr).mpr (by linarith only [t])
  have two' := two.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right τ1 Tp.le) mr.le)
  have ym : 0<(((2^e:ℕ):ℝ)) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have den := rpow_pos_of_pos ym C
  have lp : 0<L := div_pos (mul_pos (by norm_num) (mul_pos z8 Tp)) den
  have scalar : (m:ℝ)/T≤exp (-(200*H N)) :=
    (div_le_div_of_nonneg_left mr.le (mul_pos τp Tp) (mul_le_of_le_one_left Tp.le τ1)).trans small
  have dilute : 2*L/T≤exp (-(160*H N)) := by
    rw [show 2*L/T=32*(N.size:ℝ)^11/(((2^e:ℕ):ℝ)^C) by
      dsimp only [L,X];field_simp [Tp.ne',den.ne']; ring]
    apply (log_le_iff_le_exp (div_pos z32 den)).mp
    rw [log_div z32.ne' den.ne',log_rpow ym]
    change log (32*(N.size:ℝ)^11)-C*Y≤_
    change (47/50:ℝ)*H N≤Y at cut
    nlinarith only [w32,cut,h1,mul_le_mul_of_nonneg_right C0 Yp.le]
  have cap : 16*exp (-(160*H N))≤exp (-(100*H N)) := by
    rw [←log_le_log_iff (mul_pos (by norm_num) (exp_pos _)) (exp_pos _),log_mul (by norm_num) (exp_pos _).ne',
      log_exp,log_exp]
    linarith only [h1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
  have tail : 8*((m:ℝ)+2*L)/T≤exp (-(100*H N)) := by
    have s := scalar.trans (exp_le_exp.mpr (by linarith only [h1] : -(200*H N)≤ -(160*H N)))
    rw [mul_div_assoc,add_div]
    linarith only [s,dilute,cap]
  have base : (N.size:ℝ)≤(N.size:ℝ)^11 := le_self_pow₀ j1 (by decide : 11≠0)
  have outer : (N.size:ℝ)*T≤X/2 := by
    have p := mul_le_mul_of_nonneg_right base Tp.le
    have b := mul_nonneg (pow_nonneg js.le 11) Tp.le
    change _≤8*(N.size:ℝ)^11*T/2
    linarith only [p,b]
  exact ⟨lp.le,outer,(GaussianFibres.thetaErrorAntitone (by norm_num) two').trans thetaTwo,
    (GaussianFibres.thetaErrorAntitone (by norm_num) two).trans thetaTwo,tail⟩

end Wave3GMainFloorGaussian

#print axioms Wave3GMainFloorGaussian.axis
