/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's OriginalMainNearScale.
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

public import OriginalMainNearScale
import all OriginalMainNearScale

@[expose] public section

noncomputable section
namespace Wave3GMainRowLengths

open Filter Real Finset IntegerInputScales OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open PhysicalCentralRows PhysicalPointTest
open FifthWindowCase MainInternalRational MainInternalPhysicalEndpoint FifthIncomingNormalization
open OriginalMainCalibration SignedPhysicalScore
open scoped Topology Classical

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

theorem rowLengths (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀(m P K : ℕ) (T τ f Y : ℝ) {e : ℕ} (o : Request e),
    0<m → K≤m → 0<T → 0<τ → τ≤f → f≤1 → 0≤Y → P=PhysicalProgressionMargin.parent (test o) →
    let R := (N.size:ℝ)
    let X := 8*R^11*T
    let S := f*T
    let len := length (R*S)
    (workScale N+rootScale N*Y)/20≤15*log X-33*log ((m:ℝ)/τ)-15*log (P:ℝ) →
    1≤S ∧ 2*m≤len ∧ 2*(K*(2*P))≤len ∧ rootScale N*Y≤2048*log (len:ℝ) ∧
    (∀ x : ℕ,((x+len:ℕ):ℝ)≤X →
      PhysicalSignedPhase.discrepancy (test o) C m x len≤((len:ℝ)/m)*exp (-H N)/2) := by
  filter_upwards [geometry,scaleTop.eventually_ge_atTop 102400,
    timeTop.eventually_ge_atTop (max 1 (log (4*C)+1)),
    InputDegreeScale.logTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)]
    with N geo big bigH input np
  intro m P K T τ f Y e o mp Km Tp τp τf f1 Y0 parent R X S len strict
  have Hp : 0<H N := zero_lt_one.trans_le ((le_max_left _ _).trans bigH)
  have H1 := (le_max_left (1:ℝ) _).trans bigH
  have Wpay : 102400*H N≤workScale N := mul_le_mul_of_nonneg_right big Hp.le
  have fp := τp.trans_le τf
  have τ1 := τf.trans f1
  have R1 : 1≤R := Nat.one_le_cast.mpr (Nat.size_pos.mpr np)
  have Rp := zero_lt_one.trans_le R1
  have logR : log R≤3*lam N := by
    change 1≤log (N:ℝ) at input
    have b : R≤3*log (N:ℝ) := by dsimp only [R];linarith only [logSize np,input]
    have a := log_le_log Rp b
    rw [log_mul (by norm_num) (zero_lt_one.trans_le input).ne'] at a
    change log R≤log 3+lam N at a
    linarith only [a,geo.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have lamH : lam N≤H N := le_mul_of_one_le_left (zero_le_one.trans geo.2.1)
    (one_le_rpow geo.1 (by norm_num : (0:ℝ)≤1/3))
  let trim := log (8*R^11)
  have trimP : 0<8*R^11 := mul_pos (by norm_num) (pow_pos Rp 11)
  have trimB : trim≤40*H N := by
    dsimp only [trim]
    rw [log_mul (by norm_num) (pow_pos Rp 11).ne',log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [logR,lamH,H1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have mr : 0<(m:ℝ) := Nat.cast_pos.mpr mp
  have pr : 0<(P:ℝ) := Nat.cast_pos.mpr (parent.symm ▸ PhysicalProgressionMargin.parentPos (test o))
  have Sp : 0<S := mul_pos fp Tp
  have Xp : 0<X := mul_pos trimP Tp
  have lSp : S≤(len:ℝ) := by
    have a := Nat.le_ceil (2*(R*S))
    have b := mul_le_mul_of_nonneg_right R1 Sp.le
    change _≤(⌈2*(R*S)⌉₊:ℝ) at a
    change S≤((⌈2*(R*S)⌉₊+2:ℕ):ℝ)
    rw [Nat.cast_add]
    linarith only [a,b,Sp.le]
  have lp := Sp.trans_le lSp
  have Tlog : log X=trim+log T := log_mul trimP.ne' Tp.ne'
  have Slog : log S=log f+log T := log_mul fp.ne' Tp.ne'
  have lm := log_natCast_nonneg m
  have lP := log_natCast_nonneg P
  have tlog := log_nonpos τp.le τ1
  have toF := log_le_log τp τf
  have Ypos := mul_nonneg (by linarith only [big] : 0≤rootScale N) Y0
  have period : log (m:ℝ)-log τ=log ((m:ℝ)/τ) := (log_div mr.ne' τp.ne').symm
  rw [←period] at strict
  have lRoom : log (m:ℝ)+log (P:ℝ)+10≤log S := by linarith only [strict,Tlog,Slog,trimB,Wpay,H1,lm,tlog,toF,Ypos]
  have S1 : 1≤S := by
    apply (log_le_log_iff zero_lt_one Sp).mp
    rw [log_one]
    linarith only [lRoom,lm,lP]
  have fit : 4*(m:ℝ)*P≤(len:ℝ) := by
    apply (log_le_log_iff (mul_pos (mul_pos (by norm_num) mr) pr) lp).mp
    rw [log_mul (mul_pos (by norm_num) mr).ne' pr.ne',log_mul (by norm_num) mr.ne']
    linarith only [lRoom,log_le_log Sp lSp,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have P1 : (1:ℝ)≤P := Nat.one_le_cast.mpr (Nat.cast_pos.mp pr)
  have len₂ : 2*m≤len := by
    exact_mod_cast (show 2*(m:ℝ)≤len by nlinarith only [fit,mul_le_mul_of_nonneg_left P1 mr.le,mr.le])
  have len₄ : 2*(K*(2*P))≤len := by
    have c := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Km : (K:ℝ)≤m) pr.le
    have r : (2:ℝ)*((K:ℝ)*(2*(P:ℝ)))≤len := by nlinarith only [c,fit]
    exact_mod_cast r
  have long : rootScale N*Y≤2048*log (len:ℝ) := by
    linarith only [strict,Tlog,Slog,trimB,Wpay,H1,lm,lP,tlog,toF,Ypos,log_le_log Sp lSp]
  refine ⟨S1,len₂,len₄,long,?_⟩
  intro x xX
  have lenPos := Nat.cast_pos.mp lp
  have endp : 0<((x+len:ℕ):ℝ) := Nat.cast_pos.mpr (lenPos.trans_le (Nat.le_add_left len x))
  have score : log (m:ℝ)*(1/32)+log ((x+len:ℕ):ℝ)*(17/32)+log (P:ℝ)*(15/32)+
      log (m:ℝ)-log (len:ℝ)≤ -(workScale N/1280) := by
    linarith only [strict,Tlog,Slog,trimB,Wpay,Hp,lm,tlog,toF,Ypos,log_le_log Sp lSp,
      log_le_log endp xX]
  have cP : 2*C*exp (-(workScale N/1280))≤exp (-H N)/2 := by
    rcases C0.eq_or_lt with z | pos
    · rw [←z, mul_zero,zero_mul]
      exact (half_pos (exp_pos _)).le
    · apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      have co : 0<4*C := mul_pos (by norm_num) pos
      rw [show 2*C*exp (-(workScale N/1280))*2=4*C*exp (-(workScale N/1280)) by ring]
      rw [←log_le_log_iff (mul_pos co (exp_pos _)) (exp_pos _),log_mul co.ne' (exp_ne_zero _),log_exp,log_exp]
      linarith only [(le_max_right (1:ℝ) _).trans bigH,Wpay,Hp]
  let E := PhysicalSignedPhase.discrepancy (test o) C m x len
  have Eq : E*((m:ℝ)/len)=2*C*exp (log (m:ℝ)*(1/32)+log ((x+len:ℕ):ℝ)*(17/32)+
      log (P:ℝ)*(15/32)+log (m:ℝ)-log (len:ℝ)) := by
    dsimp only [E,PhysicalSignedPhase.discrepancy,SmoothPrefixTransfer.loss]
    rw [PhysicalProgressionMargin.surcharge,←parent]
    rw [rpow_def_of_pos mr,rpow_def_of_pos endp,rpow_def_of_pos pr,exp_sub,exp_add,exp_add,exp_add,exp_log mr,exp_log lp]
    norm_num
    ring
  have p : E*((m:ℝ)/len)≤exp (-H N)/2 := Eq.le.trans
    ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr score) (mul_nonneg (by norm_num) C0)).trans cP)
  calc
    E = (E*((m:ℝ)/len))*((len:ℝ)/m) := by field_simp [mr.ne',lp.ne']
    _ ≤ (exp (-H N)/2)*((len:ℝ)/m) := mul_le_mul_of_nonneg_right p (div_nonneg lp.le mr.le)
    _ = _ := by ring

end Wave3GMainRowLengths

#print axioms Wave3GMainRowLengths.rowLengths
