/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's AuxiliaryCroppedDensity.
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

public import AuxiliaryCroppedDensity
import all AuxiliaryCroppedDensity

@[expose] public section

noncomputable section
namespace Wave3GShiftedEndpoint
open Filter Real IntegerInputScales ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop floorExpLog)
open scoped Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1100000

theorem density (rh : RiemannHypothesis) (δ E δc T K C ε σRate : ℝ)
    (σ : ℕ→ℕ) (σPos : ∀ᶠ N in atTop, 0<σ N)
    (σLimit : Tendsto (fun N => log (σ N:ℝ)/workScale N) atTop (𝓝 σRate))
    (rate0 : 0≤σRate)
    (dp : 0<δ) (ep : 0<E) (dc : 0<δc) (tp : 0<T) (_Cp : 0≤C) (slack : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ (q h b p : ℕ) (t l : ℝ),
    0<q → 0<p → 0<h → (height δ N:ℝ)*(alphabet δ E N:ℝ)/8≤h →
    (h:ℝ)≤(height δ N:ℝ)*(alphabet δ E N:ℝ) →
    (alphabet δ E N:ℝ)/2≤b → b≤alphabet δ E N → 0≤t → t≤1 →
    log (q:ℝ)≤K*H N → log (p:ℝ)≤K*H N →
    let y := alphabet δc T N
    let X := (outer δ N q h b t/(p:ℝ))*((σ N:ℝ)/noise N)
    X/(2*(y:ℝ)^C)≤l → l≤X →
    0<⌊l⌋₊ ∧ exp (-(((1/δ+δ*E+σRate)/(3*T)+ε)*H N))≤SmoothRatios.Ψ y ⌊l⌋₊/(⌊l⌋₊:ℕ) := by
  let a := 1/δ+δ*E+σRate
  have a0 : 0<a := add_pos_of_pos_of_nonneg (add_pos (one_div_pos.mpr dp) (mul_pos dp ep)) rate0
  let shift := fun N => log (σ N:ℝ)-log (noise N:ℝ)
  have shiftLimit : Tendsto (fun N => shift N/workScale N) atTop (𝓝 σRate) := by
    simpa only [shift,sub_div,sub_zero] using σLimit.sub noiseCost
  let L := fun N => center δ E N+shift N-cost δ K N-(2*log 2+C*log (alphabet δc T N:ℝ))
  let U := fun N => center δ E N+shift N+cost δ K N
  have c := (centerScale δ E dp ep).add shiftLimit
  have k := costScale δ K dp
  have small := (workTop.inv_tendsto_atTop.const_mul (2*log 2)).add ((AuxiliaryCroppedDensity.cutoffWork δc T dc tp).const_mul C)
  have low := (c.sub k).sub small
  have high := c.add k
  simp only [sub_zero,add_zero,mul_zero] at low high
  have lo : Tendsto (fun N=>L N/workScale N) atTop (𝓝 a) := low.congr (fun N => by simp only [L,Pi.inv_apply];ring)
  have hi : Tendsto (fun N=>U N/workScale N) atTop (𝓝 a) := high.congr (fun N => by dsimp only [U];ring)
  have yScale := alphabetScale δc T dc tp
  have price := AuxiliaryUniformDensity.density rh a T ε a0 tp slack L U (bits δc T) lo hi yScale
  filter_upwards [price,lo.eventually (lt_mem_nhds a0),workTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ),σPos]
    with N pay Lp wp np σp
  intro q h b p t l qp pp hp hL hU bL bU t0 t1 qhi phi y X retained lU
  have mp : 0<height δ N := by
    by_contra! no
    have mz : height δ N=0 := Nat.eq_zero_of_le_zero no
    rw [mz,Nat.cast_zero,zero_mul] at hU
    exact (not_le_of_gt (Nat.cast_pos.mpr hp : (0 : ℝ) < h)) hU
  obtain ⟨xp0,debt0⟩ := endpoint np mp qp pp hp hL hU bL bU t0 t1 qhi phi
  let X₀ := outer δ N q h b t/(p:ℝ)
  change 0<X₀ at xp0
  change |log X₀-center δ E N|≤cost δ K N at debt0
  have s0 : 0<(σ N:ℝ) := Nat.cast_pos.mpr σp
  have noise0 : 0<(noise N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have xp : 0<X := mul_pos xp0 (div_pos s0 noise0)
  have Xeq : log X = log X₀+shift N := by
    change log (X₀*((σ N:ℝ)/noise N)) = _
    rw [log_mul xp0.ne' (div_pos s0 noise0).ne',log_div s0.ne' noise0.ne']
  have debt : |log X-(center δ E N+shift N)|≤cost δ K N := by
    rw [Xeq,add_sub_add_right_eq_sub]
    exact debt0
  have lowX := (abs_le.mp debt).1
  have highX := (abs_le.mp debt).2
  have yp : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have yc := rpow_pos_of_pos yp C
  have den := mul_pos (by norm_num : (0:ℝ)<2) yc
  have lp := (div_pos xp den).trans_le retained
  have bot := log_le_log (div_pos xp den) retained
  rw [log_div xp.ne' den.ne',log_mul (by norm_num) yc.ne',log_rpow yp] at bot
  have top := log_le_log lp lU
  have l0 : 0<L N := by
    simpa only [zero_mul] using (lt_div_iff₀ wp).mp Lp
  change 0<center δ E N+shift N-cost δ K N-(2*log 2+C*log (y:ℝ)) at l0
  have lbig : log 2≤log l := by linarith only [l0,lowX,bot]
  have z := floorExpLog lbig
  rw [exp_log lp] at z
  obtain ⟨pos,fl,fu⟩ := z
  have lowz : L N≤log (⌊l⌋₊:ℕ) := by
    change center δ E N+shift N-cost δ K N-(2*log 2+C*log (y:ℝ))≤_
    linarith only [lowX,bot,fl]
  have highz : log (⌊l⌋₊:ℕ)≤U N := by dsimp only [U];linarith only [highX,top,fu]
  exact ⟨pos,pay (⌊l⌋₊:ℕ) (Nat.cast_pos.mpr pos) lowz highz⟩

end Wave3GShiftedEndpoint

#print axioms Wave3GShiftedEndpoint.density
