/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's OnePointAtInput.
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

public import OnePointAtInput
import all OnePointAtInput

@[expose] public section

noncomputable section
namespace Wave3GProjectedBadMass

open Filter Real IntegerInputScales GaussianFibres GaussianContent
open GaussianSlice (tail)
open PhysicalScalarException ScaleUnitSieve RoundedScoreCutoffs
open GaussianMarginals
open scoped Classical Topology
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000

theorem model (a : ℤ) (h z U : ℕ) (T c x X : ℝ) :
    FibreWeights.mean (GaussianContent.w a h T c)
      (fun i => test h z U x X (GaussianContent.value a h i))=
      GaussianContent.prob a h T c (GaussianProxyMoment.abnormal a h z U x X) := by
  unfold FibreWeights.mean GaussianContent.prob
  rw [tsum_subtype]
  congr 1
  apply tsum_congr
  intro i
  have mem : i∈GaussianProxyMoment.abnormal a h z U x X ↔
      event h z U x X (GaussianContent.value a h i) := by
    simp only [GaussianProxyMoment.abnormal,GaussianProxyMoment.low,GaussianProxyMoment.high,event,
      Set.mem_union,Set.mem_ofPred_eq,or_assoc]
  unfold PhysicalScalarException.test
  by_cases b : i∈GaussianProxyMoment.abnormal a h z U x X
  · simp [Set.indicator_of_mem b,mem.mp b]
  · simp [Set.indicator_of_notMem b,mt mem.mpr b]

/-- The intrinsic projected Gaussian pays the small radial strip,
the outer tail, and the large content score on the stripped cofactor. -/
theorem first : ∀ᶠ N : ℕ in atTop,
    ∀ (a : ℤ) (h : ℕ) (_ : 0<h) (T center R low X : ℝ) (_ : 0<T) (_ : 0≤R) (_ : 0≤low),
    let Λ := (L N)^16
    let z := IntegerPhaseDenominator.z N
    let U := down Λ
    let rate := (L N)^12/20000
    thetaError (T/h)≤1/2 →
    exp (4*Λ)*(h:ℝ)≤T → low/T≤exp (-(Λ/2)) → rate≤Real.pi*R^2/2 →
    |center|+R*T≤X →
    FibreWeights.mean (GaussianContent.w a h T center)
      (fun i => test h z U low X (GaussianContent.value a h i))≤26*exp (-rate) := by
  filter_upwards [SmallScoreAtInput.printed] with N sched
  intro a h hp T center R low X Tp R0 low0 Λ z U rate flat mesh strip rad cover
  obtain ⟨zp,up,pTau,uTau,_,zh,uh,_,de,score⟩ := sched
  let t := tau z
  let f := exp (-rate)
  change rate≤Λ/2 at de
  have Λ0 : 0≤Λ := by dsimp only [Λ]; positivity
  have hp' : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have hT : (h:ℝ)/T≤exp (-(4*Λ)) := by
    rw [exp_neg,←one_div]
    apply (div_le_div_iff₀ Tp (exp_pos _)).mpr
    linarith only [mesh]
  have ub := exp_le_exp.mpr uh
  have zb := exp_le_exp.mpr zh
  rw [exp_log (Nat.cast_pos.mpr up)] at ub
  rw [exp_log (Nat.cast_pos.mpr zp)] at zb
  have prod := mul_le_mul ub zb (Nat.cast_nonneg z) (exp_pos _).le
  have both := mul_le_mul prod hT (div_nonneg hp'.le Tp.le) (mul_nonneg (exp_pos _).le (exp_pos _).le)
  have eq : exp Λ*exp Λ*exp (-(4*Λ))=exp (-(2*Λ)) := by
    rw [←exp_add,←exp_add]
    congr 1
    ring
  change (U:ℝ)*z*((h:ℝ)/T)≤exp Λ*exp Λ*exp (-(4*Λ)) at both
  rw [eq] at both
  have zmesh : (U:ℝ)*z*((h:ℝ)/T)≤f := both.trans (exp_le_exp.mpr (by linarith only [de,Λ0]))
  have hs : (h:ℝ)/T≤f := hT.trans (exp_le_exp.mpr (by linarith only [de,Λ0]))
  have cut : low/T≤f := strip.trans (exp_le_exp.mpr (by linarith only [de]))
  have far : tail R≤f := exp_le_exp.mpr (by linarith only [rad])
  have jm : (4*((U:ℝ)^(-t)*SmoothEuler.euler z (-1+t)+2*((U:ℝ)*z)*((h:ℝ)/T))+
      2*((h:ℝ)/T+2*low/T))+8*tail R≤26*f := by
    change (U:ℝ)^(-t)*SmoothEuler.euler z (-1+t)≤f at score
    rw [mul_assoc 2 ((U:ℝ)*z) ((h:ℝ)/T),mul_div_assoc 2 low T]
    linarith only [score,zmesh,hs,cut,far]
  have bad := GaussianProxyMoment.badMass a h z U hp up T center R low X Tp R0 low0 flat cover
    pTau (lt_of_le_of_lt uTau (by norm_num))
  exact (model a h z U T center low X).trans_le (bad.trans jm)

end Wave3GProjectedBadMass

#print axioms Wave3GProjectedBadMass.first
