/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateBudget
import all MainPrivateEntropyLimit
import all BitScreenPrice
import all LateInternalGatePrices

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenCutoffs

open Filter Real IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (workScale rootScale workTop timeTop)
open FifthHighBoxes (E)
open MainPrivateEntropyLimit (topRate topCutoff)
open GuardedCantorRecognition (cutoffBits cutoffBitsExact)
open scoped Topology

set_option maxHeartbeats 2700000
set_option maxRecDepth 14000

open private boundedRounding divBounds from MainPrivateEntropyLimit
open private log_work_scale from BitScreenPrice
open private ellipticLog from LateInternalGatePrices

/-- The ten exact binary cutoffs. Their logarithmic heights have
`(j/10)^2/(2 x)` on the work scale, where `x=23/25`. -/
def bits (N : ℕ) (i : Fin 10) : ℕ := (i.val+1)^2*8975*topBits N/1150000

def target (N : ℕ) (i : Fin 10) : ℕ := 2^bits N i

def fraction (i : Fin 10) : ℝ := ((i.val:ℝ)+1)/10

private def multiplier (i : Fin 10) : ℝ := ((i.val:ℝ)+1)^2*8975/1150000

private theorem multiplier_pos (i : Fin 10) : 0 < multiplier i := by unfold multiplier; positivity

private theorem bit_size (i : Fin 10) :
    Tendsto (fun N : ℕ => ((target N i).size:ℝ)/workScale N) atTop
      (𝓝 (multiplier i*topRate)) := by
  have g : Tendsto (fun N : ℕ => (multiplier i*(topBits N:ℝ))/workScale N) atTop
      (𝓝 (multiplier i*topRate)) :=
    by simpa only [mul_div_assoc] using topCutoff.const_mul (multiplier i)
  apply boundedRounding (C:=1) workTop g
  filter_upwards with N
  have ⟨low,high⟩ := divBounds ((i.val+1)^2*8975*topBits N) 1150000 (by decide)
  have e : ((((i.val+1)^2*8975*topBits N):ℕ):ℝ)/1150000=multiplier i*topBits N := by
    unfold multiplier
    push_cast
    ring
  norm_num only [Nat.cast_ofNat] at low high
  rw [e] at low high
  unfold target bits
  rw [Nat.size_pow,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith only [low,high]

private theorem bit_size_top (i : Fin 10) : Tendsto (fun N : ℕ => (target N i).size) atTop atTop := by
  let x := (multiplier i*topRate)/2
  have a : 0 < multiplier i*topRate := mul_pos (multiplier_pos i) (by unfold topRate; positivity)
  have xp : 0<x := half_pos a
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(bit_size i).eventually (lt_mem_nhds (half_lt_self a)),
    workTop.eventually_ge_atTop ((b:ℝ)/x),workTop.eventually_gt_atTop 0] with N rate room wp
  have q := ((div_le_iff₀ xp).mp room).trans_eq (mul_comm _ _)
  exact_mod_cast q.trans ((lt_div_iff₀ wp).mp rate).le

private theorem bit_log_scale (i : Fin 10) :
    Tendsto (fun N : ℕ => log ((target N i).size:ℝ)/lam N) atTop (𝓝 (2/3:ℝ)) := by
  have a : 0 < multiplier i*topRate := mul_pos (multiplier_pos i) (by unfold topRate; positivity)
  have ratio := (continuousAt_log a.ne').tendsto.comp (bit_size i)
  have tiny := ratio.mul lamTop.inv_tendsto_atTop
  rw [mul_zero] at tiny
  have h := tiny.add log_work_scale
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [workTop.eventually_gt_atTop 0] with N wp
  have sp : 0<((target N i).size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr (Nat.pow_pos (by decide)))
  change log (((target N i).size:ℝ)/workScale N)*(lam N)⁻¹+log (workScale N)/lam N=_
  rw [log_div sp.ne' wp.ne']
  ring

private theorem second_size (i : Fin 10) :
    Tendsto (fun N : ℕ => ((target N i).size.size:ℝ)*log 2/lam N) atTop (𝓝 (2/3:ℝ)) := by
  have h := (InputDegreeScale.firstBits.comp (bit_size_top i)).mul (bit_log_scale i)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [(bit_size_top i).eventually_gt_atTop 1,lamTop.eventually_gt_atTop 0] with N large lp
  have nz : log ((target N i).size:ℝ)≠0 := (log_pos (Nat.one_lt_cast.mpr large)).ne'
  change (_/log ((target N i).size:ℝ))*(log ((target N i).size:ℝ)/lam N)=_
  field_simp [nz,lp.ne']

private def smoothBudget (N : ℕ) (i : Fin 10) : ℝ :=
  sqrt (((target N i).size:ℝ)*((target N i).size.size:ℝ))*log 2

private theorem smooth_budget_rate (i : Fin 10) :
    Tendsto (fun N : ℕ => smoothBudget N i/H N) atTop (𝓝 (fraction i*sqrt (25/69:ℝ))) := by
  have first := (bit_size i).mul_const (log 2)
  have coefficient : multiplier i*topRate*log 2 = (fraction i)^2*(25/46:ℝ) := by
    unfold multiplier topRate fraction
    field_simp [(log_pos (by norm_num : (1:ℝ)<2)).ne']; ring
  rw [coefficient] at first
  have h := (first.mul (second_size i)).sqrt
  have fp : 0≤fraction i := by unfold fraction; positivity
  rw [show (fraction i)^2*(25/46:ℝ)*(2/3)=(fraction i)^2*(25/69:ℝ) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq fp] at h
  apply h.congr'
  filter_upwards [timeTop.eventually_gt_atTop 0] with N hp
  have id : workScale N*lam N=(H N)^2 := by
    change (rootScale N*(rootScale N*lam N))*lam N=(rootScale N*lam N)^2
    ring
  have l2 : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  change sqrt (((((target N i).size:ℝ)/workScale N)*log 2)*
    (((target N i).size.size:ℝ)*log 2/lam N))=smoothBudget N i/H N
  rw [div_mul_eq_mul_div,div_mul_div_comm,id,sqrt_div (by positivity),sqrt_sq hp.le]
  unfold smoothBudget
  rw [show ((target N i).size:ℝ)*log 2*(((target N i).size.size:ℝ)*log 2)=
    (((target N i).size:ℝ)*((target N i).size.size:ℝ))*(log 2)^2 by ring,
    sqrt_mul (by positivity),sqrt_sq l2]

theorem cutoff_rate (i : Fin 10) :
    Tendsto (fun N : ℕ => E (cutoffBits (target N i))/H N) atTop
      (𝓝 (fraction i*sqrt (25/69:ℝ))) := by
  have rounding : Tendsto (fun N => log 2/H N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using timeTop.inv_tendsto_atTop.const_mul (log 2)
  have upper := (smooth_budget_rate i).add rounding
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (smooth_budget_rate i) upper
  · filter_upwards [timeTop.eventually_gt_atTop 0] with N hp
    unfold smoothBudget E
    rw [cutoffBitsExact,Nat.cast_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (log_nonneg (by norm_num))) hp.le
  · filter_upwards [timeTop.eventually_gt_atTop 0] with N hp
    unfold smoothBudget E
    rw [cutoffBitsExact,Nat.cast_mul,←add_div,←add_one_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (sqrt_nonneg _)).le
      (log_nonneg (by norm_num))) hp.le

end Wave3GPrivateTenCutoffs

#print axioms Wave3GPrivateTenCutoffs.cutoff_rate
