/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenCutoffs
public import MainPrivatePrefixRate
import all Wave3GPrivateTenCutoffs
import all MainPrivatePrefixRate
import all MainPrivateEntropyLimit
import all LatePrivateCutoffs

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenEntropy

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open MainPrivateEntropyLimit (normCutoff normRate topRate)
open Wave3GPrivateTenCutoffs
open scoped Topology Classical

set_option maxHeartbeats 2700000
open private bit_size multiplier multiplier_pos from Wave3GPrivateTenCutoffs
open private boundedRounding logRootScale from MainPrivateEntropyLimit
open private log_factorial from MainPrivatePrefixRate
open private ceilCast from LatePrivateCutoffs

def mass (i : Fin 10) : ℚ := ((i.val:ℚ)+1)^2/385

/-- Number of distinct primes requested in the scheduled screen window.
The rational expression mirrors the exact stock quota construction. -/
def count (N : ℕ) (i : Fin 10) : ℕ :=
  ⌈(1+1/(N.size.size:ℚ))*mass i*(normTargetBits N:ℚ)/bits N i⌉₊

private def center (N : ℕ) (i : Fin 10) : ℝ :=
  (1+1/(N.size.size:ℝ))*(mass i:ℝ)*(normTargetBits N:ℝ)/bits N i

private theorem tag_limit (i : Fin 10) :
    Tendsto (fun N : ℕ => (bits N i:ℝ)/workScale N) atTop (𝓝 (multiplier i*topRate)) := by
  have inv : Tendsto (fun N : ℕ => 1/workScale N) atTop (𝓝 0) := by
    apply workTop.inv_tendsto_atTop.congr
    intro N
    exact (one_div (workScale N)).symm
  have h := (bit_size i).sub inv
  rw [sub_zero] at h
  apply h.congr
  intro N
  rw [target,Nat.size_pow,Nat.cast_add,Nat.cast_one,add_div,add_sub_cancel_right]

/-- The exact natural ten-screen quotas have the announced root-scale
coefficient for each individual screen. -/
theorem count_scale (i : Fin 10) :
    Tendsto (fun N : ℕ => (count N i:ℝ)/rootScale N) atTop (𝓝 (92/385:ℝ)) := by
  have size : Tendsto (fun N : ℕ => (N.size.size:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop)
  have fac : Tendsto (fun N : ℕ => 1+1/(N.size.size:ℝ)) atTop (𝓝 1) := by
    simpa only [one_div,Pi.inv_apply,add_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).add size.inv_tendsto_atTop
  have nz : multiplier i*topRate≠0 :=
    (mul_pos (multiplier_pos i) (by unfold topRate; positivity)).ne'
  have lim := ((fac.mul normCutoff).div (tag_limit i) nz).const_mul (mass i:ℝ)
  rw [one_mul] at lim
  have scaleEq : (mass i:ℝ)*(normRate/(multiplier i*topRate))=92/385 := by
    have l2 : log 2≠0 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
    have ip : (0:ℝ)<(i.val:ℝ)+1 := by positivity
    unfold mass normRate multiplier topRate
    push_cast
    field_simp [l2,ip.ne']; ring
  rw [scaleEq] at lim
  have base : Tendsto (fun N : ℕ => center N i/rootScale N) atTop (𝓝 (92/385:ℝ)) := by
    apply lim.congr'
    filter_upwards [geometry,scaleTop.eventually_gt_atTop 0,workTop.eventually_gt_atTop 0,
      (tag_limit i).eventually_ne nz] with N geo ap wp hz
    have tp : (bits N i:ℝ)≠0 := (div_ne_zero_iff.mp hz).1
    change (mass i:ℝ) * (((1+1/(N.size.size:ℝ))*((normTargetBits N:ℝ)/log (N:ℝ)))/
      ((bits N i:ℝ)/workScale N)) = _
    rw [←rootIdentity geo.1 geo.2.1]
    unfold center
    field_simp [ap.ne',wp.ne',tp]
  apply boundedRounding (C:=1) scaleTop base
  filter_upwards with N
  have rawNonneg : 0≤center N i := by
    unfold center mass
    push_cast
    positivity
  have eq : count N i=⌈center N i⌉₊ := by
    unfold count center
    have same : (((1+1/(N.size.size:ℚ))*mass i*(normTargetBits N:ℚ)/bits N i:ℚ):ℝ) =
        (1+1/(N.size.size:ℝ))*(mass i:ℝ)*(normTargetBits N:ℝ)/bits N i := by push_cast; rfl
    rw [←same,ceilCast]
  rw [eq]
  have lo := Nat.le_ceil (center N i)
  have hi := (Nat.ceil_lt_add_one rawNonneg).le
  exact ⟨by linarith only [lo],hi⟩

private theorem count_log (i : Fin 10) :
    Tendsto (fun N : ℕ => log (count N i:ℝ)/lam N) atTop (𝓝 (1/3)) := by
  have cp : (0:ℝ)<92/385 := by norm_num
  have logCount := (count_scale i).log cp.ne'
  have debt := logCount.mul lamTop.inv_tendsto_atTop
  rw [mul_zero] at debt
  have h := debt.add logRootScale
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [(count_scale i).eventually (lt_mem_nhds cp),scaleTop.eventually_gt_atTop 0] with N pos ap
  have k0 : 0<(count N i:ℝ) := (div_pos_iff.mp pos).resolve_right
    (fun e => not_lt_of_ge ap.le e.2) |>.1
  change log ((count N i:ℝ)/rootScale N)*(lam N)⁻¹+log (rootScale N)/lam N = _
  rw [log_div k0.ne' ap.ne',←div_eq_mul_inv,←add_div,sub_add_cancel]

theorem window_entropy (i : Fin 10) :
    Tendsto (fun N : ℕ => (count N i:ℝ)*log (count N i:ℝ)/H N)
      atTop (𝓝 (92/1155:ℝ)) := by
  have h := (count_scale i).mul (count_log i)
  rw [show (92/385:ℝ)*(1/3)=92/1155 by norm_num] at h
  apply h.congr
  intro N
  rw [div_mul_div_comm]
  rfl

/-- At the new quota, a bounded harmonic window contributes the
same factorial exponent used by the ten visit ceilings. -/
theorem factorial_price (i : Fin 10) (C ε : ℝ) (Cp : 0<C) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,
      C^(count N i)/(count N i).factorial ≤ exp ((-(92/1155:ℝ)+ε)*H N) := by
  have lim := (count_scale i).mul lamTop.inv_tendsto_atTop
  rw [mul_zero] at lim
  have q : Tendsto (fun N : ℕ => (count N i:ℝ)/H N) atTop (𝓝 0) := by
    apply lim.congr
    intro N
    change ((count N i:ℝ)/rootScale N)*(lam N)⁻¹=(count N i:ℝ)/(rootScale N*lam N)
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
    ring
  have z := (q.const_mul (log C+1)).sub (window_entropy i)
  rw [mul_zero,zero_sub] at z
  filter_upwards [z.eventually (gt_mem_nhds (show -(92/1155:ℝ) < -(92/1155:ℝ)+ε by linarith)),
    timeTop.eventually_gt_atTop 0] with N below Hp
  have fp : 0<(count N i).factorial := Nat.factorial_pos _
  apply (log_le_iff_le_exp (div_pos (pow_pos Cp _) (Nat.cast_pos.mpr fp))).mp
  rw [log_div (pow_pos Cp _).ne' (Nat.cast_pos.mpr fp).ne',log_pow]
  have lt : ((log C+1)*(count N i:ℝ)-(count N i:ℝ)*log (count N i:ℝ))/H N < -(92/1155:ℝ)+ε := by
    rw [sub_div,mul_div_assoc]
    exact below
  have use := ((div_lt_iff₀ Hp).mp lt).le
  linarith only [use,log_factorial (count N i)]

end Wave3GPrivateTenEntropy

#print axioms Wave3GPrivateTenEntropy.count_scale
#print axioms Wave3GPrivateTenEntropy.window_entropy
#print axioms Wave3GPrivateTenEntropy.factorial_price
