/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenMask
public import MainTopUsableSplit
import all MainTopUsableSplit
import all Wave3GPrivateTenBoxes
import all Wave3GPrivateTenCutoffs

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenSplit

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthIncoming
open Wave3GPrivateTenBoxes Wave3GPrivateTenMask
open PrivateWindowOrderedCharge (Band)
open MainRoutedRational (lowEdge)
open MainPrivateEntropyLimit (topRate)
open Wave3GPrivateTenCutoffs (bits)
open Wave3GPrivateTenEntropy (count)
open scoped Classical Topology BigOperators

open private bottom_scale from Wave3GPrivateTenBoxes
open private multiplier multiplier_pos from Wave3GPrivateTenCutoffs

set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

theorem logEdge : ∀ᶠ N : ℕ in atTop, ∀ i : Bin N,H N≤log (lowEdge i.2.val:ℝ) := by
  let c (j : Fin 10) := multiplier j*topRate
  have cp (j : Fin 10) : 0<c j := mul_pos (multiplier_pos _) (by unfold topRate; positivity)
  have h (j : Fin 10) : ∀ᶠ N : ℕ in atTop, c j/2 < (bottom N j:ℝ)/workScale N :=
    (bottom_scale j).eventually (lt_mem_nhds (half_lt_self (cp j)))
  have r (j : Fin 10) : ∀ᶠ N : ℕ in atTop, 2/((c j/2)*log 2)≤rootScale N :=
    scaleTop.eventually_ge_atTop _
  filter_upwards [eventually_all.mpr h,eventually_all.mpr r,workTop.eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop 1,cutoffs] with N high root wp one ⟨_,large,_⟩
  intro i
  have h₁ : (c i.1/2)*workScale N≤(bottom N i.1:ℝ) := ((lt_div_iff₀ wp).mp (high i.1)).le
  have h₂ : (bottom N i.1:ℝ) ≤ i.2.val := Nat.cast_le.mpr (mem_Icc.mp i.2.property).1
  have l2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have h₃ : 2 ≤ rootScale N*((c i.1/2)*log 2) :=
    (div_le_iff₀ (mul_pos (half_pos (cp i.1)) l2)).mp (root i.1)
  have h₄ := mul_le_mul_of_nonneg_right h₃ (by linarith only [one] : 0≤H N)
  have h₅ := mul_le_mul_of_nonneg_right (h₁.trans h₂) l2.le
  change (c i.1/2)*(rootScale N*H N)*log 2 ≤ (i.2.val:ℝ)*log 2 at h₅
  have e : 1 ≤ i.2.val := (by decide : 1≤4).trans (large i).1
  unfold lowEdge
  rw [Nat.cast_pow,Nat.cast_ofNat, log_pow,Nat.cast_sub e,Nat.cast_one]
  have l2' := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  linarith only [h₄,h₅,l2',one,
    show ((c i.1/2)*(rootScale N*H N))*log 2=rootScale N*((c i.1/2)*log 2)*H N by ring,
    show ((i.2.val:ℝ)-1)*log 2=(i.2.val:ℝ)*log 2-log 2 by ring]

theorem moduli : ∀ᶠ N : ℕ in atTop,∀ i : Bin N,
    log ((4*(3*N):ℕ):ℝ)≤(lowEdge i.2.val:ℝ)^(1/10:ℝ) := by
  filter_upwards [logEdge,geometry,Dtop.eventually_ge_atTop 16,
    Dtop.eventually (TiltedLimits.logBudget 100 (by norm_num : (0:ℝ)<1/3)),
    eventually_gt_atTop (0:ℕ)] with N bound geo big logs N0
  intro i
  let d:=D N
  let P:=lowEdge i.2.val
  have dp : 0<d := zero_lt_one.trans_le geo.1
  have npos : 0<(N:ℝ) := Nat.cast_pos.mpr N0
  have pp : 0<(P:ℝ) := by dsimp [P,lowEdge];positivity
  have mult := le_mul_of_one_le_right (rpow_nonneg dp.le (1/3:ℝ)) geo.2.1
  change d^(1/3:ℝ)≤H N at mult
  have expbound := exp_le_exp.mpr (show log d*(3:ℝ)≤log (P:ℝ)*(1/10) by
    linarith only [bound i,logs,mult,log_nonneg geo.1])
  rw [←rpow_def_of_pos dp,←rpow_def_of_pos pp] at expbound
  have pow3 : d^(3:ℝ)=d^3 := by norm_cast
  rw [pow3] at expbound
  have logN : log (N:ℝ)=d*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
  have sq := mul_le_mul_of_nonneg_left geo.2.2.2.2 dp.le
  have c : log (12:ℝ)≤12 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)]
  have scaled := mul_nonneg (show 0≤d-2 by linarith only [big])
    (show 0≤d^2-12 by nlinarith only [big,sq_nonneg (d-16)])
  have last : log (12:ℝ)+log (N:ℝ)≤d^3 := by
    nlinarith only [scaled,c,logN,sq,big,sq_nonneg (d-16)]
  rw [show 4*(3*N)=12*N by omega,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) npos.ne']
  exact last.trans expbound

theorem supply (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, Odd N → ∀ mask : Mask N,
      (∀ i, (((sourcePrimes (lowEdge i.2.val)).filter (mask i)).card:ℝ)≤
        ((sourcePrimes (lowEdge i.2.val)).card:ℝ)/4) →
      ∀ i, (lowEdge i.2.val:ℝ)/(16*log (2*(lowEdge i.2.val:ℝ)))≤(usable mask i).card := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (UsableSplitSourceBand.positiveSupply rh grh)
  filter_upwards [moduli,logEdge,timeTop.eventually_ge_atTop (log (a:ℝ)),
    eventually_gt_atTop (0:ℕ)] with N mods edge time np
  intro odd mask few i
  have ap : a≤lowEdge i.2.val := by
    by_cases az : a=0
    · simp [az]
    have aux : (a:ℝ)≤lowEdge i.2.val :=
      (log_le_log_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero az)) (by unfold lowEdge; positivity)).mp
        (time.trans (edge i))
    exact_mod_cast aux
  let _ : NeZero (3*N) := ⟨(Nat.mul_pos (by decide) np).ne'⟩
  exact ha _ ap (3*N) ((by decide : Odd 3).mul odd) (mods i) (mask i) (few i)

end Wave3GPrivateTenSplit

#print axioms Wave3GPrivateTenSplit.supply
