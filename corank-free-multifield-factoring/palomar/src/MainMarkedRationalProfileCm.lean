/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainRetimedMarkedReserveCm
public import MainHybridLevelGapCm
public import Wave3GMainNoiseLimit
public import Wave3GMainRetimedStop
public import Batteries.Tactic.OpenPrivate
import all MainHybridLevelGapCm
import all BitAuxiliaryNumberSchedule

@[expose] public section

/-! Uniform numeric bounds for the actual Main rational grid. -/
noncomputable section
namespace MainMarkedRationalProfileCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale scaleTop timeTop workScale workTop rationalCutoff rationalBits rootIdentity tops)
open FifthIncoming (childReference numeratorEnd)
open FifthWindowCase (topBits boxBits)
open FifthHighBoxes (E)
open Wave3GPrivateTenMainInputs (fieldHeight width sigma sigma_pos)
open MainRetimedCutRecurrenceCm (base)
open private box_bound from MainHybridLevelGapCm
open private ceil_cast from BitAuxiliaryNumberSchedule
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 7300000

structure Profile (N M V q : ℕ) : Prop where
  height : 32≤M
  logM : (122/100:ℝ)*workScale N≤log (M:ℝ)
  logMMax : log (M:ℝ)≤(1223/1000:ℝ)*workScale N
  logV : (47/100:ℝ)*H N≤log (V:ℝ)
  logVMax : log (V:ℝ)≤(35/100:ℝ)*workScale N
  logq : (94/100:ℝ)*H N≤log (q:ℝ)
  logX : (121/100:ℝ)*workScale N≤log (numeratorEnd M V:ℝ)
  logXMax : log (numeratorEnd M V:ℝ)≤(158/100:ℝ)*workScale N
  bits : 64≤rationalBits N
  positiveX : 0<numeratorEnd M V
  low : rootScale N/4096≤log (numeratorEnd M V:ℝ)/log (rationalCutoff N:ℝ)
  high : log (numeratorEnd M V:ℝ)/log (rationalCutoff N:ℝ)≤(17/10000:ℝ)*rootScale N
  indexLower : log (numeratorEnd M V:ℝ)/log (rationalCutoff N:ℝ)≤log (rationalCutoff N:ℝ)
  indexUpper : log (rationalCutoff N:ℝ)≤(log (numeratorEnd M V:ℝ)/log (rationalCutoff N:ℝ))^4
  ylo : (1023:ℝ)*H N≤log (rationalCutoff N:ℝ)
  yhi : log (rationalCutoff N:ℝ)≤(1025:ℝ)*H N
  widthBits : log (V:ℝ)≤N.size

theorem reached {B : ℚ} (lo : (9508/10000:ℝ)≤B) (minV : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ e q : ℕ, base N B≤e → e≤topBits N → LatePrivateCutoffs.units B N<q →
      minV≤width N B e ∧ Profile N (fieldHeight N) (width N B e) q := by
  have bp : (0:ℝ)<B := (by norm_num : (0:ℝ)<9508/10000).trans_le lo
  have stockY : ∀ N : ℕ, rationalCutoff N=LatePrivateCutoffs.units 1024 N := by
    intro N
    unfold rationalCutoff rationalBits LatePrivateCutoffs.units
    rw [←ceil_cast,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast]
    norm_num
  filter_upwards [Wave3GPrivateTenMainInputs.field_height_scale.eventually
      (Ioo_mem_nhds (by norm_num : (122/100:ℝ)<500/409) (by norm_num : (500/409:ℝ)<1223/1000)),
    (Wave3GMainNoiseLimit.noise_scale bp).eventually (Iio_mem_nhds (by norm_num [Wave3GMainTerminalRoom.mainNoiseRate] :
      Wave3GMainTerminalRoom.mainNoiseRate<697/1000)),
    (LatePrivateCutoffs.units_limit bp).eventually (Ioi_mem_nhds (show (94/100:ℝ)<B by linarith only [lo])),
    (LatePrivateCutoffs.units_limit (c:=1024) (by norm_num : (0:ℝ)<((1024:ℚ):ℝ))).eventually
      (Ioo_mem_nhds (by norm_num : (1023:ℝ)<((1024:ℚ):ℝ)) (by norm_num : ((1024:ℚ):ℝ)<1025)),
    scaleTop.eventually_ge_atTop 1000000000000,timeTop.eventually_ge_atTop (1000+3*log ((minV:ℝ)+1)),
    workTop.eventually_ge_atTop 10000,InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    IntegerInputScales.geometry,IntegerInputScales.powers 1,eventually_gt_atTop (0:ℕ)]
    with N hm sig baseLim rationalLim rLarge time long size geo power np
  intro e q eLo eHi qlo
  let V := width N B e
  let M := fieldHeight N
  let H₀ := H N
  let W := workScale N
  let R := rootScale N
  let Y := log (rationalCutoff N:ℝ)
  let X := numeratorEnd M V
  have Rp : 0<R := by dsimp only [R]; linarith only [rLarge]
  have wLarge : (10000:ℝ)≤W := long
  have minLog : 0≤log ((minV:ℝ)+1) := log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have timeLarge : (1000:ℝ)≤H₀ := by dsimp only [H₀]; linarith only [time,minLog]
  have Hp : 0<H₀ := by linarith only [timeLarge]
  have Wp : 0<W := mul_pos Rp Hp
  have Mpos : 0<(M:ℝ) := by
    by_contra! bad
    have zero := le_antisymm bad (Nat.cast_nonneg _)
    have lim := (lt_div_iff₀ Wp).mp hm.1
    change _<log (M:ℝ) at lim
    rw [zero,log_zero] at lim
    linarith only [lim,Wp]
  have Mlo := ((lt_div_iff₀ Wp).mp hm.1).le
  have Mhi := ((div_lt_iff₀ Wp).mp hm.2).le
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have Vtop : V≤width N B (topBits N) := by
    unfold V width boxBits
    exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (by
      have m := Nat.mul_le_mul_left 5001 eHi; omega))
  have logV : log (V:ℝ)≤(35/100:ℝ)*W := by
    have a0 : (0:ℝ)<width N B (topBits N) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have v := log_le_log Vp (Nat.cast_le.mpr Vtop)
    have σ := ((div_lt_iff₀ Wp).mp sig).le
    unfold sigma Wave3GPrivateTenMainInputs.top at σ
    push_cast at σ
    have j0 : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
    have j1 : 1≤(N.size:ℝ) := Nat.one_le_cast.mpr (Nat.size_pos.mpr np)
    rw [log_mul (pow_ne_zero _ a0.ne') (pow_ne_zero _ j0.ne'),log_pow,log_pow] at σ
    norm_num at σ
    linarith only [v,σ,log_nonneg j1,Wp]
  have logVlo : (47/100:ℝ)*H₀≤log (V:ℝ) := by
    have h := ((lt_div_iff₀ Hp).mp baseLim).le
    have un : 2^base N B = LatePrivateCutoffs.units B N := by
      rw [MainRetimedCutRecurrenceCm.floor_eq,Wave3GMainRetimedStop.cutoff]
    rw [←un,Nat.cast_pow,Nat.cast_ofNat,log_pow] at h
    have b := (Rat.cast_le (K:=ℝ)).mpr (box_bound e (Wave3GPrivateTenMainInputs.base N B))
    push_cast at b
    rw [←MainRetimedCutRecurrenceCm.floor_eq] at b
    have lb := mul_le_mul_of_nonneg_left b (log_pos (by norm_num : (1:ℝ)<2)).le
    have t := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr eLo : (base N B:ℝ)≤e)
      (log_pos (by norm_num : (1:ℝ)<2)).le
    unfold V width
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,←MainRetimedCutRecurrenceCm.floor_eq]
    nlinarith only [h,lb,t,Hp.le]
  have minFit : minV≤V := by
    have p : (0:ℝ)<(minV:ℝ)+1 := by positivity
    apply Nat.cast_le.mp ((le_add_of_nonneg_right (by norm_num)).trans
      ((log_le_log_iff p Vp).mp (by linarith only [time,logVlo,minLog])))
  have bigM : 32≤M := by
    have h := (log_le_log_iff (by norm_num : (0:ℝ)<32) Mpos).mp
      (by change (122/100:ℝ)*W≤log (M:ℝ) at Mlo
          linarith only [Mlo,wLarge,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)])
    exact_mod_cast h
  have Xp : 0<X := by
    unfold X numeratorEnd
    have level : 16≤M*V := ((by decide : 16≤32).trans bigM).trans (Nat.le_mul_of_pos_right _ (Nat.cast_pos.mp Vp))
    omega
  have x0 : 0<(X:ℝ) := Nat.cast_pos.mpr Xp
  have xLow : (121/100:ℝ)*W≤log (X:ℝ) := by
    have fit : (M:ℝ)*V/16≤X := by
      have eq : tops M V 1=X := by simp [tops,X,numeratorEnd]
      simpa only [eq,Nat.cast_one,mul_one] using AuxiliaryTaggedPopulation.topLower M V 1 (eq.symm ▸ Xp)
    have r := log_le_log (show 0<(M:ℝ)*V/16 by positivity) fit
    rw [log_div (by positivity) (by norm_num),log_mul Mpos.ne' Vp.ne'] at r
    linarith only [Mlo,r,wLarge,log_nonneg (Nat.one_le_cast.mpr (Nat.cast_pos.mp Vp)),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
  have xHigh : log (X:ℝ)≤(158/100:ℝ)*W := by
    have le : (X:ℝ)≤(M:ℝ)*V := by dsimp only [X,numeratorEnd]; exact_mod_cast Nat.div_le_self (M*V) 8
    have pay := log_le_log x0 le
    rw [log_mul Mpos.ne' Vp.ne'] at pay
    linarith only [pay,Mhi,logV,wLarge]
  rw [←stockY N] at rationalLim
  have Ylo : (1023:ℝ)*H₀≤Y := ((lt_div_iff₀ Hp).mp rationalLim.1).le
  have Yhi : Y≤(1025:ℝ)*H₀ := ((div_lt_iff₀ Hp).mp rationalLim.2).le
  have Yp : 0<Y := (mul_pos (by norm_num) Hp).trans_le Ylo
  have Wdef : W=R*H₀ := rfl
  have uLo : R/4096≤log (X:ℝ)/Y := by
    apply (le_div_iff₀ Yp).mpr
    have t := mul_le_mul_of_nonneg_left Yhi Rp.le
    nlinarith only [t,xLow,wLarge,Wdef]
  have uHi : log (X:ℝ)/Y≤(17/10000:ℝ)*R := by
    apply (div_le_iff₀ Yp).mpr
    have t := mul_le_mul_of_nonneg_left Ylo Rp.le
    nlinarith only [t,xHigh,wLarge,Wdef]
  have rawLow : log (X:ℝ)/Y≤Y := by
    have t := mul_le_mul_of_nonneg_left geo.2.1 Rp.le
    rw [mul_one] at t
    change R≤H₀ at t
    linarith only [uHi,Ylo,t,Rp.le]
  have rawHigh : Y≤(log (X:ℝ)/Y)^4 := by
    rw [pow_one] at power
    change L N≤R at power
    have lam := geo.2.2.1.trans (by change _≤2*R; linarith only [power])
    have t := mul_le_mul_of_nonneg_left lam Rp.le
    change H₀≤R*(2*R) at t
    have p := pow_le_pow_left₀ (div_nonneg Rp.le (by norm_num : (0:ℝ)≤4096)) uLo 4
    have largeSq : (1000000000000:ℝ)^2≤R^2 := pow_le_pow_left₀ (by norm_num) rLarge 2
    have c := mul_le_mul_of_nonneg_right largeSq (sq_nonneg R)
    exact (show Y≤(R/4096)^4 by nlinarith only [c,t,Yhi,sq_nonneg R]).trans p
  have e64 : 64≤rationalBits N := by
    have a : Y≤rationalBits N := by
      unfold Y rationalCutoff
      rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
      have b : log 2≤1 := by
        simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)).trans_eq (mul_one _)
    exact_mod_cast (show (64:ℝ)≤rationalBits N by linarith only [a,Ylo,timeLarge])
  have qLog := ((lt_div_iff₀ Hp).mp baseLim).le.trans (log_le_log
    (show 0<(LatePrivateCutoffs.units B N:ℝ) by unfold LatePrivateCutoffs.units; positivity) (Nat.cast_le.mpr qlo.le))
  have vLog : log (V:ℝ)≤N.size := by
    have t := rootIdentity geo.1 geo.2.1
    have nn := log_le_log (Nat.cast_pos.mpr np) (Nat.cast_le.mpr (Nat.lt_size_self N).le)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at nn
    have log2 : log 2≤1 := by
      simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have fit := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α:=ℝ) N.size)
    have rp := mul_le_mul_of_nonneg_right (show (1:ℝ)≤R by linarith only [rLarge]) Wp.le
    change R*W=log (N:ℝ) at t
    nlinarith only [t,nn,fit,rp,logV,wLarge]
  exact ⟨minFit,bigM,Mlo,Mhi,logVlo,logV,qLog,xLow,xHigh,e64,Xp,uLo,uHi,rawLow,rawHigh,Ylo,Yhi,vLog⟩

end MainMarkedRationalProfileCm

#print axioms MainMarkedRationalProfileCm.reached
