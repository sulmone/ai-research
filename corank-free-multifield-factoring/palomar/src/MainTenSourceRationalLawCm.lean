/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainTenSourceRationalShapeCm
public import MainTenSourceRelativeCm
public import OriginalWeightedExcess
import all OriginalWeightedExcess

@[expose] public section

/-! The original rational population, close grid, and sparse-address
mass for a literal ten-tag Main source width. -/
noncomputable section
namespace MainTenSourceRationalLawCm

open Filter Finset Real IntegerInputScales FifthOwnRationalPopulation
open FifthIncoming (fieldPrimes offsets)
open FifthHighBoxes (E)
open MainRoutedSchedule (levelBits)
open Wave3GMainRoute10 (route10)
open Wave3GPrivateTenMainInputs (fieldHeight width δ)
open scoped Topology Classical

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 8700000

structure Result (N M V p : ℕ) : Prop where
  profile : MainTenSourceRationalShapeCm.Shape N M V p
  primeM : primePrice M ≤ (M:ℝ)/32
  primeV : primePrice V ≤ (V:ℝ)/(32*(mesh N:ℝ))
  vol : (V:ℝ)^2/p*((1/1024:ℝ)*exp (-((6/10000:ℝ)*H N))) ≤ reference (rationalCutoff N) M V p
  referenceLarge : exp (workScale N/4000000) ≤ reference (rationalCutoff N) M V p
  addressBad : badChance (mesh N) (rationalCutoff N) M V p ≤ (D N)^(-8*IntegerInputScales.B N)
  box : ∀ Q∈fieldPrimes M,∀ r∈offsets M,¬bad (mesh N) (rationalCutoff N) M V p Q r →
    let m := reference (rationalCutoff N) M V p
    m/2 ≤ (points (rationalCutoff N) M V p Q r).card ∧
    ((points (rationalCutoff N) M V p Q r).card:ℝ) ≤ (5/2:ℝ)*m ∧
    ∀ i∈range (mesh N),∀ k∈range (mesh N),
      ((cellPoints (mesh N) (rationalCutoff N) M V p Q r i k).card:ℝ) ≤ 262145*m/(mesh N:ℝ)^2

theorem reached (rh : RiemannHypothesis) {B : ℚ} (lo : (9508/10000:ℝ) ≤ B) (hi : B ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ i : Fin 10,∀ p : ℕ,p.Prime → LatePrivateCutoffs.units B N < p →
      p ≤ 2^levelBits N (route10 i) → Result N (Wave3GPrivateTenMainInputs.fieldHeight N) (width N B (levelBits N (route10 i))) p := by
  have dp : 0 < δ := by norm_num [δ,TenScreenSchedule.delta_10]
  obtain ⟨u0,population⟩ := eventually_atTop.mp (populationFromRH rh)
  obtain ⟨n0,pv⟩ := eventually_atTop.mp primePriceSmall
  let K := max n0 1
  have K0 : 0 < (K:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 1).trans_le (le_max_right _ _))
  filter_upwards [MainTenSourceRationalShapeCm.geometry lo hi,MainTenSourceRelativeCm.relative rh,
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually AuxiliaryFieldGeometry.priceSmall,
    meshRanges,MainInternalRationalCells.meshLog (by norm_num : (0:ℝ)<1/1000000000),
    scaleTop.eventually_ge_atTop (max (4096*u0) 10000000000),timeTop.eventually_ge_atTop 1000,
    workTop.eventually_ge_atTop (max 1000000000 (300*log (K:ℝ))),
    Dtop.eventually_ge_atTop 50000,
    OriginalWeightedExcess.exponentialReserve 0 5 (1/8000000) (by norm_num) (by norm_num) (by norm_num),
    OriginalWeightedExcess.exponentialReserve 8 0 (1/16000000) (by norm_num) (by norm_num) (by norm_num),
    geometry] with N shape relative mPrice meshes meshSmall large time work dBig reserve tiny geo
  intro j p pp above bound
  let M := Wave3GPrivateTenMainInputs.fieldHeight N
  let V := width N B (levelBits N (route10 j))
  let J := mesh N
  let W := workScale N
  let R := rootScale N
  let y := rationalCutoff N
  let X := tops M V p
  let Y := log (y:ℝ)
  let u := log (X:ℝ)/Y
  let m := reference y M V p
  let rd := (1/1024:ℝ)*exp (-((6/10000:ℝ)*H N))
  let Δ := paidError y M V p
  have sh : MainTenSourceRationalShapeCm.Shape N M V p := shape j p pp above bound
  have M0 : 0 < (M:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 32).trans_le sh.largeM)
  have V0 : 0 < (V:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 32).trans_le sh.largeV)
  have pp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr pp.pos
  have J0 : 0 < (J:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le meshes.1)
  have J1 : 1 ≤ (J:ℝ) := Nat.one_le_cast.mpr ((by decide : 1 ≤ 2).trans meshes.1)
  have W0 : 0 < W := zero_lt_one.trans_le ((by norm_num : (1:ℝ) ≤ 1000000000).trans ((le_max_left _ _).trans work))
  have H0 : 0 < H N := by linarith only [time]
  have Rbig : 10000000000 ≤ R := (le_max_right _ _).trans large
  have JLog : log (J:ℝ) ≤ W/1000000000 := by
    have h : H N≤W := le_mul_of_one_le_left H0.le (by linarith only [Rbig])
    exact le_trans meshSmall (by linarith only [h])
  have Vbig : K ≤ V := Nat.cast_le.mp ((log_le_log_iff K0 V0).mp (by
    have w := (le_max_right _ _).trans work
    linarith only [w,sh.logVMin]))
  have Jfit : (32:ℝ)*J ≤ (V:ℝ)^(1/4:ℝ) := by
    apply (log_le_log_iff (mul_pos (by norm_num) J0) (rpow_pos_of_pos V0 _)).mp
    rw [log_mul (by norm_num) J0.ne',log_rpow V0]
    have ww := (le_max_left (1000000000:ℝ) _).trans work
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32),JLog,sh.logVMin,ww]
  have JV : J ≤ V := by
    have h := Jfit.trans ((rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr ((by decide : 1 ≤ 32).trans sh.largeV))
      (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq (rpow_one _))
    exact Nat.cast_le.mp (show (J:ℝ)≤(V:ℝ) by linarith only [h,J0.le])
  have pV : primePrice V ≤ (V:ℝ)/(32*(J:ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 32*(J:ℝ))).mpr
    refine (mul_le_mul (pv V ((le_max_left _ _).trans Vbig)) Jfit ?_ (rpow_nonneg V0.le _)).trans_eq ?_
    · exact (mul_pos (by norm_num) J0).le
    · rw [←rpow_add V0]
      norm_num
  have pV' : primePrice V ≤ (V:ℝ)/32 := pV.trans (div_le_div_of_nonneg_left V0.le (by norm_num)
    (by linarith only [J1]))
  have uLow : R ≤ 4096*u := by
    have h := mul_le_mul_of_nonneg_right sh.lower (by norm_num : (0:ℝ) ≤ 4096)
    rwa [div_mul_cancel₀ _ (by norm_num : (4096:ℝ)≠0),mul_comm] at h
  have uBig : u0 ≤ u := by
    have a : 4096*u0 ≤ R := (le_max_left _ _).trans large
    linarith only [a,uLow]
  have uTop : u ≤ R := sh.upper.trans (by linarith only [Rbig])
  have X0 : 0 < X := zero_lt_one.trans_le sh.num
  have Y0 : 0 < Y := by
    apply log_pos
    exact Nat.one_lt_cast.mpr (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by have h := sh.bits; omega))
  have uExact : (X:ℝ)=exp (u*Y) := by unfold u; rw [div_mul_cancel₀ _ Y0.ne',exp_log (Nat.cast_pos.mpr X0)]
  obtain ⟨loCell,hiCell⟩ := meshes.2.2 u uLow uTop
  have pop := population u uBig (rationalBits N) J M V p sh.bits meshes.1 sh.largeM sh.largeV JV pp sh.fits sh.num
    sh.mesoscale sh.window uExact loCell hiCell mPrice pV
  have vol : ((V:ℝ)^2/p)*rd ≤ m := relative M V p (Nat.cast_pos.mp M0) sh.largeV pp.pos pV' sh.widthBits
    sh.bits X0 sh.lower sh.upper sh.mesoscale sh.window
  have volLog : exp (W/2000000) ≤ (V:ℝ)^2/p := by
    apply (le_log_iff_exp_le (div_pos (sq_pos_of_pos V0) pp0)).mp
    rw [log_div (sq_pos_of_pos V0).ne' pp0.ne',log_pow]
    exact sh.volume
  have mLower : exp (W/4000000) ≤ m := by
    have r := mul_le_mul_of_nonneg_right Rbig H0.le
    change 10000000000*H N ≤ W at r
    have log1024 : log 1024 ≤ 10 := by
      rw [show (1024:ℝ)=2^10 by norm_num,log_pow]
      norm_num
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have fit : exp (W/4000000) ≤ exp (W/2000000)*rd := by
      unfold rd
      rw [show (1/1024:ℝ)=exp (-log 1024) by rw [one_div,exp_neg,exp_log (by norm_num)],←exp_add,←exp_add,exp_le_exp]
      linarith only [r,time,log1024]
    exact fit.trans ((mul_le_mul_of_nonneg_right volLog (by unfold rd; positivity)).trans vol)
  let C := 4224*log (M:ℝ)*((X*V).size:ℝ)
  have Cbound : C ≤ (D N)^(5:ℝ) := by
    have T0 : 0 < X*V := Nat.mul_pos X0 (Nat.cast_pos.mp V0)
    have boundT : ((X*V:ℕ):ℝ)≤(M:ℝ)^2 := by exact_mod_cast sh.room
    have h := log_le_log (Nat.cast_pos.mpr T0) boundT
    rw [log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    have sz : ((X*V).size:ℝ) ≤ 6*W := by
      have h1 := logSize T0
      have Wbig : 100000 ≤ W := (by norm_num : (100000:ℝ) ≤ 1000000000).trans ((le_max_left _ _).trans work)
      linarith only [h,h1,sh.logMMax,Wbig,W0.le]
    have H2 : W ≤ (D N)^2 := by
      have R1 : 1 ≤ R := one_le_rpow geo.1 (by norm_num)
      have t := (le_mul_of_one_le_left W0.le R1).trans_eq (rootIdentity geo.1 geo.2.1)
      have id : log (N:ℝ)=D N*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
      rw [id] at t
      exact t.trans (by simpa only [pow_two] using mul_le_mul_of_nonneg_left geo.2.2.2.2 (zero_le_one.trans geo.1))
    have W4 := pow_le_pow_left₀ W0.le H2 2
    have scale := mul_le_mul_of_nonneg_right dBig (pow_nonneg (zero_le_one.trans geo.1) 4)
    have price : C ≤ 50000*W^2 := by
      unfold C
      have h := mul_le_mul sh.logMMax sz (Nat.cast_nonneg _) (by positivity : 0 ≤ (1223/1000:ℝ)*W)
      nlinarith only [h,sq_nonneg W]
    rw [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,rpow_natCast]
    exact price.trans ((mul_le_mul_of_nonneg_left W4 (by norm_num)).trans (by nlinarith only [scale]))
  have cSmall : C ≤ exp (W/8000000) := by
    have d0 := zero_lt_one.trans_le geo.1
    have s : exp (-(1/8000000:ℝ)*H N) ≤ (D N)^(-(5:ℝ)) := by simpa only [zero_mul,zero_add] using reserve
    rw [neg_mul,exp_neg,rpow_neg d0.le,←one_div,←one_div,
      div_le_div_iff₀ (exp_pos _) (rpow_pos_of_pos d0 _),one_mul,one_mul] at s
    have h := le_mul_of_one_le_left H0.le (show 1 ≤ R by linarith only [Rbig])
    have q : H N ≤ W := h
    exact Cbound.trans (s.trans (exp_le_exp.mpr (by linarith only [q])))
  have debt := relativeErrorFromRH rh sh.largeM ((exp_pos _).trans_le mLower) mPrice sh.room
  have ratio : Δ/m^2 ≤ exp (-(W/8000000)) := by
    have z := div_le_div₀ (exp_pos _).le cSmall (exp_pos _) mLower
    refine debt.trans (z.trans_eq ?_)
    rw [←exp_sub]
    congr 1
    ring
  have small : (4+(J:ℝ)^4)*Δ/m^2 ≤ (D N)^(-8*IntegerInputScales.B N) := by
    have part := mul_le_mul_of_nonneg_left ratio (show 0 ≤ 4+(J:ℝ)^4 by positivity)
    have huge : log (5*(J:ℝ)^4) ≤ W/16000000 := by
      rw [log_mul (by norm_num) (pow_pos J0 _).ne',log_pow]
      norm_num
      -- A fixed multiplicative constant costs only a fixed logarithm.
      have extra := (le_max_left _ _).trans work
      linarith only [JLog,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5),extra]
    have rate : 4+(J:ℝ)^4 ≤ exp (W/16000000) := by
      have a : 4+(J:ℝ)^4 ≤ 5*(J:ℝ)^4 := by linarith only [one_le_pow₀ (n:=4) J1]
      exact a.trans ((log_le_iff_le_exp (by positivity : 0<5*(J:ℝ)^4)).mp huge)
    have expCost := mul_le_mul_of_nonneg_right rate (exp_pos (-(W/8000000))).le
    rw [←exp_add,show W/16000000+ -(W/8000000)=-(W/16000000) by ring] at expCost
    have reserve : exp (-(W/16000000)) ≤ (D N)^(-8*IntegerInputScales.B N) := by
      have h : H N ≤ W := le_mul_of_one_le_left H0.le (by linarith only [Rbig])
      have a : exp (-(W/16000000)) ≤ exp (-(1/16000000:ℝ)*H N) := exp_le_exp.mpr (by linarith only [h])
      exact a.trans (by simpa only [add_zero,show -(8*IntegerInputScales.B N)=-8*IntegerInputScales.B N by ring] using tiny)
    rw [mul_div_assoc]
    exact part.trans (expCost.trans reserve)
  exact ⟨sh,mPrice,pV,vol,mLower,pop.2.2.1.trans small,pop.2.1⟩

end MainTenSourceRationalLawCm

#print axioms MainTenSourceRationalLawCm.reached
