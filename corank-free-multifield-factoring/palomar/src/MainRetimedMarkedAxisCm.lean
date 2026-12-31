/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainRetimedMarkedReserveCm
public import Wave3GTerminalLaw
public import PhysicalOuterSpan
public import Wave3GMainNoiseLimit
public import Batteries.Tactic.OpenPrivate
import all Wave3GTerminalLaw
import all PhysicalOuterSpan
import all LateInternalQuotaCost

@[expose] public section

/-! Bound the actual divided marked radius at every post-prefix
regular frame. The field height and the retained coefficient noise
both enter the estimate. -/
noncomputable section
namespace MainRetimedMarkedAxisCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop)
open FifthWindowCase (timeBits)
open FifthHighBoxes (E)
open Wave3GPrivateTenMainInputs (degree fieldHeight width sigma sigma_pos)
open MainRetimedMarkedReserveCm (step theta width_reserve)
open MainRetimedCutRecurrenceCm (stop)
open private timeRate from LateInternalQuotaCost
open private degreeFits from Wave3GTerminalLaw
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6700000

def axis (N : ℕ) (B : ℚ) (d q h : ℕ) (v : ℕ×ℕ) :=
  PhysicalOuterSpan.axis d (8*(N.size:ℝ)^11*(sigma N B:ℝ)/(q:ℝ)) h v.2 ((v.1:ℝ)/v.2)

theorem overhead {B : ℚ} (bp : (0:ℝ)<B) :
    ∀ᶠ N : ℕ in atTop, ∀ d q h V : ℕ, d=degree N → 0<q → 0<h → h≤fieldHeight N*V →
      ∀ v : ℕ×ℕ, 0<v.2 → v.1≤v.2 → v.2≤V →
      0<axis N B d q h v ∧ log (axis N B d q h v)≤(d:ℝ)*log (V:ℝ)+(961/500:ℝ)*workScale N := by
  have dp : 0 < Wave3GPrivateTenMainInputs.δ := by norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  have du : Wave3GPrivateTenMainInputs.δ < 2 := by norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [Wave3GPrivateTenMainInputs.field_height_scale.eventually
      (Iio_mem_nhds (by norm_num : (500/409:ℝ)<1223/1000)),
    (Wave3GMainNoiseLimit.noise_scale bp).eventually (Iio_mem_nhds (by norm_num [Wave3GMainTerminalRoom.mainNoiseRate] :
      Wave3GMainTerminalRoom.mainNoiseRate<697/1000)),
    AuxiliaryPrintedScales.logBitCost.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/20000)),
    workTop.eventually_ge_atTop 10000,InputDegreeScale.sizeTop.eventually_ge_atTop 64,degreeFits dp du,
    (ActualFieldDegree.scale dp).1.eventually (Ioi_mem_nhds (show (4/5:ℝ)<Wave3GPrivateTenMainInputs.δ by
      norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10])),
    scaleTop.eventually_ge_atTop 1] with N height noise bits big large dim dimLow scale
  intro d q h V deg qpos hpos hmax v den num box
  let W := workScale N
  let M := fieldHeight N
  let σ := sigma N B
  let t := (v.1:ℝ)/v.2
  let R := ‖EvaluationPlane.row d t‖
  let j := (N.size:ℝ)
  have Wp : 0<W := by dsimp only [W]; linarith only [big]
  have Wm : (10000:ℝ)≤W := big
  have dp : 0<d := by
    have lim := (lt_div_iff₀ (show 0<rootScale N by linarith only [scale])).mp dimLow
    change (4/5:ℝ)*rootScale N < degree N at lim
    exact Nat.cast_pos.mp (show (0:ℝ)<d by rw [deg]; linarith only [lim,scale])
  have h0 : 0<(h:ℝ) := Nat.cast_pos.mpr hpos
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qpos
  have b0 : 0<(v.2:ℝ) := Nat.cast_pos.mpr den
  have V0 : 0<(V:ℝ) := Nat.cast_pos.mpr (den.trans_le box)
  have M0 : 0<(M:ℝ) := Nat.cast_pos.mpr (by
    by_contra! nonpositive
    have zero : fieldHeight N=0 := Nat.le_zero.mp nonpositive
    simp only [zero,zero_mul] at hmax
    omega)
  have σ0 : 0<(σ:ℝ) := Nat.cast_pos.mpr (sigma_pos B large)
  have j0 : 0<j := Nat.cast_pos.mpr ((by decide : 0<64).trans_le large)
  have t0 : 0≤t := div_nonneg (Nat.cast_nonneg _) b0.le
  have t1 : t≤1 := (div_le_one b0).mpr (Nat.cast_le.mpr num)
  have R0 : 0<R := zero_lt_one.trans_le (FifthHighEndpoint.rowLower dp t)
  have axisEq : axis N B d q h v = 8*j^11*(σ/(q:ℝ))*(h:ℝ)*(v.2:ℝ)^(d-1)*R := by
    unfold axis PhysicalOuterSpan.axis
    dsimp only [j,σ,R,t]
    ring
  have axisPos : 0<axis N B d q h v := by rw [axisEq]; positivity
  have axisLog : log (axis N B d q h v) = log 8+11*log j+log (σ:ℝ)-log (q:ℝ)+log (h:ℝ)+
      (d-1:ℕ)*log (v.2:ℝ)+log R := by
    rw [axisEq,log_mul (by positivity) R0.ne',log_mul (by positivity) (pow_ne_zero _ b0.ne'),
      log_mul (by positivity) h0.ne',log_mul (by positivity) (div_pos σ0 q0).ne',
      log_mul (by norm_num : (8:ℝ)≠0) (pow_ne_zero _ j0.ne'),log_div σ0.ne' q0.ne',log_pow,log_pow]
    ring
  have hz := log_le_log h0 (show (h:ℝ)≤(M:ℝ)*V by dsimp only [M]; exact_mod_cast hmax)
  rw [log_mul M0.ne' V0.ne'] at hz
  have vb := mul_le_mul_of_nonneg_left (log_le_log b0 (Nat.cast_le.mpr box)) (Nat.cast_nonneg (α:=ℝ) (d-1))
  have qr := log_nonneg (Nat.one_le_cast.mpr qpos)
  have row := (log_le_log R0 (FifthHighEndpoint.rowUpper dp t0 t1)).trans
    (log_le_log (Nat.cast_pos.mpr dp) (Nat.cast_le.mpr (deg.trans_le dim)))
  have jb := ((div_lt_iff₀ Wp).mp bits).le
  have σb := ((div_lt_iff₀ Wp).mp noise).le
  have Mb := ((div_lt_iff₀ Wp).mp height).le
  have degEq : ((d-1:ℕ):ℝ)+1=d := by exact_mod_cast Nat.sub_add_cancel dp
  have widthSum : ((d-1:ℕ):ℝ)*log (V:ℝ)+log (V:ℝ)=(d:ℝ)*log (V:ℝ) := by
    linear_combination log (V:ℝ)*degEq
  exact ⟨axisPos,by linarith only [axisLog,hz,vb,qr,row,jb,σb,Mb,Wm,widthSum,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]⟩

theorem continuation {B : ℚ} (bp : (0:ℝ)<B) :
    ∀ᶠ N : ℕ in atTop, ∀ d e q h : ℕ, d=degree N → stop N < e →
      0<q → 0<h → h≤fieldHeight N*width N B e →
      ∀ v : ℕ×ℕ, 0<v.2 → v.1≤v.2 → v.2≤width N B e → ∀ fast,
      0<axis N B d q h v ∧ log (axis N B d q h v)≤(d:ℝ)*theta fast*E (step N B e fast) := by
  have dp : 0<Wave3GPrivateTenMainInputs.δ := by norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [overhead bp,
    (ActualFieldDegree.scale dp).1.eventually (Ioi_mem_nhds (show (8179/10000:ℝ)<Wave3GPrivateTenMainInputs.δ by
      norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10])),
    timeRate.eventually (Ioi_mem_nhds (by norm_num : (8299/10000:ℝ)<83/100)),
    scaleTop.eventually_ge_atTop 1,timeTop.eventually_ge_atTop 10000] with N cost dl tl larger period
  intro d e q h deg late qpos hpos hmax v den num box fast
  obtain ⟨pos,upper⟩ := cost d q h (width N B e) deg qpos hpos hmax v den num box
  have tp : 0<H N := by linarith only [period]
  have rp : 0<rootScale N := by linarith only [larger]
  have t := ((lt_div_iff₀ tp).mp tl).le
  have log2 : log 2≤1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have small : 1000≤timeBits N := by
    exact_mod_cast (show (1000:ℝ)≤timeBits N by
      have z := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (α:=ℝ) (timeBits N))
      change (8299/10000:ℝ)*H N≤(timeBits N:ℝ)*log 2 at t
      linarith only [t,z,period])
  have d0 := ((lt_div_iff₀ rp).mp dl).le
  have dLo : (8179/10000:ℝ)*rootScale N≤d := by rw [deg]; exact d0
  have costReserve : (961/500:ℝ)*workScale N≤(d:ℝ)*(2839/1000)*E (timeBits N) := by
    have zz := mul_le_mul dLo t (mul_nonneg (by norm_num : (0:ℝ)≤8299/10000) tp.le)
      (by positivity : (0:ℝ)≤d)
    change (961/500:ℝ)*(rootScale N*H N)≤_
    unfold E at t zz ⊢
    nlinarith only [zz,mul_nonneg rp.le tp.le]
  have w := width_reserve B e fast late small
  have raw := (Rat.cast_le (K:=ℝ)).mpr w
  push_cast at raw
  have c := mul_le_mul_of_nonneg_left raw (log_pos (by norm_num : (1:ℝ)<2)).le
  have h := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) d)
  unfold width at upper
  simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow] at upper
  unfold E at costReserve ⊢
  rw [MainRetimedCutRecurrenceCm.floor_eq N B] at h
  exact ⟨pos,by nlinarith only [upper,costReserve,h]⟩

end MainRetimedMarkedAxisCm

#print axioms MainRetimedMarkedAxisCm.continuation
