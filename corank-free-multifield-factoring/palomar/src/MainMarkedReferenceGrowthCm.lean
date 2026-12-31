/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedRationalScaleCm
public import MainMarkedReferenceCm
public import Batteries.Tactic.OpenPrivate
import all MainHybridLevelGapCm

@[expose] public section

/-! The actual rational carrier and ordinary smooth reference grow
together on the corrected regular Main levels. -/
noncomputable section
namespace MainMarkedReferenceGrowthCm

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (timeTop rationalCutoff workScale)
open FifthWindowCase (topBits boxBits)
open FifthIncoming (childReference)
open Wave3GPrivateTenMainInputs (width degree fieldHeight)
open MainRetimedCutRecurrenceCm (base)
open MainRetimedMarkedReserveCm (level step)
open MainRetimedMarkedAxisCm (axis)
open MainMarkedSmoothPriceCm (loss)
open private box_bound from MainHybridLevelGapCm
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 6200000

theorem rational (rh : RiemannHypothesis) {B : ℚ} (lo : (9508/10000:ℝ)≤B) :
    ∀ᶠ N : ℕ in atTop, ∀ e q : ℕ, base N B≤e → e≤topBits N → q.Prime →
      LatePrivateCutoffs.units B N<q → q≤2^e →
      exp ((96/100:ℝ)*H N)≤childReference q (rationalCutoff N) (fieldHeight N) (width N B e) := by
  have bp : 0<(B:ℝ) := (by norm_num : (0:ℝ)<9508/10000).trans_le lo
  filter_upwards [MainMarkedRationalScaleCm.relative rh lo,
    (LatePrivateCutoffs.units_limit bp).eventually (Ioi_mem_nhds (show (95/100:ℝ)<B by linarith only [lo])),
    timeTop.eventually_ge_atTop 10000] with N relative cutoff time
  intro e q eLo eHi prime active qcap
  let V := width N B e
  have Hp : 0<H N := by linarith only [time]
  have lp : 0<log (2:ℝ) := log_pos (by norm_num)
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr prime.pos
  have V0 : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have cut := ((lt_div_iff₀ Hp).mp cutoff).le
  have baseEq : 2^base N B=LatePrivateCutoffs.units B N := by
    rw [MainRetimedCutRecurrenceCm.floor_eq,Wave3GMainRetimedStop.cutoff]
  rw [←baseEq,Nat.cast_pow,Nat.cast_ofNat,log_pow] at cut
  have box := (Rat.cast_le (K:=ℝ)).mpr (box_bound e (Wave3GPrivateTenMainInputs.base N B))
  push_cast at box
  rw [←MainRetimedCutRecurrenceCm.floor_eq] at box
  have w := mul_le_mul_of_nonneg_left box lp.le
  have qLog := log_le_log q0 (Nat.cast_le.mpr qcap)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at qLog
  have VLog : log (V:ℝ)=(boxBits e (base N B):ℝ)*log 2 := by
    unfold V width
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,←MainRetimedCutRecurrenceCm.floor_eq]
  have raw : exp ((968/1000:ℝ)*H N)≤(V:ℝ)^2/q := by
    apply (le_log_iff_exp_le (div_pos (sq_pos_of_pos V0) q0)).mp
    rw [log_div (pow_ne_zero _ V0.ne') q0.ne',log_pow,VLog]
    norm_num
    nlinarith only [cut,w,qLog,mul_nonneg (Nat.cast_nonneg (α:=ℝ) e) lp.le,Hp.le]
  have rel := relative e q eLo eHi prime active
  have joined := (mul_le_mul_of_nonneg_right raw (show 0≤(1/4096:ℝ)*exp (-((6/10000:ℝ)*H N)) by positivity)).trans rel
  have log2 : log 2≤1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have log4096 : log 4096≤12 := by
    rw [show (4096:ℝ)=2^12 by norm_num,log_pow]; norm_num; linarith only [log2]
  have paid : exp ((96/100:ℝ)*H N)≤exp ((968/1000:ℝ)*H N)*((1/4096:ℝ)*exp (-((6/10000:ℝ)*H N))) := by
    rw [show (1/4096:ℝ)=exp (-log 4096) by rw [one_div,exp_neg,exp_log (by norm_num)],←exp_add,←exp_add]
    exact exp_le_exp.mpr (by linarith only [log4096,time])
  exact paid.trans joined

theorem products (rh : RiemannHypothesis) {B : ℚ} (lo : (9508/10000:ℝ)≤B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ n j q h : ℕ, n+2=degree N → 6≤j →
      let e := level N B j
      let fast := BitPrivateNumberSchedule.high N e
      let y := step N B e fast
      let V := width N B e
      let M := fieldHeight N
      q.Prime → LatePrivateCutoffs.units B N<q → 2^y < q → q≤2^e → y≠base N B →
      base N B≤e → e≤topBits N → 0<h → h≤M*V → log (h:ℝ)≤2*workScale N →
      ∀ v : ℕ×ℕ, 0<v.2 → v.1≤v.2 → (V:ℝ)/2≤v.2 → v.2≤V →
      exp ((2/1000:ℝ)*H N)≤childReference q (rationalCutoff N) M V*FixedContentBand.dens y ⌊axis N B (n+2) q h v⌋₊ 1 := by
  have lo' : (9508/10000:ℚ)≤B := (Rat.cast_le (K:=ℝ)).mp (by simpa only [Rat.cast_div,Rat.cast_ofNat] using lo)
  filter_upwards [rational rh lo,MainMarkedReferenceCm.continuation rh lo' hi,timeTop.eventually_gt_atTop 0]
    with N ref sm Hp
  intro n j q h deg tail e fast y V M qp above active range regular eLo eHi hp hmax logh v den num left right
  have a := ref e q eLo eHi qp above range
  have b := sm n j q h deg tail active range regular hp hmax logh v den num left right
  have joined := mul_le_mul a b (exp_pos _).le ((exp_pos _).le.trans a)
  rw [←exp_add] at joined
  apply (exp_le_exp.mpr ?_).trans joined
  have maxLoss : loss fast≤(941/1000:ℝ) := by cases fast <;> norm_num [loss]
  linarith only [mul_le_mul_of_nonneg_right maxLoss Hp.le,Hp.le]

end MainMarkedReferenceGrowthCm

#print axioms MainMarkedReferenceGrowthCm.products
