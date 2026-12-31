/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalClockedBatchCm
public import ScheduledNativeClockCm
public import BitTapePrePrice
public import BitTapeQuotaTransfer
public import BitYProbability
public import Batteries.Tactic.OpenPrivate
import all BitTapePrePrice
import all BitTapeQuotaTransfer
import all BitYProbability
public import PanelRetryClosureCm
import all PanelRetryClosureCm

public section

/-! Reuse the printed preliminary's reached physical trace on the
cofinal packed index and actual Cm countdown. -/
noncomputable section
namespace ScheduledPreliminaryBatchCm

open BitTape BitXHeap Filter Real MeasureTheory IntegerInputScales
open Coppersmith (C_m b_copp b_copp_bounds)
open BitTape.Quota (Win bounded)
open ScheduledNativeClockCm (cutoff generator gen cutoff_pos)
open BitYFeasible (Small)
open BitZFair (law readPrefix)
open PrintedSmallFactorPreliminary (stageUnits wordBits)
open BitDirectJoinedPaidAttempt (pre)
open private twice_ge_bit_power from PanelRetryClosureCm
open scoped Topology Classical

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 6200000

abbrev raw := BitTape.Pre.block

private theorem finish (N k : ℕ) (w : Stream) :
    ∃ d xs, (BitTape.Quota.block raw).Exec
      (Compact.source N (generator.index k N) (cutoff k N)) (Compact.output N d) xs
      (BitTape.Quota.fee N (generator.index k N) (cutoff k N)) ∧
      Draw.Covers w 0 xs ∧ (∀ a,d=some a → Safe N a) ∧
      (Win raw N (generator.index k N) (cutoff k N) w → d.isSome=true) :=
  bounded raw N (generator.index k N) (cutoff k N) w

private def out (N k : ℕ) (w : Stream) := (finish N k w).choose

private def coins (N k : ℕ) (w : Stream) := (finish N k w).choose_spec.choose

@[expose] def scale (N k : ℕ) :=
  100*(N.size+(generator.index k N).size+(cutoff k N).size+2)^2

private theorem scale_small : Small BitYParameters.width (fun q=>scale q.N q.k) := by
  have packed : Small BitYParameters.width (fun q=>(generator.index q.k q.N).size) := by
    exact generator.indexSmall
  exact (Small.const 100).mul ((((BitZClock.digits.add packed).add
    generator.fuelSmall).add (Small.const 2)).pow 2)

private theorem paid (N k : ℕ) :
    BitTape.Quota.fee N (generator.index k N) (cutoff k N) ≤ scale N k*cutoff k N := by
  let b := cutoff k N
  let s := N.size+(generator.index k N).size+b.size+2
  have charged := BitTape.Quota.bound N (generator.index k N) b
  rw [one_mul] at charged
  calc
    _ ≤ 50*s^2*2^b.size := charged
    _ ≤ 50*s^2*(2*b) := Nat.mul_le_mul_left _ (twice_ge_bit_power (cutoff_pos k N))
    _ = _ := by unfold scale; change 50*s^2*(2*b)=100*s^2*b; ring

def batch : CofinalClockedBatchCm.Batch cutoff generator where
  block := BitTape.Quota.block raw
  scale := scale
  scaleSmall := scale_small
  out := out
  coins := coins
  paid N k _ w := ((finish N k w).choose_spec.choose_spec.1).mono (paid N k)
  coversCoins N k _ w := (finish N k w).choose_spec.choose_spec.2.1
  sound N k _ w := (finish N k w).choose_spec.choose_spec.2.2.1

private theorem fixed_price (generation : ℕ) :
    ∀ᶠ N : ℕ in atTop,BitTape.Pre.cost N ≤ BitYCutoffCm.f generation N := by
  have square : Real.sqrt (500/1077:ℝ) ≤ (7/10:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    norm_num
  have gap : BitEpochCostPreliminary.stageRate < (3/2:ℝ) := by
    unfold BitEpochCostPreliminary.stageRate
    linarith only [square]
  have lower := b_copp_bounds.1
  unfold b_copp at lower
  have cm : (3/2:ℝ)<(BitYCutoffCm.coefficient generation:ℝ) := by
    have extra : 0 ≤ (16:ℝ)/2^(generation+10) := by positivity
    linarith only [lower,extra,(BitYCutoffCm.coefficient_bounds generation).1]
  obtain ⟨e,boot⟩ := BitTape.PrePrologue.uniform_stack
  obtain ⟨d,step⟩ := BitTape.Pre.poly e
  filter_upwards [eventually_gt_atTop (1:ℕ),
    BitEpochCostPreliminary.repriced (28*(2:ℝ)^d) (3/2) (by positivity) gap d,
    BitYCutoff.lower (BitYCutoffCm.f_pos generation) (BitYCutoffCm.f_limit generation) cm] with N big price budget
  have packed := BitTape.Pre.envelope (boot N big)
  have stage := BitTape.PreHit.scale (show 0<N by omega)
  have q : BitTape.Pre.cost N ≤ (28*stageUnits N)*(N.size+2)^d :=
    packed.trans (Nat.mul_le_mul stage (step N))
  have debit : (BitTape.Pre.cost N:ℝ) ≤ 28*stageUnits N*((N.size:ℝ)+2)^d := by
    exact_mod_cast q
  have widen : ((N.size:ℝ)+2)^d ≤ (2*((N.size:ℝ)+1))^d :=
    pow_le_pow_left₀ (by positivity) (by linarith only [Nat.cast_nonneg (α:=ℝ) N.size]) d
  have work : (BitTape.Pre.cost N:ℝ) ≤ 28*(2:ℝ)^d*((N.size:ℝ)+1)^d*
      (1+stageUnits N+wordBits N) := by
    calc
      _ ≤ 28*stageUnits N*((N.size:ℝ)+2)^d := debit
      _ ≤ 28*stageUnits N*(2*((N.size:ℝ)+1))^d := mul_le_mul_of_nonneg_left widen (by positivity)
      _ = 28*(2:ℝ)^d*((N.size:ℝ)+1)^d*stageUnits N := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [Nat.cast_nonneg (α:=ℝ) (wordBits N)]) (by positivity)
  exact Nat.cast_le.mp (work.trans (price.trans budget))

theorem cutoff_price (k : ℕ) : ∀ᶠ N : ℕ in atTop,BitTape.Pre.cost N ≤ cutoff k N :=
  fixed_price (gen k)

theorem reached {N k : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (pos : 0<N) (big : 1<N) (timely : BitTape.Pre.cost N ≤ cutoff k N) (w : Stream)
    {bits tail : List Bool} {d : SmallFactorBranch.Divisor N}
    (covered : Draw.Covers w 0 bits) (win : pre rh grh N pos bits=some (some d,tail)) :
    Win raw N (generator.index k N) (cutoff k N) w := by
  obtain ⟨a,used,safe,⟨_,split⟩,run⟩ :=
    BitTape.Pre.exec rh grh pos big win (generator.index k N) (cutoff k N)
  rw [←split] at covered
  exact ⟨_,used,a,run.mono timely,(Draw.covers_append.mp covered).1,safe,rfl⟩

theorem success {N k : ℕ} (w : Stream) (win : Win raw N (generator.index k N) (cutoff k N) w) :
    w∈batch.engine.event N k :=
  (finish N k w).choose_spec.choose_spec.2.2.2 win

theorem inadmissible_floor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false → ¬BitInput.admissible N →
      (3/4:ℝ) ≤ batch.engine.chance N k := by
  filter_upwards [BitYProbability.inadmissible rh grh,cutoff_price k,eventually_gt_atTop 1]
    with N bound timely big
  intro test inadmissible
  have pos : 0<N := (by decide : 0<1).trans big
  let L := wordBits N
  let hit := fun bits=>BitTape.Quota.hit (pre rh grh N pos bits)
  let S : Set Stream := {w | hit (readPrefix L w)=true}
  have floor : (3/4:ℝ) ≤ law.real S := by
    rw [Epoch.law_word L S hit (fun _=>Iff.rfl)]
    have scoreEq : (fun xs=>BitSeededSuccess.scoreRun (pre rh grh N pos xs)) =
        (fun xs=>(if hit xs=true then 1 else 0 : ℝ)) := by
      funext xs
      exact BitTape.Quota.score (pre rh grh N pos xs)
    rw [←scoreEq]
    exact bound pos test inadmissible L le_rfl
  apply floor.trans
  exact measureReal_mono (fun w mem=>by
    change hit (readPrefix L w)=true at mem
    cases reply : pre rh grh N pos (readPrefix L w) with
    | none => simp [hit,reply,BitTape.Quota.hit] at mem
    | some pair =>
      obtain ⟨result,tail⟩ := pair
      cases result with
      | none => simp [hit,reply,BitTape.Quota.hit] at mem
      | some d => exact success w (reached rh grh pos big timely w (Panel.covers w L) reply))

theorem nonrough_floor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false → ¬MainPrivateGenusLimit.Rough N →
      (3/4:ℝ) ≤ batch.engine.chance N k :=
  (inadmissible_floor rh grh k).mono fun _ floor test nonrough=>
    floor test (fun h=>nonrough h.2.2.1)

end ScheduledPreliminaryBatchCm

#print axioms ScheduledPreliminaryBatchCm.cutoff_price
#print axioms ScheduledPreliminaryBatchCm.reached
#print axioms ScheduledPreliminaryBatchCm.nonrough_floor
