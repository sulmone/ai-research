/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ScheduledPreliminaryBatchCm
public import BitTapeMixFlip
public import BitTapeFairCylinder
import all ScheduledPreliminaryBatchCm
import all BitTapeMixFlip
import all BitTapeFairCylinder

public section

/-! A single fair bit selects either the original Compact batch or
the checked small-factor preliminary. Both read the untouched suffix
at the same actual cofinal clock. -/
noncomputable section
namespace ScheduledPreliminaryMixCm

open BitTape Filter MeasureTheory
open BitYFeasible (Small)
open BitZFair (law)
open ScheduledNativeClockCm (generator cutoff cutoff_pos)
open scoped Topology Classical

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 4300000

abbrev Batch := CofinalClockedBatchCm.Batch cutoff generator

def select (core : Batch) : Bool→Batch
  | true => core
  | false => ScheduledPreliminaryBatchCm.batch

@[expose] def scale (core : Batch) (N k : ℕ) :=
  core.scale N k+ScheduledPreliminaryBatchCm.scale N k+2

private theorem scale_small (core : Batch) :
    Small BitYParameters.width (fun q=>scale core q.N q.k) :=
  (core.scaleSmall.add ScheduledPreliminaryBatchCm.batch.scaleSmall).add (.const 2)

private theorem selected_work (core : Batch) (N k : ℕ) (b : Bool) :
    (select core b).scale N k*cutoff k N+2 ≤ scale core N k*cutoff k N := by
  have two : 2≤2*cutoff k N := Nat.le_mul_of_pos_right _ (cutoff_pos k N)
  have pay : (select core b).scale N k≤core.scale N k+ScheduledPreliminaryBatchCm.scale N k := by
    cases b <;> simp only [select,ScheduledPreliminaryBatchCm.batch] <;> omega
  unfold scale
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ pay) two

def block (core : Batch) := Draw.Mix.flip core.block ScheduledPreliminaryBatchCm.batch.block

def out (core : Batch) (N k : ℕ) (w : Stream) :=
  (select core (w 0)).out N k (Fair.drop 1 w)

def coins (core : Batch) (N k : ℕ) (w : Stream) :=
  w 0 :: (select core (w 0)).coins N k (Fair.drop 1 w)

private theorem exec (core : Batch) (N k : ℕ) (pos : 0<N) (w : Stream) :
    (block core).Exec
      (Compact.source N (generator.index k N) (cutoff k N))
      (Compact.output N (out core N k w)) (coins core N k w) (scale core N k*cutoff k N) := by
  have allowance := selected_work core N k (w 0)
  cases b : w 0
  · rw [b] at allowance
    have ran := Draw.Mix.choose_no (P:=core.block)
      (ScheduledPreliminaryBatchCm.batch.paid N k pos (Fair.drop 1 w))
    simpa only [block,out,coins,b,select] using ran.mono allowance
  · rw [b] at allowance
    have ran := Draw.Mix.choose_yes (D:=ScheduledPreliminaryBatchCm.batch.block)
      (core.paid N k pos (Fair.drop 1 w))
    simpa only [block,out,coins,b,select] using ran.mono allowance

def batch (core : Batch) : Batch where
  block := block core
  scale := scale core
  scaleSmall := scale_small core
  out := out core
  coins := coins core
  paid := exec core
  coversCoins N k pos w :=
    ⟨rfl,(Fair.covers_drop 1 0 w _).mp ((select core (w 0)).coversCoins N k pos (Fair.drop 1 w))⟩
  sound N k pos w d hit := (select core (w 0)).sound N k pos (Fair.drop 1 w) d hit

theorem side (core : Batch) {N : ℕ} (pos : 0<N) (k : ℕ) (b : Bool) :
    (select core b).engine.chance N k/2≤(batch core).engine.chance N k := by
  let selected := (select core b).engine.event N k
  have mass : law.real (Fair.withTail 0 [b] selected)=(select core b).engine.chance N k/2 := by
    rw [Fair.withTail_zero _ ((select core b).engine.measurable pos k),List.length_singleton,pow_one,
      EngineCm.chance]
    ring
  rw [←mass]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hit
  change ((w 0=b ∧ True) ∧ Fair.drop 1 w∈selected) at hit
  change (out core N k w).isSome=true
  have won : ((select core b).out N k (Fair.drop 1 w)).isSome=true := hit.2
  simpa only [out,hit.1.1] using won

theorem core_half (core : Batch) {N : ℕ} (pos : 0<N) (k : ℕ) :
    core.engine.chance N k/2≤(batch core).engine.chance N k :=
  side core pos k true

theorem preliminary_half (core : Batch) {N : ℕ} (pos : 0<N) (k : ℕ) :
    ScheduledPreliminaryBatchCm.batch.engine.chance N k/2≤(batch core).engine.chance N k :=
  side core pos k false

theorem inadmissible (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (core : Batch) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false → ¬BitInput.admissible N →
      (3/8:ℝ)≤(batch core).engine.chance N k := by
  filter_upwards [ScheduledPreliminaryBatchCm.inadmissible_floor rh grh k,eventually_gt_atTop 0]
    with N preliminary pos
  intro composite inad
  have half := div_le_div_of_nonneg_right (preliminary composite inad) (by norm_num : (0:ℝ)≤2)
  calc
    (3/8:ℝ)=(3/4:ℝ)/2 := by norm_num
    _≤ScheduledPreliminaryBatchCm.batch.engine.chance N k/2 := half
    _≤_ := preliminary_half core pos k

theorem nonrough (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (core : Batch) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false → ¬MainPrivateGenusLimit.Rough N →
      (3/8:ℝ)≤(batch core).engine.chance N k :=
  (inadmissible rh grh core k).mono fun _ h composite nonrough=>h composite (fun adm=>nonrough adm.2.2.1)

theorem composite_floor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (core : Batch) (k : ℕ)
    (target : ℕ→ℝ) (small : ∀ᶠ N : ℕ in atTop,target N≤3/4)
    (rough : ∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false → BitInput.admissible N →
      target N≤core.engine.chance N k) :
    ∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false →
      target N/2≤(batch core).engine.chance N k := by
  filter_upwards [small,rough,inadmissible rh grh core k,eventually_gt_atTop 0]
    with N capped cover pre pos
  intro composite
  by_cases adm : BitInput.admissible N
  · exact (div_le_div_of_nonneg_right (cover composite adm) (by norm_num : (0:ℝ)≤2)).trans
      (core_half core pos k)
  · calc
      target N/2≤(3/4:ℝ)/2 := div_le_div_of_nonneg_right capped (by norm_num)
      _=3/8 := by norm_num
      _≤_ := pre composite adm

end ScheduledPreliminaryMixCm

#print axioms ScheduledPreliminaryMixCm.core_half
#print axioms ScheduledPreliminaryMixCm.inadmissible
#print axioms ScheduledPreliminaryMixCm.nonrough
#print axioms ScheduledPreliminaryMixCm.composite_floor
