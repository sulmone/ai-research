/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ScheduledCompactEvenBatchCm
public import ScheduledPreliminaryMixCm

@[expose] public section

/-! Run the literal checked factor two branch before the independent
preliminary/core selection on the scheduled native clock. -/
noncomputable section
namespace ScheduledCompositeBatchCm

open BitTape Filter
open ScheduledNativeClockCm (cutoff generator)
open scoped Topology

set_option autoImplicit false

abbrev Batch := CofinalClockedBatchCm.Batch cutoff generator

def batch (core : Batch) : Batch :=
  ScheduledCompactEvenBatchCm.batch (ScheduledPreliminaryMixCm.batch core)

theorem even_out (core : Batch) (N k : ℕ) (w : Stream) (large : 4≤N) (even : 2∣N) :
    (batch core).out N k w=some 2 :=
  ScheduledCompactEvenBatchCm.even_out _ N k w large even

theorem even_chance (core : Batch) (N k : ℕ) (large : 4≤N) (even : 2∣N) :
    (batch core).engine.chance N k=1 :=
  ScheduledCompactEvenBatchCm.even_chance _ N k large even

theorem odd_core_half (core : Batch) {N : ℕ} (positive : 0<N) (k : ℕ) (odd : ¬2∣N) :
    core.engine.chance N k/2≤(batch core).engine.chance N k :=
  (ScheduledPreliminaryMixCm.core_half core positive k).trans_eq
    (ScheduledCompactEvenBatchCm.odd_chance (ScheduledPreliminaryMixCm.batch core) N k odd).symm

theorem composite_floor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (core : Batch) (k : ℕ)
    (target : ℕ→ℝ) (small : ∀ᶠ N : ℕ in atTop,target N≤3/4)
    (rough : ∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false → BitInput.admissible N →
      target N≤core.engine.chance N k) :
    ∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false →
      target N/2≤(batch core).engine.chance N k := by
  filter_upwards [small,ScheduledPreliminaryMixCm.composite_floor rh grh core k target small rough,
    eventually_ge_atTop (4:ℕ)] with N capped mix large
  intro composite
  exact ScheduledCompactEvenBatchCm.composite_floor _ N k large
    (by linarith only [capped]) (fun _=>mix composite)

end ScheduledCompositeBatchCm

#print axioms ScheduledCompositeBatchCm.even_chance
#print axioms ScheduledCompositeBatchCm.odd_core_half
#print axioms ScheduledCompositeBatchCm.composite_floor
