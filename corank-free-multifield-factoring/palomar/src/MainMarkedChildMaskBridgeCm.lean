/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedReaderStepCm
public import MainHybridMarkedCloseCm

@[expose] public section

/-! The failure predicate consumed by the actual rank gate agrees
with the measured child-mask predicate on each entered label. -/
noncomputable section
namespace MainMarkedChildMaskBridgeCm

open MainMarkedReaderStepCm (readerBad)
open MainRetimedMarkedReserveCm (plan)
open MainRoutedSchedule (levelBits)
open MainHybridFairReaderCm (child)
open BitTape.Private.Entry (Setting)

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3900000

theorem agrees {B : ℚ} {N k q : ℕ} (a : PhysicalRootedLaw.Tape→Setting k N)
    (z : PhysicalRootedLaw.Tape) (h j : ℕ) (s : ZMod q)
    (above : LatePrivateCutoffs.units B N < q) (cap : q≤2^levelBits N 1) :
    MainHybridMarkedCloseCm.bad (plan N B) (a z) h j q s ↔ readerBad B a h j q z.1.1 z.1.2 s z.2 := by
  have low : 2^(plan N B).schedule.terminal < q := by
    rw [(plan N B).floor_eq]
    exact above
  have high : q≤2^(plan N B).schedule.maxLabel := cap
  unfold MainHybridMarkedCloseCm.bad readerBad child
  rw [ite_eq_right (not_le_of_gt low),ite_eq_left high]

end MainMarkedChildMaskBridgeCm

#print axioms MainMarkedChildMaskBridgeCm.agrees
