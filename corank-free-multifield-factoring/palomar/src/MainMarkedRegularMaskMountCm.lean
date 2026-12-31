/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedChildMaskBridgeCm
public import MainMarkedSafeReaderStepCm

@[expose] public section

/-! Mount the exact recurrence mask as the regular frame's erasure
predicate. Outside the entered interval its value is never read. -/
noncomputable section
namespace MainMarkedRegularMaskMountCm

open Finset
open BitTape.Private.Entry (Setting)
open MainRoutedSchedule (levelBits)
open MainRetimedMarkedReserveCm (plan)
open MainMarkedSafeReaderStepCm (safeReaderBad)
open MainMarkedLateTotalErasureCm (children Key)
open MainMarkedErasureExchangeCm (badNat)
open MainMarkedLateParentPaymentCm (loss)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 5900000

variable {N k : ℕ}

def mask (B : ℚ) (e' : ℕ) (a : PhysicalRootedLaw.Tape→Setting k N)
    (h j : ℕ) (z : PhysicalRootedLaw.Tape) (q : ℕ) (s : ZMod q) : Prop :=
  if q∈children B N e' then safeReaderBad B a h j q z.1.1 z.1.2 s z.2 else True

theorem runtime {B : ℚ} {e' : ℕ} (a : PhysicalRootedLaw.Tape→Setting k N)
    (h j : ℕ) (z : PhysicalRootedLaw.Tape) (cap : e'≤levelBits N 1) (q : ℕ) (s : ZMod q) :
    MainHybridMarkedCloseCm.bad (plan N B) (a z) h j q s → mask B e' a h j z q s := by
  intro fail
  unfold mask
  split
  · rename_i hq
    have p := mem_Ioc.mp (mem_filter.mp hq).1
    have power := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) cap
    exact Or.inl ((MainMarkedChildMaskBridgeCm.agrees a z h j s p.1 (p.2.trans power)).mp fail)
  · trivial

theorem intrinsic {B : ℚ} {e' : ℕ} (a : PhysicalRootedLaw.Tape→Setting k N)
    (h j : ℕ) (z : PhysicalRootedLaw.Tape) (q : ℕ) (s : ZMod q) :
    NumericalPrimeBands.bad q → mask B e' a h j z q s := by
  intro fail
  unfold mask
  split
  · exact Or.inr fail
  · trivial

theorem same_loss {n p : ℕ} (B : ℚ) (e e' : ℕ) (a : PhysicalRootedLaw.Tape→Setting k N)
    (h j : ℕ) (z : PhysicalRootedLaw.Tape) (f : FieldIncidences.Form (n+2)) (s : ZMod p) :
    let kids := fun (q : Key B N e')=>safeReaderBad B a h j q.val
    loss B N e e' z.1.1 z.1.2 f s z.2 (mask B e' a h j z)=
      loss B N e e' z.1.1 z.1.2 f s z.2 (badNat kids z.1.1 z.1.2 z.2) := by
  intro kids
  unfold loss
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro t _
  have eq : mask B e' a h j z q (t:ZMod q)=badNat kids z.1.1 z.1.2 z.2 q (t:ZMod q) := by
    change q∈children B N e' at hq
    rw [mask,ite_eq_left hq,badNat,dite_eq_left hq]
  rw [eq]

end MainMarkedRegularMaskMountCm

#print axioms MainMarkedRegularMaskMountCm.runtime
#print axioms MainMarkedRegularMaskMountCm.same_loss
