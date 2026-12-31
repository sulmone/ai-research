/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateCompletedOuterRateCm
public import NumericPrivatePaidHistoryCm
public import Batteries.Tactic.OpenPrivate
import all NumericPrivateCompletedOuterRateCm
import all NumericPrivateOuterRateCm
import all TenScreenLiveSlotCm
import all ScheduledPrivateDivisorReturnCm
import all ScheduledPrivateTraceCm
import all NumericPrivatePaidFactorCm
import all NumericPrivatePaidSlotCm

@[expose] public section

/-! Price the early empty-bill outer work. The final class call and
literal divisor publication are local, and clearing pending frames is
linear in the actual remaining array length. -/
noncomputable section
namespace NumericPrivateEarlyOuterRateCm

open BitTape BitXCode BitYBackend Filter
open BitYFeasible (Small)
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (zeroCounts)
open PrivateArrayQuotaMountCm (raw)
open NumericPrivateCompletedOuterRateCm (eachFrame)
open private pairWidthSmall pairBillSmall tokenSmall numSmall scheduleSmall from NumericPrivateOuterRateCm
open private modelSmall numBits rawBits carry from NumericPrivateCompletedOuterRateCm
open private flagCode from TenScreenLiveSlotCm
open private code readsCost from ScheduledPrivateDivisorReturnCm
open private bootFee from ScheduledPrivateTraceCm

set_option maxRecDepth 35000
set_option maxHeartbeats 7600000

structure Data where
  before : NumericPrivateCompletedOuterRateCm.Data
  draw : Reduced before.outer.q.N
  factor : ℕ
  safe : BitXHeap.Safe before.outer.q.N factor
  hit : BitTape.Private.Endpoint.result before.seed draw = .factor factor

def Data.base (d : Data) : ℕ :=
  d.before.base + d.before.outer.limit.size + BitYSlotControl.operationFee d.before.outer.q.N

def Data.old (d : Data) := NumericPrivatePaidHistoryCm.model d.before.outer.q d.before.seed
def Data.found (d : Data) := BitTape.Private.Capture.Slot.discovered d.old d.factor

private theorem lift_small {f : NumericPrivateCompletedOuterRateCm.Data → ℕ}
    (s : Small NumericPrivateCompletedOuterRateCm.Data.base f) : Small Data.base (fun d => f d.before) := by
  obtain ⟨e,bound⟩ := s
  exact ⟨e,fun d => (bound d.before).trans (Nat.pow_le_pow_left (by unfold Data.base; omega) e)⟩

private theorem bitSmall : Small Data.base (fun d => d.before.outer.q.N.size) := lift_small numBits
private theorem oldSmall : Small Data.base (fun d => TreeIO.width d.old) := lift_small modelSmall

private theorem divisorSmall : Small Data.base (fun d => d.factor.size) :=
  bitSmall.mono (fun d => Nat.size_le_size d.safe.2.1.le)

private theorem foundSmall : Small Data.base (fun d => TreeIO.width d.found) :=
  pairWidthSmall (.const (TreeIO.width (T.tag 2))) (pairWidthSmall (numSmall divisorSmall) oldSmall)

private theorem callSmall : Small Data.base (fun d =>
    NumericPrivateClassCallCm.price (raw d.before.outer.q) d.before.outer.q.N) :=
  Small.scale.mono (fun d => by unfold Data.base NumericPrivateCompletedOuterRateCm.Data.base; omega)

private theorem operationSmall : Small Data.base (fun d => BitYSlotControl.operationFee d.before.outer.q.N) :=
  Small.scale.mono (fun d => by unfold Data.base; omega)

private theorem classSmall : Small Data.base (fun d => NumericPrivatePaidSlotCm.classPrice
    (raw d.before.outer.q) (NumericPrivatePaidHistoryCm.context d.before.outer.q) d.before.seed d.draw
    PrivatePlanInputCm.caps 0 0 zeroCounts) := by
  have request := pairWidthSmall (numSmall (lift_small rawBits)) (numSmall bitSmall)
  have reply : Small Data.base (fun d => TreeIO.width (BitTape.Private.Class.returned (some d.draw))) :=
    ((Small.const 20).mul (bitSmall.add (.const 5))).mono (fun _ => BitTape.Private.Class.width_returned _)
  have ask : Small Data.base (fun _ => 38*PrivatePlanInputCm.caps.rows.size+100) := .const _
  have commit := operationSmall.add (.const 200)
  have outside := Suspend.overhead_small (a:=fun _=>true) (b:=fun _=>true)
    BitTape.Private.Capture.Slot.classPrepare BitTape.Private.Capture.Slot.classCommit
    oldSmall request reply foundSmall ask commit
  apply (outside.add callSmall).mono
  intro d
  unfold NumericPrivatePaidSlotCm.classPrice Suspend.roundFee Suspend.overhead
  rw [d.hit]
  dsimp only [Data.old,Data.found,NumericPrivatePaidHistoryCm.model,PrivateSharedBootCm.model,
    BitTape.Private.Capture.Slot.picked,NumericPrivatePaidHistoryCm.caps]
  simp only [Nat.zero_add]
  omega

def slot (d : Data) : ℕ :=
  NumericPrivatePaidFactorCm.slotPrice (raw d.before.outer.q) (NumericPrivatePaidHistoryCm.context d.before.outer.q)
    d.before.seed d.draw PrivatePlanInputCm.caps 0 0 zeroCounts d.factor

private theorem slot_small : Small Data.base slot := by
  have schedule : Small Data.base (fun d => TenScreenNumericCm.price d.before.outer.q.N) := by
    obtain ⟨e,bound⟩ := TenScreenNumericPriceCm.price_small
    refine ⟨e,fun d => ?_⟩
    have room : TenScreenNumericCm.Weight d.before.outer.q.N≤d.base := by
      unfold Data.base NumericPrivateCompletedOuterRateCm.Data.base NumericPrivateOuterRateCm.Data.base
        TenScreenNumericCm.Weight PrivateArrayQuotaMountCm.room
      omega
    exact (bound d.before.outer.q.N).trans (Nat.pow_le_pow_left (Nat.add_le_add_right room 2) e)
  have stamp := TreeIO.small (b:=fun _=>false) flagCode foundSmall foundSmall (.const 20)
  apply (((schedule.add classSmall).add stamp).add (.const 12)).mono
  intro d
  unfold slot NumericPrivatePaidFactorCm.slotPrice NumericPrivatePaidFactorCm.Live.price Data.found Data.old
    NumericPrivatePaidHistoryCm.model PrivateSharedBootCm.model
  dsimp only [NumericPrivatePaidHistoryCm.caps]
  simp only [Nat.zero_add]
  omega

private theorem indexSmall : Small Data.base (fun d => d.before.outer.index.size) := by
  apply Small.scale.mono
  intro d
  unfold Data.base NumericPrivateCompletedOuterRateCm.Data.base NumericPrivateOuterRateCm.Data.base
  omega

private theorem cutoffSmall : Small Data.base (fun d => d.before.outer.limit.size) :=
  Small.scale.mono (fun d => by unfold Data.base; omega)

def publisher (d : Data) : ℕ :=
  ScheduledPrivateDivisorReturnCm.price d.before.outer.q.N (Compact.bin d.before.outer.index)
    (Compact.bin d.before.outer.limit) [] d.old d.factor

theorem publisher_small : Small Data.base publisher := by
  have read := ((Small.const 40).mul foundSmall).add (.const 30)
  have fee := pairBillSmall (k:=fun _=>0) (b:=fun _=>1) code (tokenSmall foundSmall)
    (show Small Data.base (fun _=>(0:ℕ).size) from .const 0) read divisorSmall
    (show Small Data.base (fun _=>(1:ℕ).size) from .const 1)
  have chars := ((Small.const 12).mul bitSmall).add indexSmall |>.add cutoffSmall
  apply ((fee.add chars).add (.const 60)).mono
  intro d
  unfold publisher ScheduledPrivateDivisorReturnCm.price readsCost CompactFactorReturnCm.price
  simp only [Arena.payload,Verify.bits_length,BitXHeap.encode_length,Compact.bin_len,List.length_nil,Data.found]
  omega

def stopCharge (d : Data) : ℕ :=
  TreeIO.width (TenScreenNumericCm.schedule d.before.outer.q.N) + TreeIO.width d.old +
    3*TreeIO.width (num d.before.outer.q.N) + 30

private theorem stop_bound (d : Data) (now : Bool) : bootFee d.before.outer.q.N now d.old ≤ stopCharge d := by
  unfold bootFee stopCharge
  cases now <;>
    simp only [Bool.false_eq_true,ite_true,ite_false,List.length_nil,List.length_cons,TreeIO.tape_len,TreeIO.nil_width] <;>
    omega

private theorem stop_small : Small Data.base stopCharge :=
  ((((lift_small (carry scheduleSmall)).add oldSmall).add
    ((Small.const 3).mul (numSmall bitSmall))).add (.const 30))

def other (d : Data) := slot d + publisher d + stopCharge d + 80

theorem other_small : Small Data.base other :=
  (((slot_small.add publisher_small).add stop_small).add (.const 80))

def cost (d : Data) : ℕ :=
  let k := d.before.outer
  NumericPrivatePaidHistoryCm.earlyPrice k.q k.knobs k.probe k.rest k.padding k.limit k.limit
    d.before.seed d.draw d.factor d.before.visits []

theorem pointwise (d : Data) :
    cost d ≤ NumericPrivateCompletedOuterRateCm.static d.before + other d +
      raw d.before.outer.q*(eachFrame d.before+TreeIO.width d.old+1) := by
  let q := d.before.outer.q
  have alloc := NumericPrivateCompletedOuterRateCm.allocate_split d.before
  rw [NumericPrivatePaidAcquisitionCm.array_price] at alloc
  have clear := NumericPrivatePaidAcquisitionCm.queue_length d.old (raw q - (d.before.visits.length+1))
  have spent : (NumericPrivatePaidHistoryCm.pendingFrames q d.before.seed d.before.visits.length).length ≤ raw q*(TreeIO.width d.old+1) := by
    unfold NumericPrivatePaidHistoryCm.pendingFrames
    rw [show NumericPrivatePaidHistoryCm.model q d.before.seed = d.old from rfl,clear]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have boot := stop_bound d (CofinalPrivateHistoryPlanCm.empty.after d.before.visits).last
  have distribute :
      raw q*(eachFrame d.before+TreeIO.width d.old+1) =
        raw q*eachFrame d.before+raw q*(TreeIO.width d.old+1) := by ring
  unfold cost other NumericPrivatePaidHistoryCm.earlyPrice NumericPrivatePaidHistoryCm.acquisitionPrice
    NumericPrivatePaidHistoryCm.earlyCollectorPrice NumericPrivatePaidEntryCm.price NumericPrivatePaidFactorCm.factorWork
    NumericPrivateCompletedOuterRateCm.static NumericPrivateOuterRateCm.deterministic
  simp only [NumericPrivatePaidTraceCm.amount,List.map_nil,List.sum_nil]
  rw [alloc,distribute]
  dsimp only [q,NumericPrivateOuterRateCm.Data.plan,NumericPrivateOuterRateCm.Data.index,eachFrame,
    slot,publisher,Data.old,NumericPrivatePaidHistoryCm.caps,NumericPrivatePaidHistoryCm.model,
    NumericPrivatePaidHistoryCm.context,NumericPrivateEarlyFactorCm.model,PrivateSharedBootCm.model,
    ScheduledPrivateTraceCm.rawTree] at boot spent ⊢
  simp only [Nat.zero_add] at boot spent ⊢
  omega

theorem rate {X : ℕ → Type} {a : ℝ} (data : ∀ N, X N → Data)
    (modulus : ∀ N x, (data N x).before.outer.q.N = N)
    (width : Rate 0 (fun N x => (data N x).before.outer.base))
    (binaryLimit : Rate 0 (fun N x => (data N x).before.outer.limit.size))
    (rawRate : Rate a (fun N x => raw (data N x).before.outer.q)) :
    Rate a (fun N x => cost (data N x)) := by
  have sampler := NumericPrivateClassRateCm.call_rate (X:=X) (raw:=fun N x => raw (data N x).before.outer.q) rawRate.size
  have op := BitYSlotControl.operation_rate (X:=X)
  have basis : Rate 0 (fun N x => (data N x).base) := by
    simpa only [Data.base,NumericPrivateCompletedOuterRateCm.Data.base,modulus] using
      (((width.add sampler).add binaryLimit).add op)
  have toRate {f : Data → ℕ} (small : Small Data.base f) : Rate 0 (fun N x => f (data N x)) := by
    obtain ⟨e,fit⟩ := small
    exact ((basis.add (Rate.c 2)).pow e).mono (Eventually.of_forall fun N x => fit (data N x))
  have affine := (((toRate (lift_small NumericPrivateCompletedOuterRateCm.frame_small)).add (toRate oldSmall)).add (Rate.c 1))
  have bounded := (((toRate (lift_small NumericPrivateCompletedOuterRateCm.static_small)).add (toRate other_small)).widen rawRate.sign)
  exact (bounded.add (affine.left rawRate)).mono (Eventually.of_forall fun N x => by
    have bound := pointwise (data N x)
    rw [Nat.mul_comm (raw (data N x).before.outer.q)] at bound
    exact bound)

end NumericPrivateEarlyOuterRateCm

#print axioms NumericPrivateEarlyOuterRateCm.publisher_small
#print axioms NumericPrivateEarlyOuterRateCm.pointwise
#print axioms NumericPrivateEarlyOuterRateCm.rate
