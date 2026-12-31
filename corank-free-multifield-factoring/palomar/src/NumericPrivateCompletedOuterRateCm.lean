/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateOuterRateCm
public import NumericPrivatePaidHistoryCm
public import Batteries.Tactic.OpenPrivate
import all NumericPrivateOuterRateCm
import all PrivateSharedBootCm
import all NumericPrivatePaidTraceCm
import all NumericPrivatePaidAcquisitionCm

@[expose] public section

/-! Rate of the empty-bill completed private prefix. The only terms that
scale with row count are the actual frame allocation and archive walk. -/
noncomputable section
namespace NumericPrivateCompletedOuterRateCm

open BitTape BitXCode Filter BitYBackend
open BitYFeasible (Small)
open KalaiClassLaw (Reduced)
open PrivateArrayQuotaMountCm (raw target)
open ScheduledPrivateTraceCm (Visit)
open CofinalPrivateHistoryPlanCm (empty)
open private pairBillSmall tokenSmall numSmall pairWidthSmall requestSmall queryWidthSmall
  rawSmall targetSmall querySmall nSmall from NumericPrivateOuterRateCm
open private prepare commit from PrivateSharedBootCm

set_option maxRecDepth 35000
set_option maxHeartbeats 7600000

structure Data where
  outer : NumericPrivateOuterRateCm.Data
  seed : Reduced outer.q.N
  visits : List (Visit seed)
  length : visits.length ≤ raw outer.q

def Data.base (d : Data) : ℕ :=
  d.outer.base + NumericPrivateClassCallCm.price (raw d.outer.q) d.outer.q.N

private theorem carry {f : NumericPrivateOuterRateCm.Data → ℕ} (h : Small NumericPrivateOuterRateCm.Data.base f) :
    Small Data.base (fun d => f d.outer) := by
  obtain ⟨e,bound⟩ := h
  exact ⟨e,fun d => (bound d.outer).trans (Nat.pow_le_pow_left (by unfold Data.base; omega) e)⟩

private theorem numBits : Small Data.base (fun d => d.outer.q.N.size) := carry nSmall
private theorem rawBits : Small Data.base (fun d => (raw d.outer.q).size) := carry rawSmall

private theorem modelSmall : Small Data.base (fun d => TreeIO.width (NumericPrivatePaidHistoryCm.model d.outer.q d.seed)) := by
  apply ((((Small.const 12).mul numBits).add ((Small.const 4).mul rawBits)).add (.const 10000)).mono
  intro d
  exact NumericPrivateLocalWidthCm.frame_tree_width (raw d.outer.q) d.seed

private theorem callSmall : Small Data.base (fun d => NumericPrivateClassCallCm.price (raw d.outer.q) d.outer.q.N) :=
  Small.scale.mono (fun d => by unfold Data.base; omega)

theorem shared_small : Small Data.base (fun d =>
    NumericPrivatePaidAcquisitionCm.sharedPrice d.outer.q.N (raw d.outer.q)
      (NumericPrivatePaidHistoryCm.context d.outer.q) PrivatePlanInputCm.caps d.seed) := by
  have incoming := pairWidthSmall (numSmall rawBits) (numSmall numBits)
  have reply : Small Data.base (fun d => TreeIO.width (BitTape.Private.Class.returned (some d.seed))) :=
    ((Small.const 20).mul (numBits.add (.const 5))).mono (fun _ => BitTape.Private.Class.width_returned _)
  have core := Suspend.overhead_small (a:=fun _=>true) (b:=fun _=>true)
    prepare commit (carry requestSmall) incoming reply modelSmall (.const 10) (.const 80)
  apply (core.add callSmall).mono
  intro d
  dsimp only [NumericPrivatePaidAcquisitionCm.sharedPrice,Suspend.roundFee,Suspend.overhead,
    NumericPrivatePlanInputCm.request,NumericPrivatePaidHistoryCm.model,NumericPrivatePaidHistoryCm.context,NumericPrivatePaidHistoryCm.caps]
  omega

def allocateHead (d : NumericPrivateOuterRateCm.Data) : ℕ :=
  PrivateArrayQuotaMountCm.price d.q + NumericPrivatePaidAcquisitionCm.decodePrice d.q + 6

theorem allocate_small : Small NumericPrivateOuterRateCm.Data.base allocateHead := by
  have pair := pairWidthSmall (numSmall rawSmall) (numSmall targetSmall)
  have count := (((querySmall.add (.const 2)).pow (BitYSeed.exp PrivateArrayQuotaMountCm.fast)).add (.const 2))
  have quota := TreeIO.small (b:=fun _=>true) PrivateArrayQuotaMountCm.program queryWidthSmall pair count
  have step := ((Small.const 40).mul pair).add (.const 30)
  have decode : Small NumericPrivateOuterRateCm.Data.base (fun d => NumericPrivatePaidAcquisitionCm.decodePrice d.q) :=
    pairBillSmall (k:=fun _=>0) (b:=fun _=>0) (TreeNumericPortCm.code true) (tokenSmall pair)
      (show Small NumericPrivateOuterRateCm.Data.base (fun _ => (0:ℕ).size) from .const 0) step rawSmall
      (show Small NumericPrivateOuterRateCm.Data.base (fun _ => (0:ℕ).size) from .const 0)
  exact ((quota.add decode).add (.const 6))

theorem allocate_split (d : Data) :
    NumericPrivatePaidAcquisitionCm.framePrice (NumericPrivatePaidHistoryCm.model d.outer.q d.seed) d.outer.q =
      allocateHead d.outer + PrivateBootArrayCm.price (NumericPrivatePaidHistoryCm.model d.outer.q d.seed) (raw d.outer.q) := by
  unfold NumericPrivatePaidAcquisitionCm.framePrice allocateHead
  omega

def cost (d : Data) : ℕ :=
  NumericPrivatePaidHistoryCm.completedPrice d.outer.q d.outer.knobs d.outer.probe d.outer.rest
    d.outer.padding d.outer.limit d.seed d.visits [] + 3*d.outer.q.N.size+5

def static (d : Data) : ℕ :=
  NumericPrivateOuterRateCm.deterministic d.outer +
    NumericPrivatePaidAcquisitionCm.sharedPrice d.outer.q.N (raw d.outer.q) (NumericPrivatePaidHistoryCm.context d.outer.q)
      PrivatePlanInputCm.caps d.seed + allocateHead d.outer +
      5*(raw d.outer.q).size + 5*(target d.outer.q).size + 3*d.outer.q.N.size + 40

def eachFrame (d : Data) : ℕ :=
  4*TreeIO.width (NumericPrivatePaidHistoryCm.model d.outer.q d.seed)+17

theorem static_small : Small Data.base static := by
  have front := (((NumericPrivateOuterRateCm.station_small.add NumericPrivateOuterRateCm.query_small).add
    NumericPrivateOuterRateCm.plan_small).add NumericPrivateOuterRateCm.quota_small)
  exact (((((((carry front).add shared_small).add (carry allocate_small)).add
    ((Small.const 5).mul rawBits)).add ((Small.const 5).mul (carry targetSmall))).add ((Small.const 3).mul numBits)).add
    (.const 40))

theorem frame_small : Small Data.base eachFrame :=
  ((Small.const 4).mul modelSmall).add (.const 17)

theorem record_small : Small Data.base (fun d => NumericPrivateOuterRateCm.recordBound d.outer.q.N) := by
  let c := Small.const (w := Data.base)
  have a := ((c 12).mul numBits).add (c 44)
  have b := ((((c 8).mul numBits).add (c 4)).mul numBits).add (c 1)
  have cwidth := ((c 4).mul (((c 2).mul numBits).add (c 2))).add (c 2)
  have report := (c 1).add ((numBits.add (c 1)).mul cwidth)
  exact (((a.add b).add report).add (c 7))

theorem pointwise (d : Data) :
    cost d ≤ static d + raw d.outer.q*(eachFrame d+2*NumericPrivateOuterRateCm.recordBound d.outer.q.N)
      + 5*target d.outer.q := by
  have rewind := NumericPrivateArchiveBillCm.price_bound d.outer.q (empty.after d.visits).rows
  have rowsEq : (empty.after d.visits).rows=NumericFullPrivateTraceCm.rows d.visits := by
    simpa only [CofinalPrivateHistoryPlanCm.empty,List.nil_append] using
      CofinalPrivateHistoryPlanCm.after_rows empty d.visits
  rw [rowsEq] at rewind
  have archive := (NumericPrivateOuterRateCm.archive_length d.outer.q.positive d.visits).trans
    (Nat.mul_le_mul_right _ d.length)
  have allocation := allocate_split d
  rw [NumericPrivatePaidAcquisitionCm.array_price] at allocation
  have sum : raw d.outer.q*(eachFrame d+2*NumericPrivateOuterRateCm.recordBound d.outer.q.N) =
      raw d.outer.q * eachFrame d + 2*(raw d.outer.q*NumericPrivateOuterRateCm.recordBound d.outer.q.N) := by ring
  unfold cost static eachFrame NumericPrivatePaidHistoryCm.completedPrice NumericPrivatePaidHistoryCm.acquisitionPrice
    NumericPrivatePaidEntryCm.price NumericPrivateOuterRateCm.deterministic
  simp only [NumericPrivatePaidTraceCm.amount,List.map_nil,List.sum_nil,Expand.price,
    rowsEq] at rewind ⊢
  rw [allocation]
  dsimp only [NumericPrivateOuterRateCm.Data.plan,NumericPrivatePaidHistoryCm.caps] at *
  unfold eachFrame at sum
  rw [sum]
  omega

theorem rate {X : ℕ → Type} {a : ℝ} (data : ∀ N, X N → Data)
    (modulus : ∀ N x, (data N x).outer.q.N = N)
    (width : Rate 0 (fun N x => (data N x).outer.base))
    (rawRate : Rate a (fun N x => raw (data N x).outer.q))
    (targetRate : Rate a (fun N x => target (data N x).outer.q)) :
    Rate a (fun N x => cost (data N x)) := by
  have sampler := NumericPrivateClassRateCm.call_rate (X:=X) (raw:=fun N x => raw (data N x).outer.q) rawRate.size
  have basis : Rate 0 (fun N x => (data N x).base) := by
    simpa only [Data.base,modulus] using width.add sampler
  have toRate {f : Data → ℕ} (small : Small Data.base f) : Rate 0 (fun N x => f (data N x)) := by
    obtain ⟨e,fit⟩ := small
    exact ((basis.add (Rate.c 2)).pow e).mono (Eventually.of_forall fun N x => fit (data N x))
  have record := toRate record_small
  have frames := toRate frame_small
  have pay := (((toRate static_small).widen rawRate.sign).add
    ((frames.add ((Rate.c 2).left record)).left rawRate)).add ((Rate.c 5).left targetRate)
  exact pay.mono (Eventually.of_forall fun N x => by
    have bound := pointwise (data N x)
    rw [Nat.mul_comm (raw (data N x).outer.q)] at bound
    exact bound)

end NumericPrivateCompletedOuterRateCm

#print axioms NumericPrivateCompletedOuterRateCm.pointwise
#print axioms NumericPrivateCompletedOuterRateCm.rate
