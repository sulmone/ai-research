module

public import MainActualFloorDispatchCm
public import MainActualLevelTapeCm
public import MainResidentFloorWorkCm

@[expose] public section

/-! Run the marked Main floor on the actual paid level closure. The
entered field, slope, exact finite retries and unread suffix stay paired. -/
noncomputable section
namespace MainActualFloorWorkCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (width)
open BitTape.Private.Entry (Setting)
open BitTape.Private.Source (Done Boundary dispatchTree childRequest)
open MainSettledSettingCm (accessor)
open MainLevelTapeNumbersCm (Input B config)
open MainActualLevelTapeCm (selector tableFee)
open MainRetimedCutRecurrenceCm (plan)
open RetimedMainFloorOrdinaryCm (floorContext request issued completed trialSpace)
open MainResidentFloorDispatchCm (dispatch choose stored overhead)
open MainResidentFloorWorkCm (engine fixed fare)
open MainFloorHybridTrialCm (block)
open FifthIncoming (fieldPrimes offsets)

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 4400000

variable {k q : ℕ}

def span (s : Input) := tableFee s + MainLevelTapeNumbersCm.cap s.N

theorem reached (s : Input) (a : Setting k s.N) {tag probes : T} (t : ZMod q) (h j g i U W : ℕ)
    (ready : MainActualResidentDispatchCm.Bound (plan s.N (B s)) a tag (selector (config s)) (stored (plan s.N (B s)) probes))
    (degreeFits : a.s.n ≤ span s) (baseFits : (plan s.N (B s)).schedule.terminal ≤ span s)
    (labelsFit : (plan s.N (B s)).schedule.maxLabel ≤ span s)
    (budget : h+j ≤ s.N.size.size+5) (prime : q.Prime) (small : q.size ≤ 3*s.N.size+1)
    (inside : Bool) (selected : choose (plan s.N (B s)) a inside t h j = issued (plan s.N (B s)) a t g i)
    (hq : a.s.Q ∈ fieldPrimes (request (plan s.N (B s)) a t g i).s.M)
    (hr : a.s.r ∈ offsets (request (plan s.N (B s)) a t g i).s.M)
    (box : 16 ≤ (request (plan s.N (B s)) a t g i).s.M * (request (plan s.N (B s)) a t g i).s.V)
    (ok : Trial.Ok (Setting.form accessor) (floorContext a t g i) (request (plan s.N (B s)) a t g i) U)
    (inputFits : width (a.childKey inside h j q t) ≤ W)
    (frameFits : width (dispatchTree (issued (plan s.N (B s)) a t g i)) ≤ W)
    (nextFits : ∀ p (u : ZMod p), p.Prime → p.size ≤ 3*s.N.size+1 →
      width (childRequest (floorContext a t g i) p u) ≤ W)
    (dispatchFits : MainResidentDispatchCm.childFee s.N (span s) + overhead (B s) s.N+50 ≤ W)
    (size : s.N.size+1 ≤ W) (stack : BitTape.Private.Source.output s.N (trialSpace (Setting.form accessor) s.N U) 1 ≤ W) :
    Done engine s.N W (a.childKey inside h j q t) (completed (plan s.N (B s)) a t g i).read
      (fare (plan s.N (B s)) a t g i U W 1 + fixed W 1) := by
  have step := MainActualFloorDispatchCm.child_dispatch ready degreeFits (MainActualLevelTapeCm.table s)
    baseFits labelsFit inside budget small prime.pos t
  rw [selected] at step
  have boundary : Boundary dispatch (a.childKey inside h j q t) (issued (plan s.N (B s)) a t g i) W :=
    ⟨inputFits,frameFits,step.mono dispatchFits⟩
  have go := MainResidentFloorWorkCm.work _ a t g i U W 1 _ prime.pos hq hr box ok boundary nextFits (by omega)
  intro bits tail outcome hit
  exact (BitTape.Private.Source.realize dispatch block).choose_spec size stack go hit

end MainActualFloorWorkCm

#print axioms MainActualFloorWorkCm.reached
