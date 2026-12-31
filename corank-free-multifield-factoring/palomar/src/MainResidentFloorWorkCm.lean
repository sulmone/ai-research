module

public import MainResidentFloorDispatchCm
public import MainFloorHybridTrialCm
import all MainFloorHybridTrialCm

@[expose] public section

/-! The live recursive child port uses the exact ordinary Main floor
trial on the common resident dispatcher and trial controller. -/
noncomputable section
namespace MainResidentFloorWorkCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (width)
open BitTape.Private.Entry (Setting)
open BitTape.Private.Source (Work Boundary Ticket Done childRequest dispatchTree bill)
open RetimedMainCallbackCm (Plan)
open MainSettledSettingCm (accessor)
open RetimedMainFloorOrdinaryCm (floorContext request issued quota completed restored reader_eq completed_eq
  rawFare reportFare trialSpace)
open MainResidentFloorDispatchCm (dispatch choose stored)
open MainFloorHybridTrialCm (block overhead isMarked)
open SmallFactorStreamedTrials (ret read_map)
open FifthIncoming (fieldPrimes offsets)

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

variable {k N q : ℕ}

def engine := BitTape.Private.Source.program dispatch block

def fixed (W H : ℕ) := (W+H+2)^(BitTape.Private.Source.realize dispatch block).choose

def localFare (c : Plan N) (a : Setting k N) (s : ZMod q) (h j U : ℕ) :=
  let r := request c a s h j
  overhead (Trial.request (floorContext a s h j) r) true + rawFare (Setting.form accessor) N U r.params.y

def fare (c : Plan N) (a : Setting k N) (s : ZMod q) (h j U W H : ℕ) :=
  let r := request c a s h j
  let Q := quota c.floor N
  bill (fixed W H) (localFare c a s h j U) (reportFare (Setting.form accessor) N U r.params.Y)
    (fixed W H) Q Q Q 0

theorem work (c : Plan N) (a : Setting k N) (s : ZMod q) (h j U W H : ℕ) (key : T)
    (qpos : 0 < q) (hq : a.s.Q ∈ fieldPrimes (request c a s h j).s.M)
    (hr : a.s.r ∈ offsets (request c a s h j).s.M)
    (box : 16 ≤ (request c a s h j).s.M * (request c a s h j).s.V)
    (ok : Trial.Ok (Setting.form accessor) (floorContext a s h j) (request c a s h j) U)
    (start : Boundary dispatch key (issued c a s h j) W)
    (nextFits : ∀ p (t : ZMod p), p.Prime → p.size ≤ 3*N.size+1 →
      width (childRequest (floorContext a s h j) p t) ≤ W)
    (stopFits : 20 ≤ W) :
    Work dispatch block N W (trialSpace (Setting.form accessor) N U) (fixed W H) 1 key
      (completed c a s h j).read (fare c a s h j U W H) := by
  let r := request c a s h j
  have exactReader : (restored c a s h j).read = TerminalRelaxedTrialCm.trial r (.internal q s) a.rh a.grh := by
    rw [restored,read_map,reader_eq c a s h j qpos hq hr box]
    rfl
  have ticket : Ticket MainFloorHybridTrialCm.floorRunner (floorContext a s h j) r false
      (restored c a s h j).read (rawFare (Setting.form accessor) N U r.params.y)
      (reportFare (Setting.form accessor) N U r.params.Y) (trialSpace (Setting.form accessor) N U) := by
    rw [exactReader]
    exact TerminalRelaxedTrialCm.ticket (rh:=a.rh) (grh:=a.grh) (m:=.internal q s) ScreenReport.all_exec ok
  have mark : isMarked (Trial.request (floorContext a s h j) r).left.left.right = true := by
    change isMarked (num q) = true
    rw [num_pos qpos]
    rfl
  have hybrid : Ticket block (floorContext a s h j) r false (restored c a s h j).read
      (localFare c a s h j U) (reportFare (Setting.form accessor) N U r.params.Y)
      (trialSpace (Setting.form accessor) N U) := MainFloorHybridTrialCm.from_floor mark ticket le_rfl le_rfl le_rfl
  have next (p : ℕ) (t : ZMod p) (prime : p.Prime) (small : p.size≤3*N.size+1) :
      Work dispatch block N W (trialSpace (Setting.form accessor) N U) (fixed W H) 0
        (childRequest (floorContext a s h j) p t) (ret .failed) (fixed W H) :=
    .fail (BitTape.Private.Source.boundary_fail (nextFits p t prime small)
      ((MainResidentFloorDispatchCm.marked_stop a s h j p t qpos).mono stopFits))
  rw [completed_eq]
  exact Work.serve ok.2.2.2.2 start hybrid next

theorem reached (c : Plan N) (a : Setting k N) {probes : T} (s : ZMod q) (h j g i U W M : ℕ)
    (ready : MainResidentDispatchCm.Bound c a (stored c probes)) (degreeFits : a.s.n ≤ M)
    (table : RetimedMainWalkCm.Table c (RetimedMainTableCm.selector c) M)
    (baseFits : c.schedule.terminal ≤ M) (labelsFit : c.schedule.maxLabel ≤ M)
    (budget : h+j ≤ N.size.size+5) (prime : q.Prime) (small : q.size ≤ 3*N.size+1)
    (inside : Bool) (selected : choose c a inside s h j = issued c a s g i)
    (hq : a.s.Q ∈ fieldPrimes (request c a s g i).s.M) (hr : a.s.r ∈ offsets (request c a s g i).s.M)
    (box : 16 ≤ (request c a s g i).s.M * (request c a s g i).s.V)
    (ok : Trial.Ok (Setting.form accessor) (floorContext a s g i) (request c a s g i) U)
    (inputFits : width (a.childKey inside h j q s) ≤ W) (frameFits : width (dispatchTree (issued c a s g i)) ≤ W)
    (nextFits : ∀ p (t : ZMod p), p.Prime → p.size ≤ 3*N.size+1 →
      width (childRequest (floorContext a s g i) p t) ≤ W)
    (dispatchFits : MainResidentDispatchCm.childFee N M + MainResidentFloorDispatchCm.overhead c.floor N + 50 ≤ W)
    (size : N.size+1 ≤ W) (stack : BitTape.Private.Source.output N (trialSpace (Setting.form accessor) N U) 1 ≤ W) :
    Done engine N W (a.childKey inside h j q s) (completed c a s g i).read (fare c a s g i U W 1 + fixed W 1) := by
  have step := MainResidentFloorDispatchCm.child_dispatch ready degreeFits table baseFits labelsFit
    inside budget small prime.pos s
  rw [selected] at step
  have boundary : Boundary dispatch (a.childKey inside h j q s) (issued c a s g i) W :=
    ⟨inputFits,frameFits,step.mono dispatchFits⟩
  have go := work c a s g i U W 1 _ prime.pos hq hr box ok boundary nextFits (by omega)
  intro bits tail o hit
  exact (BitTape.Private.Source.realize dispatch block).choose_spec size stack go hit

end MainResidentFloorWorkCm

#print axioms MainResidentFloorWorkCm.reached
