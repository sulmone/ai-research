/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivateLocalWidthCm
public import NumericPrivatePaidRateCm
public import NumericPrivateClassRateCm
public import Batteries.Tactic.OpenPrivate
import all ScheduledPrivateTraceCm
import all TenScreenLiveSlotCm
import all TenScreenPrivateSlotCm
import all TenScreenPrivateParityCm
import all FullPrivateParityCm
import all NumericPrivatePaidSlotCm
import all NumericPrivatePaidTraceCm

@[expose] public section

/-! Bound the work outside the charged screens on a fixed-counter
numerical visit using the actual packet widths and class-call bill. -/
noncomputable section
namespace NumericPrivateLocalEnvelopeCm

open BitTape BitXCode Filter BitYBackend
open BitYFeasible (Small)
open KalaiClassLaw (Reduced)
open MainPrivateScreenScan (zeroCounts)
open MainPrivateScreenReports (State initial)
open ScheduledPrivateTraceCm (Visit)
open TenScreenPrivateParityCm (entries)
open TreeIO (width)
open private bootFee from ScheduledPrivateTraceCm
open private flagCode attachPrice from TenScreenLiveSlotCm
open private prepareCode commitCode from TenScreenPrivateSlotCm
open private packed from TenScreenPrivateParityCm
open private pack from FullPrivateParityCm

set_option maxRecDepth 34000
set_option maxHeartbeats 8000000

structure Data where
  N : ℕ
  raw : ℕ
  positive : 0 < N
  seed : Reduced N
  visit : Visit seed
  fixed : visit.remaining = 0 ∧ visit.launched = 0 ∧ visit.counts = zeroCounts
  parity : visit.parityWidth ≤ 2*N.size

def Data.base (d : Data) : ℕ :=
  d.N.size + d.raw.size + NumericPrivateClassCallCm.price d.raw d.N + BitYSlotControl.operationFee d.N

def Data.ctx (d : Data) := PrivatePlanInputCm.context d.raw
abbrev caps := PrivatePlanInputCm.caps

def Data.old (d : Data) := d.visit.boot d.ctx caps
def Data.accepted (d : Data) := BitTape.Private.Capture.Slot.accept d.old d.visit.row
def Data.request (d : Data) := T.pair (num d.raw) (num d.N)
def Data.reply (d : Data) := BitTape.Private.Class.returned (some d.visit.draw)
def Data.schedule (d : Data) := TenScreenNumericCm.schedule d.N
def Data.screenInput (d : Data) := T.pair d.accepted d.schedule
def Data.screenRequest (d : Data) := ConfigurablePrivateScreensCm.packet d.N
  (initial d.visit.row.endpoint.a d.visit.positive) (List.ofFn (TenScreenNumericCm.window d.N))
def Data.screenReply (d : Data) := ConfigurablePrivateScreensCm.answer d.visit.response
def Data.screenOutput (d : Data) := TenScreenPrivateSlotCm.output d.visit.row d.visit.response

def Data.state (d : Data) : State d.visit.row.endpoint.a :=
  d.visit.response.getD (initial d.visit.row.endpoint.a d.visit.positive)

def Data.original (d : Data) := TenScreenLiveParityCm.row d.visit.row d.state
def Data.augmented (d : Data) := FullPrivateParityCm.augmented d.original
def Data.report (d : Data) := TenScreenPrivateParityCm.result d.augmented

private theorem widen {f : Data → ℕ} (h : Small (fun d => d.N.size) f) : Small Data.base f := by
  obtain ⟨exp,bound⟩ := h
  exact ⟨exp,fun d => (bound d).trans (Nat.pow_le_pow_left (by change d.N.size+2 ≤ d.base+2; unfold Data.base; omega) exp)⟩

private theorem nSmall : Small Data.base (fun d => d.N.size) :=
  Small.scale.mono (fun d => by unfold Data.base; omega)

private theorem rawSmall : Small Data.base (fun d => d.raw.size) :=
  Small.scale.mono (fun d => by unfold Data.base; omega)

private theorem callSmall : Small Data.base (fun d => NumericPrivateClassCallCm.price d.raw d.N) :=
  Small.scale.mono (fun d => by unfold Data.base; omega)

private theorem opSmall : Small Data.base (fun d => BitYSlotControl.operationFee d.N) :=
  Small.scale.mono (fun d => by unfold Data.base; omega)

private theorem pairSmall {x y : Data → T}
    (h : Small Data.base (fun d => width (x d))) (k : Small Data.base (fun d => width (y d))) :
    Small Data.base (fun d => width (.pair (x d) (y d))) :=
  ((h.add k).add (.const 1)).mono (fun _ => (TreeIO.pair_width _ _).le)

private theorem oldSmall : Small Data.base (fun d => width d.old) := by
  apply ((((Small.const 12).mul nSmall).add ((Small.const 4).mul rawSmall)).add (.const 10000)).mono
  intro d
  unfold Data.old Data.ctx
  rw [Visit.boot,d.fixed.1,d.fixed.2.1,d.fixed.2.2]
  exact NumericPrivateLocalWidthCm.frame_tree_width d.raw d.seed

private theorem rowSmall : Small Data.base (fun d => width (BitYPrivate.rowTree d.visit.row)) :=
  (((Small.const 12).mul nSmall).add (.const 44)).mono
    (fun d => NumericPrivateLocalWidthCm.approved_row d.positive d.visit.endpoint)

private theorem acceptedSmall : Small Data.base (fun d => width d.accepted) :=
  pairSmall (Small.const (width (T.tag 3))) (pairSmall rowSmall oldSmall)

private theorem modSmall : Small Data.base (fun d => width (num d.N)) :=
  (((Small.const 4).mul nSmall).add (.const 1)).mono (fun _ => Genus.width_num _)

private theorem requestSmall : Small Data.base (fun d => width d.request) :=
  pairSmall ((((Small.const 4).mul rawSmall).add (.const 1)).mono (fun _ => Genus.width_num _)) modSmall

private theorem replySmall : Small Data.base (fun d => width d.reply) :=
  ((Small.const 20).mul (nSmall.add (.const 5))).mono (fun _ => BitTape.Private.Class.width_returned _)

private theorem scheduleSmall : Small Data.base (fun d => width d.schedule) :=
  widen (TenScreenNumericPriceCm.schedule_width.pull Data.N)

private theorem factorsSmall : Small Data.base (fun d => width (BitYPrivate.factorsTree d.state.factors)) :=
  (((((Small.const 8).mul nSmall).add (.const 4)).mul nSmall).add (.const 1)).mono
    (fun d => NumericPrivateLocalWidthCm.factors_width d.state d.visit.fits)

private theorem reportSmall : Small Data.base (fun d => width d.report) := by
  have polynomial := (((Small.const 4).mul (((Small.const 2).mul nSmall).add (.const 2))).add (.const 2))
  have parity := (Small.const 1).add ((nSmall.add (.const 1)).mul polynomial)
  have rowBound := ((Small.const 12).mul nSmall).add (.const 44)
  have factorsBound := (((((Small.const 8).mul nSmall).add (.const 4)).mul nSmall).add (.const 1))
  apply (((rowBound.add factorsBound).add parity).add (.const 2)).mono
  intro d
  exact NumericPrivateLocalWidthCm.parity_report_width d.positive d.visit.endpoint d.state d.visit.fits

private theorem classSmall : Small Data.base (fun d => NumericPrivatePaidSlotCm.classPrice d.raw d.ctx
    d.seed d.visit.draw caps d.visit.remaining d.visit.launched d.visit.counts) := by
  have commit := opSmall.add (.const 200)
  have prepare : Small Data.base (fun _ => 38*caps.rows.size+100) := Small.const _
  have extra := Suspend.overhead_small (a := fun _ => true) (b := fun _ => true)
    BitTape.Private.Capture.Slot.classPrepare BitTape.Private.Capture.Slot.classCommit
    oldSmall requestSmall replySmall acceptedSmall prepare commit
  apply (extra.add callSmall).mono
  intro d
  unfold NumericPrivatePaidSlotCm.classPrice Suspend.roundFee Suspend.overhead
  rw [d.visit.endpoint]
  change Suspend.prepFee _ d.old d.request true _ +
    Suspend.commitPrice _ d.old d.reply d.accepted true _ + _ + _ ≤ _
  omega

private theorem screenRequestSmall : Small Data.base (fun d => width d.screenRequest) :=
  widen (TenScreenScanOverheadCm.packet_small Data.N
    (fun d => initial d.visit.row.endpoint.a d.visit.positive) (fun d => d.visit.fits)
    (fun d => List.ofFn (TenScreenNumericCm.window d.N)) (fun _ => List.Sublist.refl _))

private theorem screenReplySmall : Small Data.base (fun d => width d.screenReply) := by
  apply (factorsSmall.add (.const 4)).mono
  intro d
  cases h : d.visit.response with
  | none => simp [Data.screenReply,h,ConfigurablePrivateScreensCm.answer,TreeIO.nil_width]
  | some s =>
    simp only [Data.screenReply,h,ConfigurablePrivateScreensCm.answer,Data.state,Option.getD_some,TreeIO.pair_width]
    have tag : width (.bit true) ≤ 3 := by decide
    omega

private theorem screenOutputSmall : Small Data.base (fun d => width d.screenOutput) := by
  apply ((rowSmall.add factorsSmall).add (.const 1)).mono
  intro d
  cases h : d.visit.response with
  | none => simp [Data.screenOutput,h,TenScreenPrivateSlotCm.output,TreeIO.nil_width]
  | some s =>
    simp only [Data.screenOutput,h,TenScreenPrivateSlotCm.output,Data.state,Option.getD_some,TreeIO.pair_width]
    omega

private theorem screenSmall : Small Data.base (fun d =>
    TenScreenPrivateSlotCm.price d.ctx (.ofAccepted d.seed) caps (d.visit.remaining+1) d.visit.launched
      d.visit.counts d.visit.row d.visit.positive (List.ofFn (TenScreenNumericCm.window d.N)) d.visit.response 1) := by
  have old : Small Data.base (fun d => width d.screenInput) := pairSmall acceptedSmall scheduleSmall
  apply (Suspend.overhead_small (a := fun _ => true) (b := fun _ => false)
    prepareCode commitCode old screenRequestSmall screenReplySmall screenOutputSmall (.const 100) (.const 50)).mono
  intro d
  unfold TenScreenPrivateSlotCm.price Suspend.roundFee Suspend.overhead
  change Suspend.prepFee _ d.screenInput d.screenRequest true _ +
    Suspend.commitPrice _ d.screenInput d.screenReply d.screenOutput false _ + _ + _ ≤ _
  omega

private theorem paritySmall : Small Data.base (fun d =>
    NumericPrivatePaidSlotCm.parityPrice d.original d.visit.parityWidth) := by
  have widthSmall : Small Data.base (fun d => d.visit.parityWidth) :=
    ((Small.const 2).mul nSmall).mono Data.parity
  have lengthSmall : Small Data.base (fun d => (entries d.augmented.factors).length) :=
    nSmall.mono (fun d => by
      simpa only [entries,Data.augmented,Data.original,FullPrivateParityCm.augmented,TenScreenLiveParityCm.row,
        List.length_map] using (BitYScreen.limits d.state).2.1.trans (Nat.size_le_size d.visit.fits))
  have roomSmall : Small Data.base (fun d => TenScreenPrivateParityCm.room d.augmented) :=
    (((nSmall.mul (((Small.const 2).mul nSmall).add (.const 4))).add (.const 2))).mono
      (fun d => NumericPrivateLocalWidthCm.parity_room d.state d.visit.fits d.augmented.original)
  have shiftSmall : Small Data.base (fun d => PrivateParityColumnCm.fee (TenScreenPrivateParityCm.codes d.augmented.factors)) :=
    ((Small.const 8).add (nSmall.mul (((Small.const 30).mul nSmall).add (.const 35)))).mono
      (fun d => NumericPrivateParityRoomCm.report_fee d.state d.visit.fits)
  have inputs : Small Data.base (fun d => width (TenScreenPrivateParityCm.input d.original)) :=
    pairSmall rowSmall factorsSmall
  have fullInputs : Small Data.base (fun d => width (TenScreenPrivateParityCm.input d.augmented)) :=
    pairSmall (pairSmall rowSmall factorsSmall) factorsSmall
  have reduction := (lengthSmall.mul ((lengthSmall.mul
    (((Small.const 76).mul widthSmall).add (.const 140))).add (.const 55))).add (.const 6)
  have fuel := ((((roomSmall.add (.const 2)).pow (BitYSeed.exp packed)).add reduction).add shiftSmall).add (.const 60)
  have firstWrite := TreeIO.small (b := fun _ => true) pack inputs fullInputs (.const 18)
  have final := TreeIO.small (b := fun _ => true) TenScreenPrivateParityCm.program fullInputs reportSmall fuel
  exact (firstWrite.add (.const 1)).add final

theorem local_small : Small Data.base (fun d =>
    NumericPrivatePaidTraceCm.localPrice d.raw d.ctx caps d.visit) := by
  have boot := (((scheduleSmall.add oldSmall).add ((Small.const 3).mul modSmall)).add (.const 30))
  have tick := TreeIO.small (b := fun _ => true) flagCode acceptedSmall acceptedSmall (.const 20)
  have attach := ((((Small.const 7).mul scheduleSmall).add ((Small.const 6).mul acceptedSmall)).add (.const 20))
  have scheduleCost := widen (TenScreenNumericPriceCm.price_small.pull Data.N)
  have bound := (((((((boot.add tick).add attach).add scheduleCost).add classSmall).add screenSmall).add paritySmall).add
    reportSmall).add (.const 30)
  apply bound.mono
  intro d
  have bootPaid : bootFee d.N false d.old ≤ width d.schedule + width d.old + 3*width (num d.N) + 30 := by
    unfold bootFee Data.schedule
    simp only [Bool.false_eq_true,ite_false,List.length_nil,TreeIO.tape_len,TreeIO.nil_width]
    omega
  have attachPaid : attachPrice d.accepted d.schedule ≤ 7*width d.schedule+6*width d.accepted+20 := by
    unfold attachPrice
    omega
  rw [NumericPrivatePaidTraceCm.localPrice,NumericPrivatePaidTraceCm.slotPrice,
    NumericPrivatePaidSlotCm.price,NumericPrivatePaidSlotCm.Live.price]
  cases h : d.visit.response with
  | none =>
    simp only [NumericPrivatePaidSlotCm.Live.writePrice,NumericPrivatePaidSlotCm.Chronological.appendPrice,
      Option.elim_none,Data.old,Data.accepted,Data.schedule,Visit.boot,ScheduledPrivateTraceCm.rawTree,TenScreenNumericCm.schedule,Nat.zero_add] at bootPaid attachPaid ⊢
    omega
  | some s =>
    simp only [h,NumericPrivatePaidSlotCm.Live.writePrice,NumericPrivatePaidSlotCm.Chronological.appendPrice,
      Option.elim_some,Data.old,Data.accepted,Data.schedule,Visit.boot,ScheduledPrivateTraceCm.rawTree,TenScreenNumericCm.schedule,Nat.zero_add,Data.original,Data.augmented,
      Data.report,Data.state,Option.getD_some,ScheduledFullPrivateSlotCm.row] at bootPaid attachPaid ⊢
    omega

theorem local_rate {X : ℕ → Type} (input : ∀ N, X N → Data)
    (modulus : ∀ N x, (input N x).N = N)
    (rawWidth : Rate 0 (fun N x => (input N x).raw.size)) :
    Rate 0 (fun N x => NumericPrivatePaidTraceCm.localPrice (input N x).raw (input N x).ctx caps (input N x).visit) := by
  have classRate := NumericPrivateClassRateCm.call_rate (X := X) (raw := fun N x => (input N x).raw) rawWidth
  have operation := BitYSlotControl.operation_rate (X := X)
  have base : Rate 0 (fun N x => (input N x).base) := by
    simpa only [Data.base,modulus] using (((Rate.bits.add rawWidth).add classRate).add operation)
  obtain ⟨exponent,bound⟩ := local_small
  exact ((base.add (Rate.c 2)).pow exponent).mono (Eventually.of_forall fun N x => bound (input N x))

private theorem raw_rate {X : ℕ → Type} {B ζ : ℚ}
    (positive : (0 : ℝ) < Wave3GPrivateTenCenteredVisit.rawRate B ζ) :
    Rate (X := X) (Wave3GPrivateTenCenteredVisit.rawRate B ζ : ℝ)
      (fun N _ => Wave3GPrivateTenCenteredVisit.raw N B ζ) := by
  refine ⟨positive.le,fun slack hs => ?_⟩
  let a := (Wave3GPrivateTenCenteredVisit.rawRate B ζ : ℝ)
  have limit := (LatePrivateCutoffs.units_limit positive).eventually
    (gt_mem_nhds (show a < a+slack by linarith))
  filter_upwards [limit,FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N upper time
  intro _
  have p : 0 < (Wave3GPrivateTenCenteredVisit.raw N B ζ : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  exact (Real.log_le_iff_le_exp p).mp ((div_lt_iff₀ time).mp upper).le

theorem uniform_rate {B ζ : ℚ} (positive : (0 : ℝ) < Wave3GPrivateTenCenteredVisit.rawRate B ζ) :
    ∀ᶠ N : ℕ in atTop, ∀ d : Data, d.N = N → d.raw = Wave3GPrivateTenCenteredVisit.raw N B ζ →
      (NumericPrivatePaidTraceCm.localPrice d.raw d.ctx caps d.visit : ℝ) ≤
        Real.exp ((1/100 : ℝ)*IntegerInputScales.H N) := by
  let X := fun N : ℕ => {d : Data // d.N = N ∧ d.raw = Wave3GPrivateTenCenteredVisit.raw N B ζ}
  let input := fun N (d : X N) => d.val
  have bits : Rate (X := X) 0 (fun N x => (input N x).raw.size) := by
    apply ((raw_rate (X := X) positive).size).mono
    exact Eventually.of_forall fun N x => by rw [show (input N x).raw = _ from x.property.2]
  have rate := local_rate input (fun N x => x.property.1) bits
  filter_upwards [rate.bound (1/100) (by norm_num)] with N bound
  intro d hn fuel
  simpa only [zero_add,input] using bound ⟨d,hn,fuel⟩

end NumericPrivateLocalEnvelopeCm

#print axioms NumericPrivateLocalEnvelopeCm.local_small
#print axioms NumericPrivateLocalEnvelopeCm.local_rate
#print axioms NumericPrivateLocalEnvelopeCm.uniform_rate
