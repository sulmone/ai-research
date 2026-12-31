/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowRationalCarrierWidthCm
public import Batteries.Tactic.OpenPrivate
public import ReachedBandCarrierScreenCm
import all ReachedBandCarrierScreenCm
public import BandCarrierAlgebraicCm
import all BandCarrierAlgebraicCm
public import BandScreenCm
import all BandScreenCm
public import NarrowCarrierSweepCm
import all NarrowCarrierSweepCm
public import BandCandidateCm
import all BandCandidateCm
import all NarrowUniformCarrierWidthCm
import all NarrowCarrierAlgebraicBillCm

public section

/-! The reached carrier charge has a common per-cell bound from the
actual rank room, rational archive width and algebraic report. -/
noncomputable section
namespace NarrowUniformCarrierFareCm

open private mount from ReachedBandCarrierScreenCm in
private abbrev carrierOpen := mount

open Filter BitTape BitXCode BitYBackend
open TreeIO (width)
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open NarrowCensusFieldsScreenCm (Carrier Field)
open NarrowGroupedStripAlgebraicTranscriptCm (job accepted)
open BandCandidateCm (metadata splitJobs jobWidth)
open NarrowCarrierAlgebraicBillCm (rankPrice reportPrice innerPrice result)
open NarrowUniformCarrierWidthCm (metadata_width jobs_width drawn_width rank_bound rankBound)
open NarrowBandScreenRateCm (elliptic_le_genus)
open FifthOwnRationalPopulation (rationalCutoff)
open LateInternalGatePrices (genus)
open BitTape.Private.Source (width_left width_right)

open private openRank from BandCarrierAlgebraicCm in
private abbrev rankOpen := openRank
open private keepRank from BandCarrierAlgebraicCm in
private abbrev rankKeep := keepRank
open private openAlg from BandCarrierAlgebraicCm in
private abbrev algOpen := openAlg
open private finish from BandCarrierAlgebraicCm in
private abbrev algKeep := finish
open private finish from ReachedBandCarrierScreenCm in
private abbrev carrierKeep := finish
open private prepare from BandScreenCm in
private abbrev screenOpen := prepare
open private commit from BandScreenCm in
private abbrev screenKeep := commit
open private exchange from NarrowCarrierSweepCm
open private visitsCeiling from BandCandidateCm

set_option autoImplicit false
set_option maxRecDepth 37500
set_option maxHeartbeats 7600000

variable {N : ℕ}

@[expose] def wireRoom (N limit carrierBytes : ℕ) :=
  8*(limit+Trial.Sample.cap limit+jobWidth N limit+carrierBytes+Trial.fs (3*N.size+1)+
    BitYFlagAccept.limit (3*N.size+1)+100)

@[expose] def reportBound (N limit : ℕ) :=
  (N.size+limit+limit+Request.pointCap false limit+2)^ScreenReport.exponent*(2*genus (rationalCutoff N)+1)

def fare (entry : T) (N limit carrierBytes : ℕ) :=
  let U := wireRoom N limit carrierBytes
  rankBound entry N limit+Suspend.price rankOpen rankKeep U+Suspend.price algOpen algKeep U+
    Suspend.price carrierOpen carrierKeep U+Suspend.price screenOpen screenKeep U+reportBound N limit+
    TreeIO.cubic exchange (160*U+132)+7*U+30

private theorem point_mono (bulk : Bool) {a b : ℕ} (bounded : a ≤ b) :
    Request.pointCap bulk a ≤ Request.pointCap bulk b := by
  unfold Request.pointCap Request.maxJob
  gcongr

private theorem sample_mono {a b : ℕ} (bounded : a ≤ b) :
    Trial.Sample.cap a ≤ Trial.Sample.cap b := by
  unfold Trial.Sample.cap Trial.Sample.maxBits
  gcongr

theorem retained_room_mono (N : ℕ) {a b : ℕ} (bounded : a ≤ b) :
    NarrowRationalCarrierWidthCm.room N a ≤ NarrowRationalCarrierWidthCm.room N b := by
  have raw := point_mono true bounded
  have alg := point_mono false bounded
  unfold NarrowRationalCarrierWidthCm.room Trial.Sample.maxBits jobWidth Trial.fs
  gcongr

private theorem job_mono (N : ℕ) {a b : ℕ} (bounded : a ≤ b) : jobWidth N a ≤ jobWidth N b := by
  have raw := point_mono true bounded
  have alg := point_mono false bounded
  unfold jobWidth
  gcongr

private theorem cubic_mono (p : T) {a b : ℕ} (bounded : a ≤ b) :
    TreeIO.cubic p a ≤ TreeIO.cubic p b := by
  have gas : TreeIO.gas p a ≤ TreeIO.gas p b := by unfold TreeIO.gas; gcongr
  unfold TreeIO.cubic
  dsimp only
  unfold Arena.segmentCost Boot.price Arena.work Arena.tick Extract.price Arena.price
  gcongr

private theorem rank_mono (entry : T) (N : ℕ) {a b : ℕ} (bounded : a ≤ b) :
    rankBound entry N a ≤ rankBound entry N b := by
  have job := job_mono N bounded
  have sample := sample_mono bounded
  have alg := point_mono false bounded
  have guard : BitYSource.Point.guardCost (Request.pointCap false a)≤
      BitYSource.Point.guardCost (Request.pointCap false b) := by
    unfold BitYSource.Point.guardCost BitYArithmetic.gcdStepCost
    gcongr
  have work : visitsCeiling a ≤ visitsCeiling b := by
    unfold visitsCeiling Request.maxJob
    gcongr
  unfold rankBound
  apply cubic_mono
  unfold NarrowUniformCarrierWidthCm.rankGas
  gcongr

private theorem wrap_mono (p q : T) {a b : ℕ} (bounded : a ≤ b) :
    Suspend.price p q a ≤ Suspend.price p q b := by
  unfold Suspend.price TreeIO.fee
  gcongr

theorem fare_mono (entry : T) (N : ℕ) {l L c C : ℕ} (limit : l ≤ L) (carrier : c ≤ C) :
    fare entry N l c ≤ fare entry N L C := by
  have rank := rank_mono entry N limit
  have sample := sample_mono limit
  have job := job_mono N limit
  have alg := point_mono false limit
  have area : wireRoom N l c ≤ wireRoom N L C := by unfold wireRoom; gcongr
  have screen : reportBound N l ≤ reportBound N L := by unfold reportBound; gcongr
  have exchangeFee : TreeIO.cubic exchange (160*wireRoom N l c+132)≤
      TreeIO.cubic exchange (160*wireRoom N L C+132) := by
    apply cubic_mono
    gcongr
  have rankWrap := wrap_mono rankOpen rankKeep area
  have algWrap := wrap_mono algOpen algKeep area
  have carrierWrap := wrap_mono carrierOpen carrierKeep area
  have screenWrap := wrap_mono screenOpen screenKeep area
  unfold fare
  dsimp only
  omega

theorem report_bound {entry : T} {R : Request N} (f : Field entry R) (r : Carrier R)
    (stockBase : f.request.params.base ≤ rationalCutoff N) (stockCut : f.request.params.Y ≤ rationalCutoff N) :
    ScreenReport.cost ScreenReport.exponent (job f r).fast N (job f r).base (job f r).cutoff (job f r).cofactor≤
      reportBound N f.limit := by
  have size := f.ready.2.2.1
  have rank : r.ordinal.size ≤ BitYSource.Rank.width f.request.s := f.sameStrip.symm ▸ r.width
  have norm := (f.request.point_width false size r.ordinal rank).b
  change (job f r).cofactor.size ≤ Request.pointCap false f.limit at norm
  have baseBits : (job f r).base.size ≤ f.limit := size.2.1
  have cutBits : (job f r).cutoff.size ≤ f.limit := size.2.2.2
  have measure : BitYSource.reportWidth N (job f r).base (job f r).cutoff (job f r).cofactor≤
      N.size+f.limit+f.limit+Request.pointCap false f.limit+2 := by unfold BitYSource.reportWidth; omega
  have b : genus (job f r).base ≤ genus (rationalCutoff N) := WideDirectReportGeometryCm.genus_mono stockBase
  have y : genus (job f r).cutoff ≤ genus (rationalCutoff N) := WideDirectReportGeometryCm.genus_mono stockCut
  have scale : BitYSource.reportScale (job f r).fast (job f r).base (job f r).cutoff≤2*genus (rationalCutoff N) := by
    unfold BitYSource.reportScale
    split
    · have sum := Nat.add_le_add b ((elliptic_le_genus _).trans y)
      omega
    · exact y.trans (by omega)
  exact Nat.mul_le_mul (Nat.pow_le_pow_left measure _) (Nat.add_le_add_right scale 1)

private theorem screen_fee {entry : T} {R : Request N} (f : Field entry R) (r : Carrier R) (a : Report) (U : ℕ)
    (input : width (job f r).input ≤ U) (output : width (ScreenReport.output a) ≤ U)
    (reply : width (BandScreenCm.result (job f r) a) ≤ U)
    (call : BitYFlagAccept.limit (3*N.size+1)+40 ≤ U)
    (stockBase : f.request.params.base ≤ rationalCutoff N) (stockCut : f.request.params.Y ≤ rationalCutoff N) :
    BandScreenCm.price (job f r) a ≤ Suspend.price screenOpen screenKeep U+reportBound N f.limit := by
  have step := Suspend.fits screenOpen screenKeep true false
    (ScreenReport.cost ScreenReport.exponent (job f r).fast N (job f r).base (job f r).cutoff (job f r).cofactor)
    input input output reply (show 4 ≤ U by omega) call
  exact (Nat.le_of_succ_le step).trans (Nat.add_le_add_left (report_bound f r stockBase stockCut) _)

theorem carrier_fee {entry : T} {R : Request N} (f : Field entry R) (r : Carrier R) (a : Report) (carrierBytes : ℕ)
    (fits : width r.tree ≤ carrierBytes) (proper : BitYSource.Point.proper N a)
    (stockBase : f.request.params.base ≤ rationalCutoff N) (stockCut : f.request.params.Y ≤ rationalCutoff N) :
    NarrowAlgebraicScanPaidCm.price f r a ≤ fare entry N f.limit carrierBytes := by
  let U := wireRoom N f.limit carrierBytes
  let ctx := f.context
  let F := f.request
  let i := r.ordinal
  let field := f.id
  let jobs := splitJobs false F (F.job i).v
  let label := metadata false field F i
  let drawn := Trial.drawn (.pair (num field) ctx) F i
  let rat := ScreenReport.output r.rational
  let reply := BandCandidateArchiveCm.reply (accepted f r a) a
  let out := result F field i r.rational a (accepted f r a)
  have rank : i.size ≤ BitYSource.Rank.width F.s := f.sameStrip.symm ▸ r.width
  have good : Trial.got F i=true := (NarrowCensusFieldsScreenCm.same_rank_test f i).trans r.paidPoint
  have drawnWidth : width drawn ≤ Trial.Sample.cap f.limit := drawn_width f.ready rank
  have jobsWidth : width jobs ≤ jobWidth N f.limit := jobs_width false f.ready.2.2.1 rank good
  have labelWidth : width label ≤ jobWidth N f.limit := metadata_width false f.ready rank
  have rationalWidth : width rat ≤ carrierBytes := by
    have h := (width_right r.tree.right).trans (width_right r.tree)
    exact h.trans fits
  have algebraicWidth : width (ScreenReport.output a) ≤ Trial.fs (3*N.size+1)+4 := Trial.output_bound proper
  have replyWidth : width reply ≤ Trial.fs (3*N.size+1)+8 := by
    have b : width (.bit (accepted f r a))≤3 := by cases accepted f r a <;> decide
    unfold reply BandCandidateArchiveCm.reply
    rw [TreeIO.pair_width]
    omega
  have rawWidth : width out ≤ jobWidth N f.limit+carrierBytes+Trial.fs (3*N.size+1)+3 := by
    have aFactors := Trial.factors_size proper.1
    have ratFactors : width (BitYPrivate.factorsTree r.rational.factors) ≤ carrierBytes :=
      (width_left rat).trans rationalWidth
    rw [←Trial.factors] at aFactors
    unfold out result
    split
    · change width (BandCandidateArchiveCm.row label r.rational a) ≤ _
      unfold BandCandidateArchiveCm.row
      simp only [TreeIO.pair_width]
      omega
    · rw [TreeIO.nil_width]
      omega
  have jobRight : width jobs.right ≤ jobWidth N f.limit := (width_right jobs).trans jobsWidth
  have template : width f.template ≤ f.limit := f.ready.2.1
  have oldWidth : width (.pair drawn rat) ≤ U := by rw [TreeIO.pair_width]; unfold U wireRoom; omega
  have rankReply : width (.pair jobs label) ≤ U := by rw [TreeIO.pair_width]; unfold U wireRoom; omega
  have preparedWidth : width (.pair jobs.right (.pair label rat)) ≤ U := by
    simp only [TreeIO.pair_width]; unfold U wireRoom; omega
  have drawnFit : width drawn ≤ U := drawnWidth.trans (by unfold U wireRoom; omega)
  have jobFit : width jobs.right ≤ U := jobRight.trans (by unfold U wireRoom; omega)
  have replyFit : width reply ≤ U := replyWidth.trans (by unfold U wireRoom; omega)
  have outFit : width out ≤ U := rawWidth.trans (by unfold U wireRoom; omega)
  have rawFit : width (ScreenReport.output a) ≤ U := algebraicWidth.trans (by unfold U wireRoom; omega)
  have carrierStart : width (ReachedBandCarrierScreenCm.input f.template i r.stamp r.rational) ≤ U := by
    change width (.pair f.template r.tree) ≤ U
    rw [TreeIO.pair_width]
    unfold U wireRoom
    omega
  have localRank : DeterministicBandCandidateCm.price entry ctx false F i field f.limit ≤ rankBound entry N f.limit :=
    rank_bound f.ready rank good
  have rankFee : rankPrice entry ctx F f.limit field i r.rational+1 ≤ Suspend.price rankOpen rankKeep U+
      (DeterministicBandCandidateCm.price entry ctx false F i field f.limit+1+3) := by
    exact Suspend.fits rankOpen rankKeep true true
      (DeterministicBandCandidateCm.price entry ctx false F i field f.limit+1+3)
      oldWidth drawnFit rankReply preparedWidth
      (show 5 ≤ U by unfold U wireRoom; omega) (show 25 ≤ U by unfold U wireRoom; omega)
  have reportFee := screen_fee f r a U jobFit rawFit replyFit (by unfold U wireRoom; omega) stockBase stockCut
  have algFee : reportPrice F field i r.rational a (accepted f r a) (BandScreenCm.price (job f r) a)+1 ≤
      Suspend.price algOpen algKeep U+BandScreenCm.price (job f r) a := by
    exact Suspend.fits algOpen algKeep true false (BandScreenCm.price (job f r) a)
      preparedWidth jobFit replyFit outFit
      (show 5 ≤ U by unfold U wireRoom; omega) (show 25 ≤ U by unfold U wireRoom; omega)
  have outerFee : NarrowReachedCarrierAlgebraicBillCm.price entry ctx r.stamp F f.limit field i r.rational a
      (accepted f r a) (BandScreenCm.price (job f r) a)+1 ≤ Suspend.price carrierOpen carrierKeep U+
      innerPrice entry ctx F f.limit field i r.rational a (accepted f r a) (BandScreenCm.price (job f r) a) := by
    exact Suspend.fits carrierOpen carrierKeep true false
      (innerPrice entry ctx F f.limit field i r.rational a (accepted f r a) (BandScreenCm.price (job f r) a))
      carrierStart oldWidth outFit outFit
      (show 21 ≤ U by unfold U wireRoom; omega) (show 6 ≤ U by unfold U wireRoom; omega)
  have forwarding : TreeIO.bill exchange (.pair r.tree f.template) (.pair f.template r.tree) true 12≤
      TreeIO.cubic exchange (160*U+132) := by
    apply TreeIO.cubic_bound
    simp only [TreeIO.visits,TreeIO.pair_width]
    unfold U wireRoom
    omega
  have innerLe : innerPrice entry ctx F f.limit field i r.rational a (accepted f r a)
      (BandScreenCm.price (job f r) a) ≤ rankBound entry N f.limit+Suspend.price rankOpen rankKeep U+
        Suspend.price algOpen algKeep U+Suspend.price screenOpen screenKeep U+reportBound N f.limit+8 := by
    unfold innerPrice
    omega
  unfold NarrowAlgebraicScanPaidCm.price NarrowAlgebraicScanPaidCm.screenPrice NarrowCarrierSweepCm.fee fare
  simp only [TreeIO.tape_len]
  change _ ≤ rankBound entry N f.limit+Suspend.price rankOpen rankKeep U+Suspend.price algOpen algKeep U+
    Suspend.price carrierOpen carrierKeep U+Suspend.price screenOpen screenKeep U+reportBound N f.limit+
    TreeIO.cubic exchange (160*U+132)+7*U+30
  have outEq : NarrowCensusFieldsScreenCm.reply f r (accepted f r a) a=out := rfl
  rw [outEq]
  change NarrowReachedCarrierAlgebraicBillCm.price entry f.context r.stamp f.request f.limit f.id r.ordinal r.rational
    a (accepted f r a) (BandScreenCm.price (job f r) a)+1 ≤ _ at outerFee
  have carrierFit : width r.tree ≤ U := fits.trans (by unfold U wireRoom; omega)
  have templateFit : width f.template ≤ U := template.trans (by unfold U wireRoom; omega)
  omega

end NarrowUniformCarrierFareCm

#print axioms NarrowUniformCarrierFareCm.report_bound
#print axioms NarrowUniformCarrierFareCm.carrier_fee
#print axioms NarrowUniformCarrierFareCm.fare_mono
