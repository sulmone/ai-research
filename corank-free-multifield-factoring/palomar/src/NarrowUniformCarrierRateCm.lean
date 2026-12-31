/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowUniformCarrierFareCm
public import Batteries.Tactic.OpenPrivate
import all NarrowUniformCarrierFareCm
import all BandCandidateCm
import all NarrowCarrierSweepCm

@[expose] public section

/-! The complete paid carrier envelope has Rate 0. It depends only on
physical field and retained carrier rooms, never on aggregate rows. -/
noncomputable section
namespace NarrowUniformCarrierRateCm

open Filter BitTape BitXCode BitYBackend
open BitYFeasible (Small)
open BitYSource.Rank (Request)
open BandCandidateCm (jobWidth)
open NarrowUniformCarrierFareCm (wireRoom reportBound fare)
open NarrowUniformCarrierWidthCm (rankGas rankBound)
open NarrowRationalCarrierWidthCm (room)
open private archiveProducer exponent visitsCeiling from BandCandidateCm
open private rankOpen rankKeep algOpen algKeep carrierOpen carrierKeep screenOpen screenKeep from NarrowUniformCarrierFareCm
open private exchange from NarrowCarrierSweepCm

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6600000

variable {X : ℕ → Type}

private theorem maxBits_rate {limit : Cost X} (h : Rate 0 limit) :
    Rate 0 (fun N x=>Trial.Sample.maxBits (limit N x)) :=
  (h.add (Rate.c 2)).pow _

private theorem drawn_rate {limit : Cost X} (h : Rate 0 limit) :
    Rate 0 (fun N x=>Trial.Sample.cap (limit N x)) :=
  (((Rate.c 4).left (maxBits_rate h)).add (Rate.c 1)).add h |>.add (Rate.c 1)

private theorem job_rate {limit : Cost X} (h : Rate 0 limit) : Rate 0 (fun N x=>jobWidth N (limit N x)) :=
  (Rate.c 100).left ((((Rate.bits.add h).add (Request.point_rate true h)).add (Request.point_rate false h)).add (Rate.c 1))

private theorem fs_rate {w : Cost X} (h : Rate 0 w) : Rate 0 (fun N x=>Trial.fs (w N x)) :=
  (h.left (((Rate.c 8).left h).add (Rate.c 4))).add (Rate.c 1)

theorem retainedRoom_rate {limit : Cost X} (h : Rate 0 limit) : Rate 0 (fun N x=>room N (limit N x)) :=
  ((((Rate.c 4).left (maxBits_rate h)).add (job_rate h)).add (fs_rate (Request.point_rate true h))).add (Rate.c 10)

private theorem guard_rate {m : Cost X} (h : Rate 0 m) : Rate 0 (fun N x=>BitYSource.Point.guardCost (m N x)) := by
  let c := Rate.c (X:=X)
  have add := h.add (c 1)
  have prime := (c (1000000*(NativeLiteralPrimeTest.constant+NativeLiteralPrimeTest.constant.size+1))).left (add.pow 8)
  have gcd := (add.left ((h.left (((c 159).left h).add (c 192))).add (c 48))).add (c 20)
  exact (prime.add gcd).add (c 480)

private theorem visits_rate {limit : Cost X} (h : Rate 0 limit) : Rate 0 (fun N x=>visitsCeiling (limit N x)) := by
  let c := Rate.c (X:=X)
  have job : Rate 0 (fun N x=>Request.maxJob (limit N x)) := h.add (maxBits_rate h)
  exact ((h.add ((job.add (c 2)).pow exponent)).add (guard_rate (Request.point_rate false h))).add (c 380)

private theorem rank_rate (entry : T) {limit : Cost X} (h : Rate 0 limit) :
    Rate 0 (fun N x=>rankBound entry N (limit N x)) := by
  let c := Rate.c (X:=X)
  have gas : Rate 0 (fun N x=>rankGas N (limit N x)) :=
    ((((c 40).left (((drawn_rate h).add ((c 2).left (job_rate h))).add (c 1))).add (visits_rate h)).add (c 150))
  simpa only [rankBound,zero_add] using TreeIO.cubic_rate (archiveProducer entry false) gas

private theorem suspend_rate (p q : T) {m : Cost X} (h : Rate 0 m) :
    Rate 0 (fun N x=>Suspend.price p q (m N x)) := by
  obtain ⟨e,fits⟩ := Suspend.small (S:=ℕ) (w:=id) p q Small.scale
  exact ((h.add (Rate.c 2)).pow e).mono (Eventually.of_forall fun N x=>fits (m N x))

private theorem report_rate {limit : Cost X} (h : Rate 0 limit) : Rate 0 (fun N x=>reportBound N (limit N x)) := by
  let c := Rate.c (X:=X)
  have stock : Rate (X:=X) 0 (fun N _=>LateInternalGatePrices.genus (FifthOwnRationalPopulation.rationalCutoff N)) := by
    have r := MainTenQuotaNumeralsCm.rational_rate
    exact ⟨r.sign,fun ε p=>(r.bound ε p).mono fun N paid _=>paid ()⟩
  have numeric := (((Rate.bits.add ((c 2).left h)).add (Request.point_rate false h)).add (c 2)).pow ScreenReport.exponent
  have combined := numeric.right (((c 2).left stock).add (c 1))
  simpa only [reportBound,two_mul,add_assoc] using combined

theorem rate (entry : T) {limit carrier : Cost X} (h : Rate 0 limit) (b : Rate 0 carrier) :
    Rate 0 (fun N x=>fare entry N (limit N x) (carrier N x)) := by
  let c := Rate.c (X:=X)
  have fields := fs_rate (((c 3).left Rate.bits).add (c 1))
  have area := (c 8).left ((((((h.add (drawn_rate h)).add (job_rate h)).add b).add fields).add
    (BitYFlagAccept.report_rate X)).add (c 100))
  have rank := rank_rate entry h
  have rankWrap := suspend_rate rankOpen rankKeep area
  have algWrap := suspend_rate algOpen algKeep area
  have carrierWrap := suspend_rate carrierOpen carrierKeep area
  have screenWrap := suspend_rate screenOpen screenKeep area
  have report := report_rate h
  have exchangeRate : Rate 0 (fun N x=>TreeIO.cubic exchange (160*wireRoom N (limit N x) (carrier N x)+132)) := by
    have hw : Rate 0 (fun N x=>wireRoom N (limit N x) (carrier N x)) := by
      simpa only [wireRoom] using area
    simpa only [zero_add] using TreeIO.cubic_rate exchange (((c 160).left hw).add (c 132))
  exact ((((((((rank.add rankWrap).add algWrap).add carrierWrap).add screenWrap).add report).add exchangeRate).add
    ((c 7).left area)).add (c 30))

end NarrowUniformCarrierRateCm

#print axioms NarrowUniformCarrierRateCm.retainedRoom_rate
#print axioms NarrowUniformCarrierRateCm.rate
