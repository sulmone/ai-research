/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowRationalReadStepCm
public import NarrowUniformCarrierRateCm
public import Batteries.Tactic.OpenPrivate
import all NarrowUniformCarrierRateCm
public import BandParentCm
public import BandScreenCm
import all BandScreenCm

public section

/-! Bound the original parent division and its actually reached
ordinary rational screen with a uniform local room. -/
noncomputable section
namespace NarrowRationalParentFareCm

open BitTape BitXCode BitYBackend Filter
open TreeIO (width)
open BitYSource.Rank (Request)
open NarrowGroupedStripRationalSoundCm (job divisor)
open NarrowRationalReadStepCm (fee)
open FifthPrintedGateWiring (Report)
open FifthOwnRationalPopulation (rationalCutoff)
open LateInternalGatePrices (genus)
open BitTape.Private.Source (width_left width_right)
open BandParentCm (openProgram)
open private prepare commit from BandScreenCm
open private fs_rate job_rate suspend_rate from NarrowUniformCarrierRateCm

set_option autoImplicit false
set_option maxRecDepth 35500
set_option maxHeartbeats 6900000

@[expose] def area (N L : ℕ) :=
  8*(N.size+L+Request.pointCap true L+BandCandidateCm.jobWidth N L+
    Trial.fs (3*N.size+1)+BitYFlagAccept.limit (3*N.size+1)+100)

@[expose] def parseRoom (L : ℕ) := 2*(Request.pointCap true L*(159*(L+1)+192))+400

@[expose] def parseBound (N L : ℕ) :=
  TreeIO.cubic openProgram (80*area N L+parseRoom L+40)

@[expose] def reportBound (N L : ℕ) :=
  (N.size+L+L+Request.pointCap true L+2)^ScreenReport.exponent*(genus (rationalCutoff N)+1)

def parentBound (N L : ℕ) :=
  parseBound N L+Suspend.price prepare commit (area N L)+reportBound N L+4

variable {N : ℕ} {R : Request N} {bulk : Bool} {i L : ℕ}

theorem input_width (sized : R.sized L) (iRoom : i.size ≤ BitYSource.Rank.width R.s) :
    width (job R bulk i).quotient.input ≤ area N L := by
  let j := job R bulk i
  have bits : j.quotient.cofactor.size ≤ Request.pointCap true L := (NarrowRationalReadStepCm.quotient_bits (bulk:=bulk) sized iRoom).2
  have a := Genus.width_num j.quotient.cofactor
  have b := Genus.width_num R.params.base
  have c := Genus.width_num R.params.y
  have n := Genus.width_num N
  have flag : width (.bit false)≤3 := by decide
  have base := sized.2.1
  have cut := sized.2.2.1
  change width (.pair (.bit false) (.pair (num N) (.pair (num R.params.base)
    (.pair (num R.params.y) (num j.quotient.cofactor))))) ≤ _
  simp only [TreeIO.pair_width]
  unfold area
  omega

theorem parse_bounded (sized : R.sized L) (iRoom : i.size ≤ BitYSource.Rank.width R.s) (got : Trial.got R i=true)
    (active : Bool) :
    TreeIO.bill openProgram (job R bulk i).input (job R bulk i).ready active (job R bulk i).parseCost ≤ parseBound N L := by
  let j := job R bulk i
  have raw : j.raw.cofactor.size ≤ Request.pointCap true L := (NarrowRationalReadStepCm.quotient_bits (bulk:=bulk) sized iRoom).1
  have strip := sized.1
  unfold BitYPublic.Floor.Strip.size at strip
  have parent : j.parent.size ≤ L+1 := by
    have one : (1:ℕ).size=1 := by decide
    change (divisor R bulk).size ≤ L+1
    cases bulk <;> simp only [divisor,Bool.false_eq_true,ite_true,ite_false] <;> omega
  have step := BitYArithmetic.divCost_le raw parent
  have parse : j.parseCost ≤ parseRoom L := by
    unfold BandParentCm.Job.parseCost parseRoom
    omega
  have jobs := NarrowUniformCarrierWidthCm.jobs_width bulk sized iRoom got
  have left := (width_left (BandCandidateCm.splitJobs bulk R (R.job i).v)).trans jobs
  have src : width j.input ≤ area N L := by
    change width (BandCandidateCm.splitJobs bulk R (R.job i).v).left ≤ _
    exact left.trans (by unfold area; omega)
  have dst : width j.ready ≤ area N L := by
    unfold BandParentCm.Job.ready
    split
    · exact input_width (bulk:=bulk) sized iRoom
    · rw [TreeIO.nil_width]
      unfold area
      omega
  change TreeIO.bill openProgram j.input j.ready active j.parseCost ≤ parseBound N L
  unfold parseBound
  apply TreeIO.cubic_bound
  unfold TreeIO.visits
  omega

theorem parent_fee {rat : Report} {used left : List Bool} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (sized : R.sized L) (iRoom : i.size ≤ BitYSource.Rank.width R.s) (got : Trial.got R i=true)
    (stock : R.params.y ≤ rationalCutoff N)
    (read : BitYSource.read rh grh false N R.params.base R.params.y
      (job R bulk i).quotient.cofactor (used++left)=some (rat,left)) :
    fee (job R bulk i) rat ≤ parentBound N L := by
  let j := job R bulk i
  have parse : TreeIO.bill openProgram j.input j.ready true j.parseCost ≤ parseBound N L :=
    parse_bounded (bulk:=bulk) sized iRoom got true
  have input : width j.quotient.input ≤ area N L := input_width (bulk:=bulk) sized iRoom
  have out := NarrowRationalReadStepCm.report_width rh grh read
  have outRoom : width (ScreenReport.output rat) ≤ area N L := out.trans (by unfold area; omega)
  have bit (v : Bool) : width (.bit v)≤3 := by cases v <;> decide
  have result : width (BandScreenCm.result j.quotient rat) ≤ area N L := by
    unfold BandScreenCm.result
    rw [TreeIO.pair_width]
    have bound := bit (BitPrivatePointInput.acceptTest j.quotient.cutoff j.quotient.cofactor rat.factors)
    unfold area
    omega
  have wrapped : BandScreenCm.price j.quotient rat+1 ≤ Suspend.price prepare commit (area N L)+
      ScreenReport.cost ScreenReport.exponent j.quotient.fast j.quotient.N j.quotient.base j.quotient.cutoff j.quotient.cofactor :=
    Suspend.fits prepare commit true false
      (ScreenReport.cost ScreenReport.exponent j.quotient.fast j.quotient.N j.quotient.base j.quotient.cutoff j.quotient.cofactor)
      input input outRoom result
      (show 4 ≤ area N L by unfold area; omega)
      (show BitYFlagAccept.limit (3*N.size+1)+40 ≤ area N L by unfold area; omega)
  have size : j.quotient.cofactor.size ≤ Request.pointCap true L := (NarrowRationalReadStepCm.quotient_bits (bulk:=bulk) sized iRoom).2
  have bas := sized.2.1
  have cut := sized.2.2.1
  have screenCost : ScreenReport.cost ScreenReport.exponent j.quotient.fast j.quotient.N
      j.quotient.base j.quotient.cutoff j.quotient.cofactor ≤ reportBound N L := by
    unfold ScreenReport.cost reportBound
    change (N.size+R.params.base.size+R.params.y.size+j.quotient.cofactor.size+2)^ScreenReport.exponent *
      (genus R.params.y+1) ≤ _
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.add_le_add_right (WideDirectReportGeometryCm.genus_mono stock) 1)
  change fee j rat ≤ parentBound N L
  unfold fee parentBound
  omega

theorem bound_rate {X : ℕ → Type} {L : Cost X} (room : Rate 0 L) :
    Rate 0 (fun N x=>parentBound N (L N x)) := by
  let c := Rate.c (X:=X)
  have rat := Request.point_rate true room
  have flag := BitYFlagAccept.report_rate X
  have width := fs_rate (((c 3).left Rate.bits).add (c 1))
  have wire : Rate 0 (fun N x=>area N (L N x)) :=
    (c 8).left ((((((Rate.bits.add room).add rat).add (job_rate room)).add width).add flag).add (c 100))
  have parse : Rate 0 (fun N x=>parseRoom (L N x)) :=
    ((c 2).left (rat.right (((c 159).left (room.add (c 1))).add (c 192)))).add (c 400)
  have division : Rate 0 (fun N x=>parseBound N (L N x)) := by
    simpa only [parseBound,zero_add] using TreeIO.cubic_rate openProgram ((((c 80).left wire).add parse).add (c 40))
  have screened := suspend_rate prepare commit wire
  have stock : Rate (X:=X) 0 (fun N _=>genus (rationalCutoff N)) := by
    have proof := MainTenQuotaNumeralsCm.rational_rate
    exact ⟨proof.sign,fun ε p=>(proof.bound ε p).mono fun N bounded _=>bounded ()⟩
  have numeric := ((((Rate.bits.add room).add room).add rat).add (c 2)).pow ScreenReport.exponent
  have report : Rate 0 (fun N x=>reportBound N (L N x)) := numeric.right (stock.add (c 1))
  exact (((division.add screened).add report).add (c 4))

end NarrowRationalParentFareCm

#print axioms NarrowRationalParentFareCm.parse_bounded
#print axioms NarrowRationalParentFareCm.parent_fee
#print axioms NarrowRationalParentFareCm.bound_rate
