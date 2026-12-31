/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedFixedExportRateCm
public import WideReachedPrefixClockCm
public import WideDirectQueueEnvelopeCm
public import WideDirectArchiveRoomsCm
public import WideDirectFixedPrefixCm
public import Batteries.Tactic.OpenPrivate
public import WideSignedFormatterWidthCm

@[expose] public section

/-! Rate transfer for the one fixed wide-prefix program, using the
measured target count and serialized size premises. -/
noncomputable section
namespace WideDirectFixedClockCm

open Filter BitTape BitTape.Packing
open BitYBackend (Rate Cost)
open RelaxedDispatchCm (Mount)
open CappedPrivateDescendantDemandCm (Record)
open WideReachedQueueArchiveCm (items)
open WideReachedQueueBookCm (reader)
open WideDirectQueueEnvelopeCm (maximum_le_of_reads)
open WideSignedFormatterWidthCm (rowRate)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

variable {N : ℕ}

theorem export_once {W : ℕ} {c : Mount N} (ready : WideDirectCoefficientCm.Ready c W) (algCost B occurrence : ℕ)
    (reports : ∀ R,c.field.Active R → WideDirectDescentCm.reportUnit c W*LateInternalGatePrices.genus R.child≤algCost)
    (range : W≤B) (positive : 2≤B) (field : occurrence.size≤B)
    (area : WideDirectDescentCm.area c W (WideDirectDescentCm.depth c)≤B)
    (ps : List ℕ) (fits : ∀ p∈ps,p.size≤W) (i : ℕ) (index : (i+ps.length).size≤B) :
    WideReachedQueueCapCm.maximum
      (fun os=>WideReachedFixedPrefixCm.exportFee (items occurrence i ps os) (WideDirectArchiveRoomsCm.room B))
      (reader c ps)≤WideReachedFixedExportRateCm.cap (WideDirectArchiveRoomsCm.room B) ps.length := by
  apply maximum_le_of_reads
  intro out coins left read
  have room := WideDirectArchiveRoomsCm.reached ready algCost B occurrence reports range positive field area
    ps fits i index read
  have bound := WideReachedFixedExportRateCm.bound (items occurrence i ps out) _ (fun x hx=>room x hx .cert)
  rwa [WideReachedPrefixClockCm.items_length occurrence i ps out (WideReachedQueueExecCm.read_length c ps read)] at bound

def cap (c : Mount N) (W algCost lo hi firstLo firstHi B K d : ℕ) (main : List (Record N)) :=
  let n := (WideMainDemandCm.primes lo hi main).length
  let adr := (WideMainDemandCm.info lo hi main).u
  WideMainDemandCm.fee lo hi firstLo firstHi K main+1+
    (n*WideDirectDescentCm.price c W algCost+n*(WideDirectQueueEnvelopeCm.scale adr B+2)^d+1)+1+
    WideReachedFixedExportRateCm.cap (WideDirectArchiveRoomsCm.room B) n

theorem uniform : ∃ d : ℕ,∀ {N W : ℕ} {c : Mount N} (_ready : WideDirectCoefficientCm.Ready c W)
    (algCost occurrence ordinal lo hi firstLo firstHi B K : ℕ) (main : List (Record N))
    (_reports : ∀ R,c.field.Active R → WideDirectDescentCm.reportUnit c W*LateInternalGatePrices.genus R.child≤algCost)
    (_fits : ∀ p∈WideMainDemandCm.primes lo hi main,p.size≤W) (_range : W≤B) (_positive : 2≤B)
    (_field : occurrence.size≤B) (_index : (ordinal+(WideMainDemandCm.primes lo hi main).length).size≤B)
    (_area : WideDirectDescentCm.area c W (WideDirectDescentCm.depth c)≤B),
    WideDirectFixedPrefixCm.cap c W algCost occurrence ordinal lo hi firstLo firstHi
      (WideDirectArchiveRoomsCm.room B) K main≤ cap c W algCost lo hi firstLo firstHi B K d main := by
  obtain ⟨d,once⟩ := WideDirectQueueEnvelopeCm.uniform
  refine ⟨d,?_⟩
  intro N W c ready algCost occurrence ordinal lo hi firstLo firstHi B K main reports fits range positive field index area
  let ps := WideMainDemandCm.primes lo hi main
  let adr := (WideMainDemandCm.info lo hi main).u
  have books := WideReachedPrefixClockCm.sum_bound c adr occurrence B ((WideDirectQueueEnvelopeCm.scale adr B+2)^d)
    ps ordinal index
    (fun p hp j ji succ=>once ready algCost adr occurrence j p B reports (fits p hp) range positive field ji succ area)
  have exports := export_once ready algCost B occurrence reports range positive field area ps fits ordinal index
  dsimp only [cap,WideDirectFixedPrefixCm.cap]
  dsimp only [ps,adr] at books exports
  omega

private theorem outputRate {X : ℕ→Type} {B : Cost X} (room : Rate 0 B) :
    Rate 0 (fun N x=>WideSignedFormatterWidthCm.outputBound (B N x)) := by
  have r := ((Rate.c 64).left room).add (Rate.c 240)
  exact ((room.right r).add ((Rate.c 40).left room)).add (Rate.c 150)

private theorem paidRate {X : ℕ→Type} {B : Cost X} (room : Rate 0 B) :
    Rate 0 (fun N x=>WideSignedFormatterFeeCm.bound (B N x)) := by
  let c := Rate.c (X:=X)
  have b := room.add (c 2)
  have arith := ((b.right (((c 64).left b).add (c 60))).add ((c 500).left room)).add (c 1000)
  have row := ((((c 2).left arith).add (c 85)).add arith).add (c 140)
  exact ((room.right row).add ((c 2).left arith)).add (c 350)

theorem rate {X : ℕ→Type} {a b : ℝ} (cfg : ∀ N,X N→Mount N) (main : ∀ N,X N→List (Record N))
    (W alg lo hi firstLo firstHi K B : Cost X) (d : ℕ)
    (count : Rate a (fun N x=>(WideMainDemandCm.primes (lo N x) (hi N x) (main N x)).length))
    (demand : Rate a (fun N x=>WideMainDemandCm.fee (lo N x) (hi N x) (firstLo N x) (firstHi N x) (K N x) (main N x)))
    (core : Rate b (fun N x=>WideDirectDescentCm.price (cfg N x) (W N x) (alg N x)))
    (address : Rate 0 (fun N x=>(WideMainDemandCm.info (lo N x) (hi N x) (main N x)).u))
    (room : Rate 0 B) :
    Rate (a+b) (fun N x=>cap (cfg N x) (W N x) (alg N x) (lo N x) (hi N x) (firstLo N x) (firstHi N x)
      (B N x) (K N x) d (main N x)) := by
  let c := Rate.c (X:=X)
  have support := ((address.add ((c 60).left room)).add (c 40)).add (outputRate room) |>.add (paidRate room)
  have perKey := (support.add (c 2)).pow d
  have width := (((c 2).left (outputRate room)).add ((c 4).left room)).add (c 5)
  have first := (demand.add ((c 1).widen count.sign)).widen (show a≤a+b by linarith only [core.sign])
  have middle := ((count.mul core).add ((count.right perKey).widen (show a≤a+b by linarith only [core.sign]))).add
    ((c 1).widen (add_nonneg count.sign core.sign))
  have suffix := (WideReachedFixedExportRateCm.rate width count).widen (show a≤a+b by linarith only [core.sign])
  exact ((first.add middle).add ((c 1).widen (add_nonneg count.sign core.sign))).add suffix

end WideDirectFixedClockCm

#print axioms WideDirectFixedClockCm.uniform
#print axioms WideDirectFixedClockCm.rate
