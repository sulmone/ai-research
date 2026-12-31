/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripRankReplayCm
public import Batteries.Tactic.OpenPrivate
public import BandParentCm
public import BandRationalCarrierCm
import all BandRationalCarrierCm

public section

/-! Padded ranks and malformed parent divisions produce no census
entry. Their exact physical clocks still enter the paid transcript. -/
noncomputable section
namespace NarrowGroupedStripRankRejectCm

open BitTape BitXCode BitYCost
open TreeIO (state)
open BitYSource.Rank (Request)
open NarrowCarrierRankWalkCm (header packet visits Transcript lapBound)
open NarrowGroupedStripRationalSoundCm (job)
open BandCandidateCm (splitJobs metadata retainedValue)
open BandParentCm (openProgram)
open private extract extracted finish finishBody from BandRationalCarrierCm

set_option maxRecDepth 35500
set_option maxHeartbeats 5900000

@[expose] def rankPrice {N : ℕ} (R : Request N) (ctx : T) (field i fuel cap smallWork : ℕ) :=
  let req := Trial.request (.pair (num field) ctx) R
  Suspend.roundFee NarrowCarrierRankWalkCm.openRank NarrowCarrierRankWalkCm.closeRank
    (header req i (fuel+1) cap) (Trial.drawn (.pair (num field) ctx) R i) T.nil (packet req i fuel cap none)
    true true 24 (visits i fuel cap) smallWork

theorem padding {N : ℕ} {entry ctx : T} {R : Request N} {limit field i fuel cap : ℕ}
    (bulk : Bool) (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (fit : i.size≤BitYSource.Rank.width R.s) (out : Trial.got R i=false) :
    let req := Trial.request (.pair (num field) ctx) R
    (NarrowCarrierRankWalkCm.scanRank entry bulk).Exec
      (state (header req i (fuel+1) cap) true) (state (packet req i fuel cap none) true) []
      (rankPrice R ctx field i fuel cap (DeterministicBandCandidateCm.price entry ctx bulk R i field limit+1+1)) :=
  NarrowCarrierRankWalkCm.ranked bulk (answer:=none) (BandRationalCarrierCm.padding bulk ready fit out)

def malformedPrice {N : ℕ} (entry ctx : T) (R : Request N) (bulk : Bool) (field i limit : ℕ) :=
  let j := job R bulk i
  let raw := retainedValue bulk field R i
  let rat := (splitJobs bulk R (R.job i).v).left
  let paid := TreeIO.bill openProgram j.input j.ready false j.parseCost+1+1
  DeterministicBandCandidateCm.price entry ctx bulk R i field limit+1+
    (Suspend.roundFee extract finish raw rat T.nil T.nil true false 8 20 paid+2+1)

theorem malformed {N : ℕ} {entry ctx : T} {R : Request N} {limit field i fuel cap : ℕ}
    (bulk : Bool) (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (fit : i.size≤BitYSource.Rank.width R.s) (got : Trial.got R i=true) (invalid : (job R bulk i).valid=false) :
    let req := Trial.request (.pair (num field) ctx) R
    (NarrowCarrierRankWalkCm.scanRank entry bulk).Exec
      (state (header req i (fuel+1) cap) true) (state (packet req i fuel cap none) true) []
      (rankPrice R ctx field i fuel cap (malformedPrice entry ctx R bulk field i limit)) := by
  have loaded := DeterministicBandCandidateCm.mounted bulk ready fit
  simp only [retainedValue,got,ite_true] at loaded
  let pair := splitJobs bulk R (R.job i).v
  let lbl := metadata bulk field R i
  let j := job R bulk i
  let raw := T.pair pair lbl
  have bad := BandParentCm.malformed j invalid
  have equal : j.input=pair.left := rfl
  rw [equal] at bad
  have blank : Call finish (.pair .nil (.pair (.pair pair.left pair.right) lbl))
      (.pair .nil (.bit false)) 20 := by
    apply Call.body
    let ρ := TreeIO.frame finishBody (.pair .nil (.pair (.pair pair.left pair.right) lbl)) .nil
    have x : Within .arg ρ (.pair .nil (.pair (.pair pair.left pair.right) lbl)) 2 := .arg
    exact (x.left.fst.no (Within.literal (y:=T.pair .nil (.bit false)))).mono (j:=20) (by decide)
  have rest := Suspend.go (extracted pair.left pair.right lbl) bad blank
  have copied : T.pair pair.left pair.right=pair := rfl
  rw [copied] at rest
  have actual : (BandRationalCarrierCm.block entry bulk).Exec
      (state (Trial.drawn (.pair (num field) ctx) R i) true) (state .nil false) []
      (malformedPrice entry ctx R bulk field i limit) := by
    simpa only [BandRationalCarrierCm.block,BandRationalCarrierCm.screen,malformedPrice,
      retainedValue,got,ite_true,List.nil_append,pair,lbl,j,equal] using loaded.draw.seq (Suspend.once rest)
  exact NarrowCarrierRankWalkCm.ranked bulk (answer:=none) actual

end NarrowGroupedStripRankRejectCm

#print axioms NarrowGroupedStripRankRejectCm.padding
#print axioms NarrowGroupedStripRankRejectCm.malformed
