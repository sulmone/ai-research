/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowRationalCallbackFareCm
import all NarrowRationalCallbackFareCm
import all NarrowCarrierRankWalkCm

@[expose] public section

/-! Fold exact rational rank decisions and reader receipts into the
physically paid census. Rank and remaining-fuel width bounds follow
from the actual length of this finite census. -/
noncomputable section
namespace NarrowPaidRationalCensusCm

open BitTape BitXCode
open TreeIO (width)
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open NarrowGroupedStripRationalSoundCm (job)
open NarrowGroupedStripRationalTranscriptCm (Step Scan)
open NarrowGroupedStripRankReplayCm (answer)
open NarrowRationalReadStepCm (flags)
open NarrowRationalParentFareCm (area)
open NarrowRationalLapEnvelopeCm (scanned)
open NarrowRationalCallbackFareCm (fare workBound)
open NarrowCarrierRankWalkCm (lapBound remaining reply fuel)
open FifthOwnRationalPopulation (rationalCutoff)

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 7200000

variable {N : ℕ}

inductive ReadRank (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (R : Request N)
    (bulk : Bool) (field i : ℕ) : Option (T×T)→List Bool→Prop
  | padding (ord : i.size ≤ BitYSource.Rank.width R.s) (got : Trial.got R i=false) :
      ReadRank rh grh R bulk field i none []
  | invalid (ord : i.size ≤ BitYSource.Rank.width R.s) (got : Trial.got R i=true)
      (valid : (job R bulk i).valid=false) : ReadRank rh grh R bulk field i none []
  | report {used left : List Bool} {rat : Report} (ord : i.size ≤ BitYSource.Rank.width R.s)
      (got : Trial.got R i=true) (valid : (job R bulk i).valid=true)
      (read : BitYSource.read rh grh false N R.params.base R.params.y
        (job R bulk i).quotient.cofactor (used++left)=some (rat,left)) :
      ReadRank rh grh R bulk field i (answer bulk field R i (flags (job R bulk i) rat) rat) used

theorem paid_rank {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {R : Request N} {bulk : Bool}
    {entry ctx : T} {field i L C f cap : ℕ} {ans : Option (T×T)} {bits : List Bool}
    (ready : Trial.Ok entry (.pair (num field) ctx) R L) (stock : R.params.y ≤ rationalCutoff N)
    (index : i.size ≤ C) (left : (f+1).size ≤ C) (spare : cap.size ≤ C)
    (read : ReadRank rh grh R bulk field i ans bits) :
    ∃ work,Step entry ctx bulk R field L i f cap ans bits work ∧
      lapBound (Trial.request (.pair (num field) ctx) R) i f cap work ans ≤ fare entry bulk N L C := by
  let req := Trial.request (.pair (num field) ctx) R
  have frame : width req ≤ L := ready.2.1
  have missing : width (reply none) ≤ area N L := by
    change width (.nil : T) ≤ _
    rw [TreeIO.nil_width]
    unfold area
    omega
  cases read with
  | padding ord got =>
    let ticket := DeterministicBandCandidateCm.price entry ctx bulk R i field L+1+1
    have bound := NarrowRationalCallbackFareCm.padding_work (bulk:=bulk) ready ord
    have step := (NarrowRationalLapEnvelopeCm.fee (work:=ticket) frame index left spare missing).trans
      (Nat.add_le_add_left bound _)
    exact ⟨_,.padding ord got,step⟩
  | invalid ord got bad =>
    let ticket := NarrowGroupedStripRankRejectCm.malformedPrice entry ctx R bulk field i L
    have bound := NarrowRationalCallbackFareCm.invalid_work (bulk:=bulk) ready ord got
    have step := (NarrowRationalLapEnvelopeCm.fee (work:=ticket) frame index left spare missing).trans
      (Nat.add_le_add_left bound _)
    exact ⟨_,.invalid ord got bad,step⟩
  | @report used suffix rat ord got valid read =>
    let j := job R bulk i
    let outcome := answer bulk field R i (flags j rat) rat
    let ticket := NarrowGroupedStripRankReplayCm.price entry ctx bulk field R i L (flags j rat) rat
      (NarrowRationalReadStepCm.fee j rat)
    obtain ⟨bound,line⟩ := NarrowRationalCallbackFareCm.valid_work rh grh ready ord got stock read
    have reached := NarrowRationalReadStepCm.read_step (entry:=entry) (ctx:=ctx) (field:=field) (limit:=L)
      (fuel:=f) (cap:=cap) rh grh ord got valid read
    have step := (NarrowRationalLapEnvelopeCm.fee (ans:=outcome) (work:=ticket) frame index left spare line).trans
      (Nat.add_le_add_left bound _)
    exact ⟨_,reached,step⟩

inductive ReadCensus (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (R : Request N)
    (bulk : Bool) (field : ℕ) : ℕ→List (Option (T×T))→List Bool→Prop
  | done (i : ℕ) : ReadCensus rh grh R bulk field i [] []
  | next {i : ℕ} {ans : Option (T×T)} {rest : List (Option (T×T))} {first last : List Bool}
      (head : ReadRank rh grh R bulk field i ans first)
      (tail : ReadCensus rh grh R bulk field (i+1) rest last) :
      ReadCensus rh grh R bulk field i (ans::rest) (first++last)

theorem replay {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {R : Request N} {bulk : Bool}
    {entry ctx : T} {field i L C cap : ℕ} {answers : List (Option (T×T))} {bits : List Bool}
    (ready : Trial.Ok entry (.pair (num field) ctx) R L) (stock : R.params.y ≤ rationalCutoff N)
    (room : (i+answers.length).size ≤ C) (slots : cap.size ≤ C)
    (run : ReadCensus rh grh R bulk field i answers bits) :
    Scan entry ctx bulk R field L (fare entry bulk N L C) i cap answers bits := by
  induction run generalizing cap with
  | done i => exact .done i cap
  | @next i ans rest first last head tail ih =>
    have index := (Nat.size_le_size (Nat.le_add_right i (ans::rest).length)).trans room
    have left : (rest.length+1).size ≤ C :=
      (Nat.size_le_size (Nat.le_add_left (rest.length+1) i)).trans room
    obtain ⟨work,rank,bill⟩ := paid_rank ready stock index left slots head
    have after : (i+1+rest.length).size ≤ C := by
      simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1 rest.length] using room
    have remain : (remaining ans cap).size ≤ C := by
      unfold remaining
      split
      · exact (Nat.size_le_size (Nat.sub_le _ _)).trans slots
      · exact slots
    exact .next rank bill (ih after remain)

theorem full {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {R : Request N} {bulk : Bool}
    {entry ctx : T} {field L C cap : ℕ} {answers : List (Option (T×T))} {bits : List Bool}
    (ready : Trial.Ok entry (.pair (num field) ctx) R L) (stock : R.params.y ≤ rationalCutoff N)
    (room : (fuel R.s).size ≤ C) (slots : cap.size ≤ C) (all : answers.length=fuel R.s)
    (run : ReadCensus rh grh R bulk field 0 answers bits) :
    Scan entry ctx bulk R field L (fare entry bulk N L C) 0 cap answers bits :=
  replay ready stock (by simpa only [Nat.zero_add,all] using room) slots run

end NarrowPaidRationalCensusCm

#print axioms NarrowPaidRationalCensusCm.paid_rank
#print axioms NarrowPaidRationalCensusCm.full
