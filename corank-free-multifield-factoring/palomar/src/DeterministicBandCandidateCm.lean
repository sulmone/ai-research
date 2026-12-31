/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandCandidateArchiveCm
public import Batteries.Tactic.OpenPrivate
public import BandCandidateCm
import all BandCandidateCm

public section

/-! Evaluate a mounted rank from a deterministic strip walk. The
screen reads only the subsequent report coins. -/
noncomputable section
namespace DeterministicBandCandidateCm

open BitTape BitXCode
open TreeIO (state)
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open BandCandidateCm (retainedValue metadata splitJobs visits)
open private archiveProducer archive_produce_run from BandCandidateCm

set_option maxRecDepth 28000
set_option maxHeartbeats 4600000

def prepare (entry : T) (bulk : Bool) := TreeIO.body (archiveProducer entry bulk)
def block (entry : T) (bulk : Bool) :=
  (prepare entry bulk).draw.seq ((BandCandidateArchiveCm.screen bulk).again .second)

def price {N : ℕ} (entry ctx : T) (bulk : Bool) (R : Request N) (i field limit : ℕ) :=
  TreeIO.bill (archiveProducer entry bulk) (Trial.drawn (.pair (num field) ctx) R i)
    (retainedValue bulk field R i) (Trial.got R i) (visits R i limit+110)

theorem mounted {N : ℕ} {entry ctx : T} {R : Request N} {limit field i : ℕ}
    (bulk : Bool) (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (rank : i.size ≤ BitYSource.Rank.width R.s) :
    (prepare entry bulk).Exec (state (Trial.drawn (.pair (num field) ctx) R i) true)
      (state (retainedValue bulk field R i) (Trial.got R i)) (price entry ctx bulk R i field limit) :=
  TreeIO.one (archive_produce_run bulk ready rank)

theorem screened {N : ℕ} {entry ctx : T} {R : Request N} {limit field i work : ℕ}
    {coins : List Bool} {rat alg : Report}
    (bulk : Bool) (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (rank : i.size ≤ BitYSource.Rank.width R.s) (good : Trial.got R i = true)
    (reports : (BandCandidateCm.screen bulk).Exec (state (splitJobs bulk R (R.job i).v) true)
      (state (.pair (BandCandidateArchiveCm.reply true rat) (BandCandidateArchiveCm.reply true alg)) false) coins work) :
    ∃ cost, (block entry bulk).Exec (state (Trial.drawn (.pair (num field) ctx) R i) true)
      (state (BandCandidateArchiveCm.row (metadata bulk field R i) rat alg) false) coins cost := by
  have opened := mounted bulk ready rank
  simp only [retainedValue,good,ite_true] at opened
  obtain ⟨_, packed⟩ := BandCandidateArchiveCm.recorded (metadata:=metadata bulk field R i) bulk reports
  exact ⟨_,by simpa only [block,List.nil_append] using opened.draw.seq (Suspend.once packed)⟩

theorem rejected_rank {N : ℕ} {entry ctx : T} {R : Request N} {limit field i : ℕ}
    (bulk : Bool) (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (rank : i.size ≤ BitYSource.Rank.width R.s) (bad : Trial.got R i = false) :
    (block entry bulk).Exec (state (Trial.drawn (.pair (num field) ctx) R i) true)
      (state .nil false) [] (price entry ctx bulk R i field limit+1+1) := by
  have opened := mounted bulk ready rank
  simp only [retainedValue,bad,Bool.false_eq_true,ite_false] at opened
  simpa only [block,List.nil_append] using
    opened.draw.seq (Suspend.bypass (P:=BandCandidateArchiveCm.screen bulk) (y:=.nil))

end DeterministicBandCandidateCm

#print axioms DeterministicBandCandidateCm.screened
#print axioms DeterministicBandCandidateCm.rejected_rank
