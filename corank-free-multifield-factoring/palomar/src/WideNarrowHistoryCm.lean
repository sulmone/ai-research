/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideNarrowReceiptCm
public import BitTapePackSurvey
public import BitTapePackWire
public import Batteries.Tactic.OpenPrivate
import all BitTapePackSurvey
import all BitTapePackWire

@[expose] public section

/-! Convert the reached wide callback stream into narrow demand
receipts. Its word remains the original returned word. -/
noncomputable section
namespace WideNarrowHistoryCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (width)
open BandLowerDependenciesCm (bounds)
open HistoryDemandSurveyCm (mainFrame)
open WideNarrowReceiptCm (Receipt body)

set_option maxRecDepth 29000
set_option maxHeartbeats 2800000

structure Job (N : ℕ) where
  lo : ℕ
  hi : ℕ
  reply : Receipt N

def Job.context {N : ℕ} (j : Job N) := bounds j.lo j.hi
def Job.archive {N : ℕ} (j : Job N) := j.reply.signed
def Job.row {N : ℕ} (j : Job N) := mainFrame j.lo j.hi j.reply.record
def Job.stream {N : ℕ} (j : Job N) := Packing.segment j.row
def Job.room {N : ℕ} (j : Job N) :=
  WideNarrowReceiptCm.fee j.lo j.hi j.reply + width j.context + width j.archive + width j.row + 1

open BitYFeasible (Fast Small) in
theorem writer (N : ℕ) : Emits (Job.archive (N:=N)) Job.context Job.room Job.stream Job.context := by
  let e := fun j : Job N => T.pair j.archive j.context
  have source : Fast e Job.room e := Fast.input
  have projected : Fast (fun j : Job N => T.pair j.context j.archive) Job.room Job.row :=
    ⟨body, fun j => WideNarrowReceiptCm.fee j.lo j.hi j.reply, Small.scale.mono (fun j=>by unfold Job.room; omega),
      fun j z=>WideNarrowReceiptCm.counted j.lo j.hi j.reply z⟩
  have result := (source.right.pair source.left).bind id projected
  exact (Survey.segment_fast result (Small.scale.mono (fun j=>by unfold Job.room; omega))).pair source.right

def block (N : ℕ) := Walk.block (writer N).code

def output {N : ℕ} (lo hi : ℕ) (rs : List (Receipt N)) :=
  batch (mainFrame lo hi) (rs.map Receipt.record)

theorem encoded {N : ℕ} (lo hi M : ℕ) (rs : List (Receipt N))
    (room : ∀ r∈rs, (Job.mk lo hi r).room≤M) :
    (block N).Exec (Walk.place (batch Receipt.signed rs) (bounds lo hi) [])
      (Walk.place (output lo hi rs) (bounds lo hi) [])
      (Walk.price (writer N).code ((writer N).fee M) rs.length) := by
  have one := Walk.all (p:=(writer N).code) (M:=(writer N).fee M) rs (bounds lo hi) (fun r found => by
    let j : Job N := ⟨lo,hi,r⟩
    have bound : j.room≤M := room r found
    exact (writer N).step j bound (by unfold Job.room at bound; omega) (by unfold Job.room at bound; omega)
      (by unfold Job.room at bound; omega) (by
        change (Packing.segment j.row).length≤M
        simp only [Packing.segment,List.length_append,TreeIO.tape_len,List.length_singleton]
        unfold Job.room at bound
        omega))
  simpa only [block, output, batch, List.flatMap_map, Function.comp_def, Job.archive, Job.stream, Job.row] using one.exec

theorem append_requests {N : ℕ} (lo hi : ℕ) (main : List (CappedPrivateDescendantDemandCm.Record N))
    (wide : List (Receipt N)) :
    CappedPrivateDescendantDemandCm.requests lo hi (main++wide.map Receipt.record) =
      CappedPrivateDescendantDemandCm.requests lo hi main ++
        CappedPrivateDescendantDemandCm.requests lo hi (wide.map Receipt.record) := by
  simp [CappedPrivateDescendantDemandCm.requests]

end WideNarrowHistoryCm

#print axioms WideNarrowHistoryCm.encoded
