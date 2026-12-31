/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideNarrowHistoryCm
public import Batteries.Tactic.OpenPrivate
public import WideNarrowReceiptCm

@[expose] public section

/-! One physical formatter reads the record and band limits from tape
and formats accepted Wide replies for every input integer. -/
noncomputable section
namespace CofinalWideUniformHistoryCm

open BitTape BitXCode BitTape.Packing
open BitYFeasible (Fast Small)
open BandLowerDependenciesCm (bounds)
open WideNarrowReceiptCm (Receipt body)
open WideNarrowHistoryCm (Job)

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 6200000

abbrev Input := Σ N : ℕ,Job N

theorem writer : Emits (fun x : Input=>x.2.archive) (fun x=>x.2.context)
    (fun x=>x.2.room) (fun x=>x.2.stream) (fun x=>x.2.context) := by
  let env := fun x : Input => T.pair x.2.archive x.2.context
  have source : Fast env (fun x=>x.2.room) env := Fast.input
  have projected : Fast (fun x : Input=>T.pair x.2.context x.2.archive)
      (fun x=>x.2.room) (fun x=>x.2.row) :=
    ⟨body,fun x=>WideNarrowReceiptCm.fee x.2.lo x.2.hi x.2.reply,
      Small.scale.mono (fun x=>by unfold Job.room; omega),
      fun x z=>WideNarrowReceiptCm.counted x.2.lo x.2.hi x.2.reply z⟩
  have result := (source.right.pair source.left).bind id projected
  exact (Survey.segment_fast result (Small.scale.mono (fun x=>by unfold Job.room; omega))).pair source.right

def block := Walk.block writer.code

theorem encoded {N : ℕ} (lo hi M : ℕ) (rs : List (Receipt N))
    (room : ∀ r∈rs,(Job.mk lo hi r).room≤M) :
    block.Exec (Walk.place (batch Receipt.signed rs) (bounds lo hi) [])
      (Walk.place (WideNarrowHistoryCm.output lo hi rs) (bounds lo hi) [])
      (Walk.price writer.code (writer.fee M) rs.length) := by
  have walked := Walk.all (p:=writer.code) (M:=writer.fee M) rs (bounds lo hi) (fun r found => by
    let j : Input := ⟨N,lo,hi,r⟩
    have bound : j.2.room≤M := room r found
    exact writer.step j bound (by unfold Job.room at bound; omega)
      (by unfold Job.room at bound; omega) (by unfold Job.room at bound; omega) (by
        change (Packing.segment j.2.row).length≤M
        simp only [Packing.segment,List.length_append,TreeIO.tape_len,List.length_singleton]
        unfold Job.room at bound
        omega))
  simpa only [block,WideNarrowHistoryCm.output,batch,List.flatMap_map,Function.comp_def,
    Job.archive,Job.stream,Job.row] using walked.exec

end CofinalWideUniformHistoryCm

#print axioms CofinalWideUniformHistoryCm.encoded
