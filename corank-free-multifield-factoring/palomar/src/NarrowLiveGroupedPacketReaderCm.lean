/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowChronologicalPacketMountCm
public import NarrowOrderedGroupDepthCm

@[expose] public section

/-! A finite reader for the actual source or parity plan mounts directly
inside the saved packet controller. The reached frame writer uses only
the chronological prior address. -/
noncomputable section
namespace NarrowLiveGroupedPacketReaderCm

open BitTape BitXCode BitTape.Packing
open NarrowFieldPacketRequestsCm (Job Kind)
open NarrowAddressRunsCm (joined Valid)
open NarrowGroupFramesCm (template last)
open NarrowOrderedGroupReaderCm (Plan reader)
open NarrowOrderedGroupDepthCm (allowance)
open NarrowChronologicalGroupFramesCm (room)
open NarrowPacketGroupedPassCm (bank entry drain bulk price)

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 7100000

theorem reached {N L C rawRoom : ℕ} (kind : Kind) (js : List Job) (prior : List Cell)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (plans : List (@Plan N entry (NarrowGroupedStripTranscriptCm.scheduledCap N kind) L C rawRoom))
    {w : Stream} {word : List Bool}
    (wordCovered : Draw.Covers w 0 word)
    (slots : (NarrowGroupedStripTranscriptCm.scheduledCap N kind).size ≤ C)
    (valid : Valid none (plans.map Plan.group))
    (frames : batch id (js.map (fun j=>j.request kind))=batch template (joined (plans.map Plan.group)))
    (horizon : allowance entry (bulk kind) N L C (NarrowGroupedStripTranscriptCm.scheduledCap N kind) rawRoom
      plans.length (joined (plans.map Plan.group)).length ≤ word.length) :
    let cap := NarrowGroupedStripTranscriptCm.scheduledCap N kind
    let M := room L C
    let gs := plans.map Plan.group
    let p := NarrowFieldPacketRequestsCm.finished js
    ∃ out tail used work,word=used++tail ∧
      (NarrowPacketGroupedPassCm.block kind).Exec
        (bank (NarrowFieldPacketRequestsCm.unopened js) (NarrowGroupedPassCm.start [] cap prior))
        (bank (drain p kind) (NarrowGroupedPassCm.finished (last none (joined gs)) cap (out++prior)))
        used (NarrowFieldPacketRequestsCm.price js+6+1+price cap M gs work) ∧ Draw.Covers w 0 used ∧
      work+1 ≤ allowance entry (bulk kind) N L C cap rawRoom plans.length (joined gs).length := by
  intro cap M gs p
  have depth : (reader rh grh (bulk kind) plans).depth ≤ word.length :=
    (NarrowOrderedGroupDepthCm.depth_bound (rh:=rh) (grh:=grh) (bulk:=bulk kind) plans).trans horizon
  obtain ⟨out,tail,seen⟩ := SmallFactorStreamedGuarantee.reads (reader rh grh (bulk kind) plans) word depth
  obtain ⟨used,wire,eq,actual⟩ := NarrowOrderedGroupReaderCm.reached wordCovered seen
  obtain ⟨rational,trace,raw⟩ := NarrowPaidGroupCensusCm.projected actual
  obtain ⟨work,paid,reachedCost⟩ := NarrowUniformGroupWorkCm.projected trace
  have opening := NarrowOrderedGroupDepthCm.wire_bound actual
  have widths := NarrowChronologicalGroupFramesCm.flat_width plans
  have ready := NarrowChronologicalGroupFramesCm.fits (cap:=cap) (joined gs) slots widths
  have init := NarrowChronologicalGroupFramesCm.initial cap L C slots
  obtain ⟨ran,fair⟩ := NarrowChronologicalPacketMountCm.reached kind js prior frames valid ready init paid
  refine ⟨out,tail,used,work,eq,ran,fair,?_⟩
  simp only [List.length_map] at raw opening
  unfold allowance
  simp only [cap,gs] at raw opening reachedCost ⊢
  omega

end NarrowLiveGroupedPacketReaderCm

#print axioms NarrowLiveGroupedPacketReaderCm.reached
