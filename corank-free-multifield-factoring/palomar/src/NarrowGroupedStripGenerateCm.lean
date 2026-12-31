/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripRationalTranscriptCm
public import NarrowGroupedStripCleanupCm

@[expose] public section

/-! Feed the actual grouped rational scan directly into its typed
census. This includes clipped addresses with more raw hits than
the retaining budget. -/
noncomputable section
namespace NarrowGroupedStripGenerateCm

open BitTape BitXCode
open NarrowAddressRunsCm (Group)
open NarrowGroupedStripRationalTranscriptCm (Scan)
open NarrowGroupedStripTranscriptCm (Census Screens TypedTrace)

set_option maxRecDepth 29500
set_option maxHeartbeats 4250000

def census {N : ℕ} (g : Group N) (entry ctx : T) (bulk : Bool) (field limit fare cap : ℕ) (w : Stream)
    {answers : List (Option (T×T))} {bits : List Bool}
    (same : g.head.ctx=.pair (num field) ctx)
    (ready : Trial.Ok entry (.pair (num field) ctx) g.head.request limit)
    (scan : Scan entry ctx bulk g.head.request field limit fare 0 cap answers bits)
    (full : answers.length=NarrowCarrierRankWalkCm.fuel g.head.request.s)
    (fair : Draw.Covers w 0 bits) : Census entry bulk cap g w bits :=
  let actual := Scan.project ready scan
  NarrowGroupedStripClipCm.census field fare answers
    (by simpa only [same] using actual.1) full fair
    (NarrowGroupedStripRationalSoundCm.encoded actual.2)

theorem retained {N : ℕ} (g : Group N) (entry ctx : T) (bulk : Bool) (field limit fare cap : ℕ) (w : Stream)
    {answers : List (Option (T×T))} {bits : List Bool}
    (same : g.head.ctx=.pair (num field) ctx)
    (ready : Trial.Ok entry (.pair (num field) ctx) g.head.request limit)
    (scan : Scan entry ctx bulk g.head.request field limit fare 0 cap answers bits)
    (full : answers.length=NarrowCarrierRankWalkCm.fuel g.head.request.s) (fair : Draw.Covers w 0 bits) :
    (census g entry ctx bulk field limit fare cap w same ready scan full fair).paid.length=
      min cap (answers.countP Option.isSome) := by
  let actual := Scan.project ready scan
  have counted := (Classical.choose_spec
    (NarrowGroupedStripCarriersCm.receipt
      (NarrowGroupedStripClipCm.typed (NarrowGroupedStripRationalSoundCm.encoded actual.2) cap))).2
  change _=(NarrowGroupedStripClipCm.clip cap answers).countP Option.isSome at counted
  exact counted.trans (NarrowGroupedStripClipCm.count cap answers)

end NarrowGroupedStripGenerateCm

#print axioms NarrowGroupedStripGenerateCm.census
#print axioms NarrowGroupedStripGenerateCm.retained
