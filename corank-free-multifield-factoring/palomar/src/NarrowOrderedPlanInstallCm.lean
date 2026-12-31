/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowReadyGroupedPlanCm
public import NarrowLiveGroupedPacketReaderCm

@[expose] public section

/-! Install the actual finite field plan at the original source or bulk
geometry. Counter room comes from its actual physical rank budget and
scheduled retained cap. -/
noncomputable section
namespace NarrowOrderedPlanInstallCm

open BitTape BitXCode
open NarrowAddressRunsCm (Group)
open NarrowCarrierRankWalkCm (fuel rawBudget)
open NarrowFieldPacketRequestsCm (Kind)
open CompactSourceTemplateCm (Window entry)
open NarrowReadyGroupedPlanCm (span parent)
open NarrowUniformPaidScanCm (FieldRoom)
open NarrowCensusFieldsScreenCm (Field)
open NarrowGroupedStripTranscriptCm (scheduledCap)
open FifthOwnRationalPopulation (rationalCutoff)
open NarrowOrderedGroupReaderCm (Plan)

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6600000

def raw (w : Window) (kind : Kind) := rawBudget (span w kind) (parent w kind)

def counters (N : ℕ) (w : Window) (kind : Kind) := (raw w kind).size+(scheduledCap N kind).size

theorem install {N L : ℕ} (w : Window) (kind : Kind) (gs : List (Group N))
    (stock : w.rational ≤ rationalCutoff N)
    (rooms : ∀ g∈gs, (g.head.request.s.V=span w kind ∧ g.head.request.s.q=parent w kind ∧
        g.head.request.params.y=w.rational) ∧ (∃ field ctx,g.head.ctx=.pair (num field) ctx ∧
        Trial.Ok entry (.pair (num field) ctx) g.head.request L) ∧
      ∃ fs : List (Field entry g.head.request),fs.map Field.template=g.raw ∧ ∀ f∈fs,FieldRoom L f) :
    ∃ ps : List (@Plan N entry (scheduledCap N kind) L (counters N w kind) (raw w kind)),
      ps.map Plan.group=gs := by
  have each (g : Group N) (member : g∈gs) :
      ∃ p : @Plan N entry (scheduledCap N kind) L (counters N w kind) (raw w kind),p.group=g := by
    obtain ⟨⟨v,q,y⟩,⟨field,ctx,tag,ready⟩,fs,templates,widths⟩ := rooms g member
    have rawEq : rawBudget g.head.request.s.V g.head.request.s.q=raw w kind := by
      rw [v,q,raw]
    have fuelFit : fuel g.head.request.s ≤ raw w kind := (min_le_right _ _).trans rawEq.le
    have count : (fuel g.head.request.s).size ≤ counters N w kind :=
      (Nat.size_le_size fuelFit).trans (Nat.le_add_right _ _)
    have slots : (scheduledCap N kind).size ≤ counters N w kind := Nat.le_add_left _ _
    have cut := y.trans_le stock
    exact ⟨⟨g,⟨ctx,field,tag,ready,cut,count,slots,fs,templates,widths⟩,rawEq.le⟩,rfl⟩
  let ps := gs.attach.map fun g=>(each g.val g.property).choose
  refine ⟨ps,?_⟩
  calc
    ps.map Plan.group=gs.attach.map Subtype.val := by
      unfold ps
      rw [List.map_map]
      exact List.map_congr_left (fun g _=>(each g.val g.property).choose_spec)
    _=gs := by simpa only [id_eq,List.map_id] using (List.attach_map_val (f:=id) (l:=gs))

end NarrowOrderedPlanInstallCm

#print axioms NarrowOrderedPlanInstallCm.install
