/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowUniformPaidScanCm
public import NarrowReachedGroupBillsCm

@[expose] public section

/-! Use the actual clipped rational census for each paid algebraic field
scan, and keep the exact signed screen output and fair cursor. -/
noncomputable section
namespace NarrowUniformGroupWorkCm

open BitTape BitXCode BitTape.Packing
open TreeIO (width)
open NarrowAddressRunsCm (Group joined requests)
open NarrowCensusFieldsScreenCm (Carrier Field)
open NarrowGroupedStripGenerateCm (census)
open NarrowGroupedStripTranscriptCm (Census clearCap clear_le)
open NarrowCarrierRankWalkCm (fuel rawBudget)
open NarrowUniformPaidScanCm (FieldRoom Batch)
open NarrowActualCensusChargesCm (perField)
open NarrowRationalCarrierWidthCm (room)
open NarrowUniformCarrierFareCm (fare)

set_option autoImplicit false
set_option maxRecDepth 35700
set_option maxHeartbeats 6800000

variable {N : ℕ} {entry : T} {bulk : Bool} {cap : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

structure ReadGroup (entry : T) (bulk : Bool) (cap L : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (g : Group N) (w : Stream) (first last : List Bool) (ys : List (List T)) where
  context : T
  field : ℕ
  limit : ℕ
  localFare : ℕ
  answers : List (Option (T×T))
  same : g.head.ctx=.pair (num field) context
  ready : Trial.Ok entry (.pair (num field) context) g.head.request limit
  scan : NarrowGroupedStripRationalTranscriptCm.Scan entry context bulk g.head.request field limit localFare 0 cap answers first
  full : answers.length=fuel g.head.request.s
  fair : Draw.Covers w 0 first
  fits : limit ≤ L
  fields : List (Field entry g.head.request)
  addresses : fields.map Field.template=g.raw
  rooms : ∀ f∈fields,FieldRoom L f
  algebraic : Batch entry g.head.request rh grh
    (census g entry context bulk field limit localFare cap w same ready scan full fair).paid
    fields ys (Fair.drop first.length w) last

def ReadGroup.retained {L : ℕ} {g : Group N} {w : Stream} {first last : List Bool} {ys : List (List T)}
    (a : ReadGroup entry bulk cap L rh grh g w first last ys) : Census entry bulk cap g w first :=
  census g entry a.context bulk a.field a.limit a.localFare cap w a.same a.ready a.scan a.full a.fair

theorem carried {L : ℕ} {g : Group N} {w : Stream} {first last : List Bool} {ys : List (List T)}
    (a : ReadGroup entry bulk cap L rh grh g w first last ys) :
    ∀ r∈a.retained.paid,width r.tree ≤ room N L := by
  have actual := (NarrowGroupedStripRationalTranscriptCm.Scan.project a.ready a.scan).2
  have stored := a.retained.stored
  change a.retained.paid.map Carrier.tree=NarrowCensusFieldMountCm.entries 0
    (NarrowGroupedStripClipCm.clip cap a.answers) at stored
  have exactWidth := NarrowRationalCarrierWidthCm.reached_carriers rh grh a.ready actual a.retained.paid stored
  intro r present
  exact (exactWidth r present).trans (NarrowUniformCarrierFareCm.retained_room_mono N a.fits)

theorem screens {L : ℕ} {g : Group N} {w : Stream} {first last : List Bool} {ys : List (List T)}
    (a : ReadGroup entry bulk cap L rh grh g w first last ys) :
    ∃ work,NarrowCensusFieldsCm.Trace (ReachedBandCarrierScreenCm.block entry)
      (NarrowCensusFieldMountCm.entries 0 a.retained.answers) g.raw ys (Fair.drop first.length w) last work ∧
      work ≤ g.raw.length*perField cap (room N L) L (fare entry N L (room N L)) := by
  have total := congrArg List.length a.retained.stored
  have size : a.retained.paid.length ≤ cap := by
    rw [List.length_map,NarrowActualCensusChargesCm.entries_count] at total
    exact total.trans_le a.retained.fit
  obtain ⟨work,scan,paid⟩ := NarrowUniformPaidScanCm.capped a.rooms (carried a) size a.algebraic
  have fieldCount := congrArg List.length a.addresses
  rw [List.length_map] at fieldCount
  refine ⟨work,?_,fieldCount ▸ paid⟩
  simpa only [a.retained.stored,a.addresses] using scan

inductive Trace (entry : T) (bulk : Bool) (cap L : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    List (Group N) → List Cell → Stream → List Bool → ℕ → ℕ → Prop
  | done (w : Stream) : Trace entry bulk cap L rh grh [] [] w [] 0 0
  | next {g : Group N} {gs : List (Group N)} {ys : List (List T)} {out : List Cell}
      {w : Stream} {first last later : List Bool} {source wire : ℕ}
      (head : ReadGroup entry bulk cap L rh grh g w first last ys)
      (tail : Trace entry bulk cap L rh grh gs out (Fair.drop (first++last).length w) later source wire) :
      Trace entry bulk cap L rh grh (g::gs) (out++NarrowCensusFieldsCm.archives ys) w ((first++last)++later)
        (fuel g.head.request.s*(head.localFare+2)+source)
        (NarrowReachedGroupBillsCm.opening g.head.ctx g.head.request cap g.raw
          (clearCap g cap head.retained.answers ys (requests cap gs))+wire)

theorem projected {L : ℕ} {gs : List (Group N)} {out : List Cell} {w : Stream} {bits : List Bool}
    {source wire : ℕ} (actual : Trace entry bulk cap L rh grh gs out w bits source wire) :
    ∃ work,NarrowGroupedStripQueueCm.Trace entry bulk cap gs out w bits work ∧
      work ≤ source+wire+(joined gs).length*perField cap (room N L) L (fare entry N L (room N L)) := by
  induction actual with
  | done w => exact ⟨0,.done w,by simp [joined]⟩
  | @next g gs ys out w first last later source wire head tail ih =>
    let kept := head.retained
    let clearance := clearCap g cap kept.answers ys (requests cap gs)
    obtain ⟨work,screen,charged⟩ := screens head
    obtain ⟨remaining,rest,bounded⟩ := ih
    have ran : NarrowGroupedStripQueueCm.Trace entry bulk cap (g::gs) (out++NarrowCensusFieldsCm.archives ys)
        w ((first++last)++later)
        (NarrowGroupQueueCm.fee g.head.ctx g.head.request cap head.localFare g.raw work clearance+2+remaining) :=
      .next kept.physical kept.length kept.fit kept.cover screen
        (clear_le g cap kept.answers ys (requests cap gs)) rest
    refine ⟨_,ran,?_⟩
    rw [NarrowReachedGroupBillsCm.group_fee]
    have count : g.raw.length=g.jobs.length := List.length_map _
    rw [count] at charged
    simp only [joined,List.flatMap_cons,List.length_append,Nat.add_mul] at bounded ⊢
    change NarrowReachedGroupBillsCm.opening _ _ _ _ clearance+_+work+remaining ≤ _
    dsimp only [clearance,kept]
    omega

theorem reached {L : ℕ} {kind : NarrowFieldPacketRequestsCm.Kind} {gs : List (Group N)}
    {out prior : List Cell} {w : Stream} {bits : List Bool} {source wire : ℕ}
    (actual : Trace entry (NarrowGroupedStripCm.bulk kind) (NarrowGroupedStripTranscriptCm.scheduledCap N kind)
      L rh grh gs out w bits source wire) :
    ∃ work,(NarrowGroupQueueCm.block entry (NarrowGroupedStripCm.bulk kind)).Exec
      (NarrowGroupQueueCm.start (requests (NarrowGroupedStripTranscriptCm.scheduledCap N kind) gs) prior)
      (NarrowGroupQueueCm.start [] (out++prior)) bits (work+1) ∧ Draw.Covers w 0 bits ∧
      work ≤ source+wire+(joined gs).length*
        perField (NarrowGroupedStripTranscriptCm.scheduledCap N kind) (room N L) L (fare entry N L (room N L)) := by
  obtain ⟨work,trace,bill⟩ := projected actual
  obtain ⟨ran,cover⟩ := NarrowGroupedStripQueueCm.reached prior trace
  exact ⟨work,ran,cover,bill⟩

end NarrowUniformGroupWorkCm

#print axioms NarrowUniformGroupWorkCm.screens
#print axioms NarrowUniformGroupWorkCm.reached
