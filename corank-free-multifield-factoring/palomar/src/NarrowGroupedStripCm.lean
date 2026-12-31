/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowFieldPacketRequestsCm
public import BandRationalCarrierCm
public import NarrowAddressRunsCm
import all CompactSourceTemplateCm

@[expose] public section

/-! The active indexed requests use the exact accepted row address.
For a fixed window and cone all fields at that address share the
rational strip, rank decoding and rational screening request. -/
noncomputable section
namespace NarrowGroupedStripCm

open BitTape BitXCode
open BitYSource.Rank (Request)
open NarrowFieldPacketRequestsCm (Job Kind)
open NarrowAddressRequestCm (address)

set_option maxRecDepth 27000
set_option maxHeartbeats 5200000

def request (j : Job) : Kind→Request j.field.N
  | .source => j.trial false
  | .evenBulk => NarrowBulkParityTemplateCm.request (j.trial true) j.field.window.upper false
  | .oddBulk => NarrowBulkParityTemplateCm.request (j.trial true) j.field.window.upper true

theorem encoded (j : Job) (kind : Kind) :
    Trial.request j.context (request j kind)=j.request kind := by
  cases kind <;> rfl

theorem address_eq (j : Job) (kind : Kind) : address (request j kind)=(j.field.Q,j.field.r) := by
  cases kind <;> rfl

theorem strip (a b : Job) (kind : Kind) (window : a.field.window=b.field.window)
    (same : address (request a kind)=address (request b kind)) :
    (request a kind).s=(request b kind).s := by
  rw [address_eq,address_eq] at same
  have q : a.field.Q=b.field.Q := congrArg Prod.fst same
  have r : a.field.r=b.field.r := congrArg Prod.snd same
  cases kind <;> simp [request,Job.trial,NarrowBulkParityTemplateCm.request,CompactSourceTemplateCm.request,
    CompactSourceTemplateCm.strip,CompactSourceTemplateCm.slope,window,q,r] ; rw [window]

theorem rational_y (a b : Job) (kind : Kind) (window : a.field.window=b.field.window) :
    (request a kind).params.y=(request b kind).params.y := by
  cases kind <;> simp only [request,Job.trial,NarrowBulkParityTemplateCm.request,
    CompactSourceTemplateCm.request,CompactSourceTemplateCm.params,window]

theorem rational_base (a b : Job) (kind : Kind) (window : a.field.window=b.field.window) :
    (request a kind).params.base=(request b kind).params.base := by
  cases kind <;> simp only [request,Job.trial,NarrowBulkParityTemplateCm.request,
    CompactSourceTemplateCm.request,CompactSourceTemplateCm.params,window]

theorem point {N n : ℕ} {R : Request N} {S : Request n} (same : R.s=S.s) (i : ℕ) :
    (R.job i).v=(S.job i).v ∧ Trial.got R i=Trial.got S i := by
  simp [Trial.got,Request.job,Request.point,BitYSource.Rank.Job.v,same]

def bulk : Kind→Bool
  | .source => false
  | _ => true

theorem rational_request (a b : Job) (kind : Kind) (commonN : a.field.N=b.field.N)
    (window : a.field.window=b.field.window) (same : address (request a kind)=address (request b kind)) (i : ℕ) :
    let R := request a kind
    let S := request b kind
    (BandCandidateCm.splitJobs (bulk kind) R (R.job i).v).left=
      (BandCandidateCm.splitJobs (bulk kind) S (S.job i).v).left := by
  have s := strip a b kind window same
  have y := rational_y a b kind window
  have lower := rational_base a b kind window
  have r := (point s i).1
  dsimp only [BandCandidateCm.splitJobs,T.left]
  rw [s,y,lower,r,commonN]

theorem label_for_field {N n : ℕ} {R : Request N} {S : Request n} (same : R.s=S.s)
    (isBulk : Bool) (ordinal i : ℕ) :
    BandCandidateCm.metadata isBulk ordinal R i=BandCandidateCm.metadata isBulk ordinal S i := by
  simp only [BandCandidateCm.metadata,(point same i).1,same]

end NarrowGroupedStripCm

#print axioms NarrowGroupedStripCm.strip
#print axioms NarrowGroupedStripCm.rational_request
