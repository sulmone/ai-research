/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowCensusFieldsScreenCm
public import NarrowGroupedStripIndexedCm

public section

/-! Recover the typed rank and rational report behind each physical
census frame, then use the group's fixed-strip proof for every field. -/
noncomputable section
namespace NarrowGroupedStripCarriersCm

open BitTape BitXCode
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open NarrowCensusFieldsScreenCm (Carrier Field)
open NarrowCensusFieldMountCm (entries)
open NarrowGroupedStripIndexedCm (Shares)
open NarrowFieldPacketRequestsCm (Kind)

set_option maxRecDepth 28000
set_option maxHeartbeats 4100000

inductive Certified {N : ℕ} (R : Request N) (bulk : Bool) (field : ℕ) :
    ℕ → List (Option (T×T)) → Prop
  | done (i : ℕ) : Certified R bulk field i []
  | miss {i : ℕ} {rest : List (Option (T×T))}
      (next : Certified R bulk field (i+1) rest) : Certified R bulk field i (none::rest)
  | hit {i : ℕ} {rest : List (Option (T×T))} (rat : Report)
      (width : i.size≤BitYSource.Rank.width R.s) (got : Trial.got R i=true)
      (next : Certified R bulk field (i+1) rest) :
      Certified R bulk field i (some (BandCandidateCm.metadata bulk field R i,ScreenReport.output rat)::rest)

theorem receipt {N : ℕ} {R : Request N} {bulk : Bool} {field i : ℕ}
    {answers : List (Option (T×T))} (certified : Certified R bulk field i answers) :
    ∃ rows : List (Carrier R),rows.map Carrier.tree=entries i answers ∧ rows.length=answers.countP Option.isSome := by
  induction certified with
  | done => exact ⟨[],rfl,rfl⟩
  | miss next ih => simpa [entries] using ih
  | @hit i rest rat width got next ih =>
    obtain ⟨tail,physical,size⟩ := ih
    let now : Carrier R := ⟨i,BandCandidateCm.metadata bulk field R i,rat,width,got⟩
    exact ⟨tail++[now],by simp only [List.map_append,List.map_cons,List.map_nil,physical]; rfl,
      by simp only [List.length_append,List.length_singleton,List.countP_cons,Option.isSome_some,ite_true,size]⟩

@[expose] def onField {N : ℕ} {entry : T} (kind : Kind) (g : NarrowAddressRunsCm.Group N)
    (j : NarrowGroupFramesCm.Job N) (id limit : ℕ) (ctx : T)
    (common : Shares kind g.head j) (ok : Trial.Ok entry (.pair (num id) ctx) j.request limit) :
    Field entry g.head.request :=
  ⟨id,ctx,j.request,limit,common.1.symm,ok⟩

theorem field_packet {N : ℕ} {entry : T} (kind : Kind) (g : NarrowAddressRunsCm.Group N)
    (j : NarrowGroupFramesCm.Job N) (id limit : ℕ) (ctx : T)
    (common : Shares kind g.head j) (ok : Trial.Ok entry (.pair (num id) ctx) j.request limit)
    (stamp : j.ctx=.pair (num id) ctx) :
    (onField kind g j id limit ctx common ok).template=NarrowGroupFramesCm.template j := by
  unfold Field.template onField NarrowGroupFramesCm.template
  rw [stamp]

end NarrowGroupedStripCarriersCm

#print axioms NarrowGroupedStripCarriersCm.receipt
#print axioms NarrowGroupedStripCarriersCm.field_packet
