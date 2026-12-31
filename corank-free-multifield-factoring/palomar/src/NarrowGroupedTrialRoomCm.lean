/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowFieldPacketWidthCm
public import NarrowGroupedStripCarriersCm
public import NarrowFieldPacketRequestsCm
import all CompactSourceTemplateCm
import all FullPrivateParityCm

@[expose] public section

/-! A literal emitted source packet and its two parity rewrites supply
their own Trial.Ok with the actual selected field and exact request. -/
noncomputable section
namespace NarrowGroupedTrialRoomCm

open Filter BitTape BitXCode BitYBackend
open TreeIO (width)
open NarrowFieldPacketRequestsCm (Job Kind)
open NarrowGroupedStripIndexedCm (Shares)
open NarrowCensusFieldsScreenCm (Field)
open NarrowGroupedStripCm (request)
open CompactSourceTemplateCm (room Window slope entry)

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6500000

def limit (j : Job) :=
  NarrowFieldPacketWidthCm.packetRoom j.index j.field+j.field.n+j.coefficientWidth+j.coefficientWork+30

private theorem slope_le (j : Job) (positive : 0<j.field.window.prime) :
    (slope j.field).size ≤ j.field.window.prime.size := by
  unfold CompactSourceTemplateCm.slope
  generalize j.field.window.prime=p at positive ⊢
  cases p with
  | zero => omega
  | succ p => exact Nat.size_le_size (ZMod.val_lt (BitPrivateTopInput.slope (p+1) j.field.Q j.field.r)).le

theorem width_request (j : Job) (kind : Kind) (positive : 0<j.field.window.prime) :
    width (Trial.request j.context (request j kind)) ≤ limit j := by
  have number := Genus.width_num j.field.N
  have idx := Genus.width_num j.index
  have q := Genus.width_num j.field.Q
  have r := Genus.width_num j.field.r
  have slopeWidth := Genus.width_num (slope j.field)
  have slopeRoom := slope_le j positive
  have prime := Genus.width_num j.field.window.prime
  have height := Genus.width_num j.field.window.height
  have sourceSpan := Genus.width_num j.field.window.sourceSpan
  have bulkSpan := Genus.width_num j.field.window.bulkSpan
  have base := Genus.width_num j.field.window.base
  have rational := Genus.width_num j.field.window.rational
  have upper := Genus.width_num j.field.window.upper
  have degree := Genus.width_num (j.field.n+2)
  have degreeRoom : (j.field.n+2).size ≤ j.field.n.size+3 := by
    have h := BitYArithmetic.size_add j.field.n 2
    have two : (2:ℕ).size=2 := by decide
    omega
  have flag (v : Bool) : width (.bit v)≤3 := by cases v <;> decide
  have fast := flag j.field.window.fast
  have yes := flag true
  have no := flag false
  have zero : width (num 0)≤1 := by decide
  have one : width (num 1)≤5 := by decide
  have two : width (num 2)≤9 := by decide
  have bad : width (integer (0:ℤ))≤5 := by decide
  cases kind <;>
    simp only [request,Job.context,Job.trial,Trial.request,NarrowBulkParityTemplateCm.request,
      CompactSourceTemplateCm.request,CompactSourceTemplateCm.params,CompactSourceTemplateCm.strip,
      BitYSource.Point.params,BitYPublic.Floor.Strip.tree,limit,NarrowFieldPacketWidthCm.packetRoom,room,Window.width,
      Bool.false_eq_true,ite_true,ite_false,Bool.toNat,Bool.cond_true,Bool.cond_false,TreeIO.pair_width,TreeIO.nil_width] <;> omega

theorem request_sized (j : Job) (kind : Kind) (positive : 0<j.field.window.prime) :
    (request j kind).sized (limit j) := by
  have slopeRoom := slope_le j positive
  have two : (2:ℕ).size=2 := by decide
  have zero : (0:ℕ).size=0 := by decide
  have one : (1:ℕ).size=1 := by decide
  cases kind <;>
    simp only [request,Job.trial,NarrowBulkParityTemplateCm.request,CompactSourceTemplateCm.request,
      CompactSourceTemplateCm.params,CompactSourceTemplateCm.strip,BitYSource.Rank.Request.sized,
      BitYPublic.Floor.Strip.size,limit,NarrowFieldPacketWidthCm.packetRoom,room,Window.width,
      Bool.false_eq_true,ite_true,ite_false,Bool.toNat,Bool.cond_true,Bool.cond_false] <;> omega

theorem ready (j : Job) (kind : Kind) (positive : 0<j.field.window.prime) :
    Trial.Ok entry j.context (request j kind) (limit j) := by
  have lookup : 3 ≤ limit j := by unfold limit; omega
  have call := (CompactIndexedArchivePlanCm.entry_call j.index j.field).mono lookup
  refine ⟨?_,width_request j kind positive,request_sized j kind positive,?_,?_⟩
  · cases kind <;> exact call
  · cases kind <;> simp [request,Job.trial,NarrowBulkParityTemplateCm.request,
      CompactSourceTemplateCm.request,CompactSourceTemplateCm.params]
  · cases kind <;> simp [request,Job.trial,NarrowBulkParityTemplateCm.request,
      CompactSourceTemplateCm.request,CompactSourceTemplateCm.params]

def groupJob (j : Job) (kind : Kind) : NarrowGroupFramesCm.Job j.field.N :=
  ⟨j.context,request j kind⟩

theorem emitted (j : Job) (kind : Kind) :
    NarrowGroupFramesCm.template (groupJob j kind)=j.request kind :=
  NarrowGroupedStripCm.encoded j kind

theorem ready_onField (j : Job) (kind : Kind) (positive : 0<j.field.window.prime) :
    Trial.Ok entry ((num j.index).pair j.field.code) (groupJob j kind).request (limit j) :=
  ready j kind positive

def member (j : Job) (kind : Kind) (g : NarrowAddressRunsCm.Group j.field.N)
    (positive : 0<j.field.window.prime) (share : Shares kind g.head (groupJob j kind)) :
    Field entry g.head.request :=
  NarrowGroupedStripCarriersCm.onField kind g (groupJob j kind) j.index (limit j) j.field.code share
    (ready_onField j kind positive)

theorem member_template (j : Job) (kind : Kind) (g : NarrowAddressRunsCm.Group j.field.N)
    (positive : 0<j.field.window.prime) (share : Shares kind g.head (groupJob j kind)) :
    (member j kind g positive share).template=j.request kind :=
  (NarrowGroupedStripCarriersCm.field_packet kind g (groupJob j kind) j.index (limit j) j.field.code
    share (ready j kind positive) rfl).trans (emitted j kind)

theorem limit_rate {X : ℕ → Type} (job : ∀ N,X N→Job)
    (numeric : Rate 0 (fun N x=>room (job N x).field))
    (index : Rate 0 (fun N x=>(job N x).index.size))
    (closure : Rate 0 (fun N x=>width (job N x).field.code))
    (degree : Rate 0 (fun N x=>(job N x).field.n))
    (coefficientWidth : Rate 0 (fun N x=>(job N x).coefficientWidth))
    (work : Rate 0 (fun N x=>(job N x).coefficientWork)) :
    Rate 0 (fun N x=>limit (job N x)) :=
  (((((Rate.c 200).left (((numeric.add index).add closure).add (Rate.c 1))).add degree).add coefficientWidth).add work).add
    (Rate.c 30)

end NarrowGroupedTrialRoomCm

#print axioms NarrowGroupedTrialRoomCm.ready
#print axioms NarrowGroupedTrialRoomCm.member_template
#print axioms NarrowGroupedTrialRoomCm.limit_rate
