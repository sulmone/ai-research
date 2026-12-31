/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowActualCensusChargesCm
public import NarrowGroupedStripCleanupCm
public import Batteries.Tactic.OpenPrivate
public import NarrowGroupQueueCm

@[expose] public section

/-! Preserve the exact rational and algebraic charge of each physically
reentered address group. Keep the actual retained census and screen trace
with the bill so the two numerical caps apply to the same rows. -/
noncomputable section
namespace NarrowReachedGroupBillsCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open NarrowAddressRunsCm (Group)
open NarrowCarrierRankWalkCm (fuel rawBudget)
open NarrowCensusFieldMountCm (entries)
open NarrowGroupQueueCm (workStore preserve)
open BitYSource.Rank (Request)

set_option autoImplicit false
set_option maxRecDepth 34500
set_option maxHeartbeats 6300000

def opening {N : ℕ} (ctx : T) (R : Request N) (cap : ℕ) (fields : List T) (clearCap : ℕ) :=
  NarrowGroupSliceCm.cost (NarrowCensusStartCm.input ctx R cap) fields+1+
    (4*(tape (NarrowCensusStartCm.input ctx R cap)).length+7)+1+
    (4*(batch id fields).length+7)+1+1+1+
    NarrowPaidGroupCm.fare ctx R cap 0 0+1+clearCap+1+2

theorem group_fee {N : ℕ} (ctx : T) (R : Request N) (cap localFare : ℕ) (fields : List T) (fieldWork clearCap : ℕ) :
    NarrowGroupQueueCm.fee ctx R cap localFare fields fieldWork clearCap+2 =
      opening ctx R cap fields clearCap+fuel R.s*(localFare+2)+fieldWork := by
  unfold NarrowGroupQueueCm.fee opening NarrowPaidGroupCm.fare
  omega

structure Bill {N : ℕ} (entry : T) (bulk : Bool) (cap : ℕ) where
  group : Group N
  localFare : ℕ
  work : ℕ
  clearCap : ℕ
  answers : List (Option (T×T))
  read : List (List T)
  fair : Stream
  first : List Bool
  last : List Bool
  rational : NarrowCarrierRankWalkCm.Transcript entry (Trial.request group.head.ctx group.head.request)
    bulk localFare 0 cap answers first
  fuelFits : answers.length=fuel group.head.request.s
  retained : answers.countP Option.isSome ≤ cap
  screen : NarrowCensusFieldsCm.Trace (ReachedBandCarrierScreenCm.block entry)
    (entries 0 answers) group.raw read (Fair.drop first.length fair) last work

variable {N : ℕ} {entry : T} {bulk : Bool} {cap : ℕ}

def Bill.raw (p : @Bill N entry bulk cap) := fuel p.group.head.request.s*(p.localFare+2)
def Bill.algebraic (p : @Bill N entry bulk cap) := p.work
def Bill.control (p : @Bill N entry bulk cap) := opening p.group.head.ctx p.group.head.request cap p.group.raw p.clearCap
def Bill.price (p : @Bill N entry bulk cap) := p.control+p.raw+p.algebraic

theorem raw_le (p : @Bill N entry bulk cap) :
    p.raw ≤ rawBudget p.group.head.request.s.V p.group.head.request.s.q*(p.localFare+2) :=
  Nat.mul_le_mul_right _ (min_le_right _ _)

theorem algebraic_le (p : @Bill N entry bulk cap) (widthBound fieldBound perCarrier : ℕ)
    (width : ∀ x∈entries 0 p.answers,TreeIO.width x ≤ widthBound)
    (localPaid : NarrowActualCensusChargesCm.FieldsPaid (ReachedBandCarrierScreenCm.block entry)
      (entries 0 p.answers) fieldBound perCarrier p.screen) :
    p.algebraic ≤ p.group.raw.length*NarrowActualCensusChargesCm.perField cap widthBound fieldBound perCarrier :=
  NarrowActualCensusChargesCm.capped_fields p.retained width localPaid

theorem bills {gs : List (Group N)} {out : List Cell} {w : Stream} {coins : List Bool} {work : ℕ}
    (trace : NarrowGroupedStripQueueCm.Trace entry bulk cap gs out w coins work) :
    ∃ actual : List (@Bill N entry bulk cap),actual.map Bill.group=gs ∧ work=(actual.map Bill.price).sum := by
  induction trace with
  | done => exact ⟨[],rfl,rfl⟩
  | @next g gs localFare work clearCap answers read out first last later w remaining
      rational length fit covered screen cleanup tail ih =>
    obtain ⟨actual,ordered,h⟩ := ih
    let head : @Bill N entry bulk cap := ⟨g,localFare,work,clearCap,answers,read,w,first,last,rational,length,fit,screen⟩
    refine ⟨head::actual,by simp only [List.map_cons,ordered,head],?_⟩
    simp only [List.map_cons,List.sum_cons,←h]
    exact congrArg (·+remaining) (group_fee g.head.ctx g.head.request cap localFare g.raw work clearCap)


theorem archive_width (xs : List T) (B : ℕ) (fits : ∀ x∈xs,TreeIO.width x ≤ B) :
    (FieldArchiveDecodeCm.archive xs).length ≤ xs.length*B := by
  induction xs with
  | nil => simp [FieldArchiveDecodeCm.archive]
  | cons x rest ih =>
    have first := fits x List.mem_cons_self
    have later := ih (fun a h=>fits a (List.mem_cons_of_mem _ h))
    simp only [FieldArchiveDecodeCm.archive,List.flatMap_cons,List.length_append,TreeIO.tape_len,
      List.length_cons,Nat.succ_mul] at later ⊢
    omega

theorem canonical_cleanup (p : @Bill N entry bulk cap) (tail : List (Group N)) (widthBound headerBound : ℕ)
    (headerWidth : TreeIO.width (NarrowCarrierRankWalkCm.header (Trial.request p.group.head.ctx p.group.head.request)
      (fuel p.group.head.request.s) 0 (NarrowGroupedStripSpentCm.spare cap p.answers)) ≤ headerBound)
    (widths : ∀ x∈entries 0 p.answers,TreeIO.width x ≤ widthBound) :
    NarrowGroupedStripTranscriptCm.clearCap p.group cap p.answers p.read (NarrowAddressRunsCm.requests cap tail)≤
      headerBound+cap*widthBound := by
  apply (NarrowGroupedStripCleanupCm.cap p.group cap p.answers p.read _).trans
  unfold NarrowGroupedStripCleanupCm.envelope
  have length : (entries 0 p.answers).length ≤ cap := (NarrowActualCensusChargesCm.entries_count 0 p.answers).trans_le p.retained
  exact Nat.add_le_add headerWidth ((archive_width _ _ widths).trans (Nat.mul_le_mul_right _ length))

theorem field_count (actual : List (@Bill N entry bulk cap)) :
    (actual.map fun p=>p.group.raw.length).sum=(NarrowAddressRunsCm.joined (actual.map Bill.group)).length := by
  induction actual with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons,List.sum_cons,NarrowAddressRunsCm.joined,List.flatMap_cons,List.length_append] at ih ⊢
    rw [ih]
    have head : p.group.raw.length=p.group.jobs.length := List.length_map _
    rw [head]

theorem sum_algebraic (actual : List (@Bill N entry bulk cap)) (widthBound fieldBound perCarrier : ℕ)
    (widths : ∀ p∈actual,∀ x∈entries 0 p.answers,TreeIO.width x ≤ widthBound)
    (paid : ∀ p∈actual,NarrowActualCensusChargesCm.FieldsPaid (ReachedBandCarrierScreenCm.block entry)
      (entries 0 p.answers) fieldBound perCarrier p.screen) :
    (actual.map Bill.algebraic).sum≤(NarrowAddressRunsCm.joined (actual.map Bill.group)).length*
      NarrowActualCensusChargesCm.perField cap widthBound fieldBound perCarrier := by
  rw [←field_count]
  induction actual with
  | nil => simp
  | cons p rest ih =>
    have first := algebraic_le p widthBound fieldBound perCarrier (widths p List.mem_cons_self) (paid p List.mem_cons_self)
    have later := ih (fun x hx=>widths x (List.mem_cons_of_mem _ hx)) (fun x hx=>paid x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add first later

end NarrowReachedGroupBillsCm

#print axioms NarrowReachedGroupBillsCm.bills
#print axioms NarrowReachedGroupBillsCm.raw_le
#print axioms NarrowReachedGroupBillsCm.algebraic_le
#print axioms NarrowReachedGroupBillsCm.canonical_cleanup
#print axioms NarrowReachedGroupBillsCm.sum_algebraic
