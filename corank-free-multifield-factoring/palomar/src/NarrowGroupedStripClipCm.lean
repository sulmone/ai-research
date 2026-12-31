/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripTranscriptCm
import all NarrowCarrierRankWalkCm

@[expose] public section

/-! A full physical census still inspects every rational rank. After
the retaining counter reaches zero, project unused accepted replies
to misses, preserving the same reached tapes, clock and coins. -/
noncomputable section
namespace NarrowGroupedStripClipCm

open BitTape BitXCode
open BitYSource.Rank (Request)
open NarrowCarrierRankWalkCm (Transcript remaining kept packet lapBound)
open NarrowGroupedStripCarriersCm (Certified)

set_option maxRecDepth 30000
set_option maxHeartbeats 4700000

def reply (cap : ℕ) (a : Option (T×T)) := if cap=0 then none else a

def clip : ℕ→List (Option (T×T))→List (Option (T×T))
  | _,[]=>[]
  | cap,a::rest=>reply cap a::clip (remaining a cap) rest

theorem reply_remaining (cap : ℕ) (a : Option (T×T)) :
    remaining (reply cap a) cap=remaining a cap := by
  cases cap <;> cases a <;> rfl

theorem reply_kept (i cap : ℕ) (a : Option (T×T)) :
    kept i (reply cap a) cap=kept i a cap := by
  cases cap <;> cases a <;> rfl

theorem reply_packet (input : T) (i fuel cap : ℕ) (a : Option (T×T)) :
    packet input i fuel cap (reply cap a)=packet input i fuel cap a := by
  unfold packet
  rw [reply_remaining,reply_kept]

theorem reply_fare (input : T) (i fuel cap work : ℕ) (a : Option (T×T)) :
    lapBound input i fuel cap work (reply cap a)=lapBound input i fuel cap work a := by
  unfold lapBound
  rw [reply_packet,reply_kept,reply_remaining]

theorem length (cap : ℕ) (xs : List (Option (T×T))) : (clip cap xs).length=xs.length := by
  induction xs generalizing cap with
  | nil => rfl
  | cons a rest ih => simp only [clip,List.length_cons,ih]

theorem count (cap : ℕ) (xs : List (Option (T×T))) :
    (clip cap xs).countP Option.isSome=min cap (xs.countP Option.isSome) := by
  induction xs generalizing cap with
  | nil => simp [clip]
  | cons a xs ih =>
    cases cap with
    | zero => cases a <;> simp [clip,reply,remaining,ih]
    | succ cap =>
      cases a with
      | none => simp [clip,reply,remaining,ih]
      | some a =>
        simp only [clip,reply,Nat.succ_ne_zero,ite_false,Option.isSome_some,remaining,ite_true,
          Nat.add_sub_cancel,List.countP_cons,ih]
        omega

theorem rational {entry req : T} {bulk : Bool} {fare i cap : ℕ}
    {answers : List (Option (T×T))} {coins : List Bool}
    (actual : Transcript entry req bulk fare i cap answers coins) :
    Transcript entry req bulk fare i cap (clip cap answers) coins := by
  induction actual with
  | done i cap => exact .done i cap
  | @step i cap work a rest first last ran paid next ih =>
    have shape : (clip (remaining a cap) rest).length=rest.length := length _ _
    refine .step (work:=work) (by simpa only [shape,reply_packet] using ran)
      (by simpa only [shape,reply_fare] using paid) ?_
    simpa only [reply_remaining] using ih

theorem typed {N : ℕ} {R : Request N} {bulk : Bool} {field i : ℕ}
    {answers : List (Option (T×T))} (actual : Certified R bulk field i answers) (cap : ℕ) :
    Certified R bulk field i (clip cap answers) := by
  induction actual generalizing cap with
  | done i => exact .done i
  | miss rest ih =>
    cases cap with
    | zero => exact .miss (ih 0)
    | succ cap => exact .miss (ih (cap+1))
  | @hit i rest rat width got next ih =>
    cases cap with
    | zero => exact .miss (ih 0)
    | succ cap => exact .hit rat width got (ih cap)

def census {N : ℕ} {entry : T} {bulk : Bool} {cap : ℕ} {g : NarrowAddressRunsCm.Group N} {w : Stream}
    {first : List Bool} (field localFare : ℕ) (answers : List (Option (T×T)))
    (physical : Transcript entry (Trial.request g.head.ctx g.head.request) bulk localFare 0 cap answers first)
    (full : answers.length=NarrowCarrierRankWalkCm.fuel g.head.request.s)
    (cover : Draw.Covers w 0 first) (reports : Certified g.head.request bulk field 0 answers) :
    NarrowGroupedStripTranscriptCm.Census entry bulk cap g w first :=
  NarrowGroupedStripTranscriptCm.Census.certified field localFare (clip cap answers)
    (rational physical) ((length cap answers).trans full) (by rw [count]; exact min_le_left _ _)
    cover (typed reports cap)

end NarrowGroupedStripClipCm

#print axioms NarrowGroupedStripClipCm.rational
#print axioms NarrowGroupedStripClipCm.census
