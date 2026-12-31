/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripQueueCm
public import NarrowChronologicalGroupFramesCm
public import NarrowPacketGroupedPassCm
public import Batteries.Tactic.OpenPrivate
import all NarrowPacketGroupedPassCm
import all NarrowGroupedPassCm

@[expose] public section

/-! Mount the chronological frame writer and the exact capped census in
the original grouped and packet controllers. -/
noncomputable section
namespace NarrowChronologicalGroupMountCm

open BitTape BitXCode BitTape.Packing
open NarrowAddressRunsCm (Group Valid joined requests)
open NarrowChronologicalGroupFramesCm (Fits)
open NarrowGroupFramesCm (template context last)
open NarrowGroupedPassCm (bank start finished fee)
open private frameLink queueLink transfer from NarrowGroupedPassCm

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 7300000
set_option synthInstance.maxSize 155000

theorem grouped {N : ℕ} {entry : T} {bulk : Bool} {cap M : ℕ} {gs : List (Group N)}
    {out : List Cell} {w : Stream} {coins : List Bool} {work : ℕ} (prior : List Cell)
    (run : Valid none gs) (fit : Fits cap M (joined gs)) (initial : TreeIO.width (context none cap) ≤ M)
    (trace : NarrowGroupedStripQueueCm.Trace entry bulk cap gs out w coins work) :
    (NarrowGroupedPassCm.block entry bulk).Exec (start (batch template (joined gs)) cap prior)
      (finished (last none (joined gs)) cap (out++prior)) coins (fee cap M gs work) ∧ Draw.Covers w 0 coins := by
  let : DecidableEq NarrowGroupedPassCm.Tape := Classical.decEq _
  let jobs := joined gs
  let ctx := context (last none jobs) cap
  let pending := requests cap gs
  let before := start (batch template jobs) cap prior
  let framed := bank (Walk.place pending ctx []) (NarrowGroupQueueCm.start [] prior)
  let ready := bank (Walk.place [] ctx []) (NarrowGroupQueueCm.start pending prior)
  let done := finished (last none jobs) cap (out++prior)
  have raw := NarrowChronologicalGroupFramesCm.reached cap M jobs none initial fit
  rw [NarrowAddressRunsCm.exact_stream cap run] at raw
  have a := frameLink.subrun raw (m:=before) (s:=framed) (fun _=>rfl) (fun _=>rfl) (by
    rintro (i|_) off
    · cases (off.symm.trans (frameLink.forward i (.inl i) rfl))
    · rfl)
  have b : transfer.Exec framed ready (4*pending.length+7) :=
    Block.move_exec NarrowGroupedPassCm.input (.inr NarrowGroupQueueCm.more) (by nofun) rfl rfl rfl rfl (by
      rintro (i|(i|q)) off target
      · cases i <;> first | rfl | exact (off rfl).elim
      · cases i <;> first | rfl | exact (target rfl).elim
      · rfl)
  obtain ⟨paid,covered⟩ := NarrowGroupedStripQueueCm.reached prior trace
  have c := queueLink.drawRun paid (m:=ready) (s:=done) (fun _=>rfl) (fun _=>rfl) (by
    rintro (_|i) off
    · rfl
    · cases (off.symm.trans (queueLink.forward i (.inr i) rfl)))
  exact ⟨by simpa only [NarrowGroupedPassCm.block,List.nil_append,fee,jobs,pending,Nat.add_assoc] using
    (a.seq b).draw.seq c,covered⟩

end NarrowChronologicalGroupMountCm

namespace NarrowChronologicalPacketMountCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open NarrowAddressRunsCm (Group Valid joined)
open NarrowChronologicalGroupFramesCm (Fits)
open NarrowGroupFramesCm (template context last)
open NarrowFieldPacketRequestsCm (Job Kind requestAt)
open NarrowPacketGroupedPassCm (Tape Pack bank drain entry bulk consume price)
open private pass packets load from NarrowPacketGroupedPassCm

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 7300000
set_option synthInstance.maxSize 155000

private theorem transport {N : ℕ} (k : Kind) (p : Store Pack Cell) (prior : List Cell)
    {cap M : ℕ} {gs : List (Group N)} {out : List Cell} {coins : List Bool} {work : ℕ}
    (read : p (requestAt k)=batch template (joined gs))
    (ran : (NarrowGroupedPassCm.block entry (bulk k)).Exec
      (NarrowGroupedPassCm.start (batch template (joined gs)) cap prior)
      (NarrowGroupedPassCm.finished (last none (joined gs)) cap (out++prior))
      coins (NarrowGroupedPassCm.fee cap M gs work)) :
    (consume k).Exec (bank p (NarrowGroupedPassCm.start [] cap prior))
      (bank (drain p k) (NarrowGroupedPassCm.finished (last none (joined gs)) cap (out++prior)))
      coins (price cap M gs work) := by
  let : DecidableEq NarrowPacketGroupedPassCm.Tape := Classical.decEq _
  let src := batch template (joined gs)
  let before := bank p (NarrowGroupedPassCm.start [] cap prior)
  let ready := bank (drain p k) (NarrowGroupedPassCm.start src cap prior)
  let done := bank (drain p k) (NarrowGroupedPassCm.finished (last none (joined gs)) cap (out++prior))
  let srcAt : Tape := .inl (requestAt k)
  let dstAt : Tape := .inr NarrowGroupedPassCm.input
  have free : before dstAt=[] := rfl
  have installed : ready dstAt=src := rfl
  have erased : ready srcAt=[] := by
    change (if requestAt k=requestAt k then [] else p (requestAt k))=[]
    rw [ite_eq_left rfl]
  have untouched (i : Tape) (off : i≠srcAt) (target : i≠dstAt) : before i=ready i := by
    rcases i with (i|(p|q))
    · have h : i≠requestAt k := fun h=>off (congrArg Sum.inl h)
      change p i=(if i=requestAt k then [] else p i)
      rw [ite_eq_right h]
    · cases p <;> first | rfl | exact (target rfl).elim
    · rfl
  have moved : (load k).Exec before ready (4*src.length+7) :=
    Block.move_exec (m:=before) (s:=ready) (a:=src) srcAt dstAt (by nofun)
      read free erased installed untouched
  have went := pass.drawRun ran (m:=ready) (s:=done) (fun _=>rfl) (fun _=>rfl) (by
    rintro (_|i) off
    · rfl
    · cases (off.symm.trans (pass.forward i (.inr i) rfl)))
  simpa only [consume,List.nil_append,NarrowPacketGroupedPassCm.price,src,Nat.add_assoc] using moved.draw.seq went

theorem consumed {N : ℕ} (k : Kind) (p : Store Pack Cell) (prior : List Cell)
    {cap M : ℕ} {gs : List (Group N)} {out : List Cell} {w : Stream} {coins : List Bool} {work : ℕ}
    (read : p (requestAt k)=batch template (joined gs))
    (run : Valid none gs) (fit : Fits cap M (joined gs))
    (initial : TreeIO.width (context none cap) ≤ M)
    (trace : NarrowGroupedStripQueueCm.Trace entry (bulk k) cap gs out w coins work) :
    (consume k).Exec (bank p (NarrowGroupedPassCm.start [] cap prior))
      (bank (drain p k) (NarrowGroupedPassCm.finished (last none (joined gs)) cap (out++prior)))
      coins (price cap M gs work) ∧ Draw.Covers w 0 coins := by
  obtain ⟨ran,fair⟩ := NarrowChronologicalGroupMountCm.grouped prior run fit initial trace
  exact ⟨transport k p prior read ran,fair⟩

theorem reached {N : ℕ} (k : Kind) (js : List Job) (prior : List Cell)
    {cap M : ℕ} {gs : List (Group N)} {out : List Cell} {w : Stream} {coins : List Bool} {work : ℕ}
    (frames : batch id (js.map (fun j=>j.request k))=batch template (joined gs))
    (run : Valid none gs) (fit : Fits cap M (joined gs))
    (initial : TreeIO.width (context none cap) ≤ M)
    (trace : NarrowGroupedStripQueueCm.Trace entry (bulk k) cap gs out w coins work) :
    let p := NarrowFieldPacketRequestsCm.finished js
    (NarrowPacketGroupedPassCm.block k).Exec (bank (NarrowFieldPacketRequestsCm.unopened js) (NarrowGroupedPassCm.start [] cap prior))
      (bank (drain p k) (NarrowGroupedPassCm.finished (last none (joined gs)) cap (out++prior)))
      coins (NarrowFieldPacketRequestsCm.price js+6+1+price cap M gs work) ∧ Draw.Covers w 0 coins := by
  intro p
  have split := packets.subrun (NarrowFieldPacketRequestsCm.mounted js)
    (m:=bank (NarrowFieldPacketRequestsCm.unopened js) (NarrowGroupedPassCm.start [] cap prior))
    (s:=bank p (NarrowGroupedPassCm.start [] cap prior)) (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) off
      · cases (off.symm.trans (packets.forward i (.inl i) rfl))
      · rfl)
  have read := (NarrowFieldPacketRequestsCm.finished_requests js k).trans frames
  obtain ⟨ran,fair⟩ := consumed k p prior read run fit initial trace
  exact ⟨by simpa only [NarrowPacketGroupedPassCm.block,List.nil_append] using split.draw.seq ran,fair⟩

end NarrowChronologicalPacketMountCm

#print axioms NarrowChronologicalGroupMountCm.grouped
#print axioms NarrowChronologicalPacketMountCm.reached
