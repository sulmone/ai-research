/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowFieldPacketRequestsCm
public import NarrowGroupedPassCm

public section

/-! Read an emitted field request tape and preserve the other two. -/
noncomputable section
namespace NarrowPacketGroupedPassCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open NarrowFieldPacketRequestsCm (Kind Job requestAt)
open NarrowAddressRunsCm (Group Valid joined)
open NarrowGroupFramesCm (template last)
open NarrowGroupQueueCm (Trace)

set_option maxRecDepth 35000
set_option maxHeartbeats 5800000
set_option synthInstance.maxSize 150000

abbrev Pack := NarrowFieldPacketRequestsCm.Tape
abbrev Pass := NarrowGroupedPassCm.Tape
abbrev Tape := Pack ⊕ Pass
local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (p : Store Pack Cell) (s : Store Pass Cell) : Store Tape Cell := Sum.elim p s
@[expose] def drain (p : Store Pack Cell) (k : Kind) : Store Pack Cell := fun i=>if i=requestAt k then [] else p i
@[expose] def entry := CompactSourceTemplateCm.entry
@[expose] def bulk : Kind → Bool
  | .source=>false
  | _=>true
@[expose] def output : Tape := .inr NarrowGroupedPassCm.output

private def pass := injection (J:=Tape) Sum.inr (fun _ _ h=>Sum.inr.inj h)
private def packets := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def load (k : Kind) := Block.move (.inl (requestAt k) : Tape)
  (.inr NarrowGroupedPassCm.input) (by nofun)

def consume (k : Kind) :=
  (load k).draw.seq (pass.drawSub (NarrowGroupedPassCm.block entry (bulk k)))

def block (k : Kind) := (packets.subcall NarrowFieldPacketRequestsCm.mountedBlock).draw.seq (consume k)

@[expose] def price {N : ℕ} (cap M : ℕ) (gs : List (Group N)) (work : ℕ) :=
  4*(batch template (joined gs)).length+7+1+NarrowGroupedPassCm.fee cap M gs work

theorem consumed {N : ℕ} (k : Kind) (p : Store Pack Cell) (prior : List Cell)
    {cap M : ℕ} {gs : List (Group N)} {out : List Cell} {w : Stream} {coins : List Bool} {work : ℕ}
    (read : p (requestAt k)=batch template (joined gs))
    (run : Valid none gs) (fit : NarrowGroupedPassCm.frameFits cap M (joined gs))
    (trace : Trace entry (bulk k) cap gs out w coins work) :
    (consume k).Exec (bank p (NarrowGroupedPassCm.start [] cap prior))
      (bank (drain p k) (NarrowGroupedPassCm.finished (last none (joined gs)) cap (out++prior)))
      coins (price cap M gs work) ∧ Draw.Covers w 0 coins := by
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
  obtain ⟨ran,fair⟩ := NarrowGroupedPassCm.reached prior run fit trace
  have went := pass.drawRun ran (m:=ready) (s:=done) (fun _=>rfl) (fun _=>rfl) (by
    rintro (_|i) off
    · rfl
    · cases (off.symm.trans (pass.forward i (.inr i) rfl)))
  exact ⟨by simpa only [consume,List.nil_append,price,src,Nat.add_assoc] using moved.draw.seq went,fair⟩

theorem reached {N : ℕ} (k : Kind) (js : List Job) (prior : List Cell)
    {cap M : ℕ} {gs : List (Group N)} {out : List Cell} {w : Stream} {coins : List Bool} {work : ℕ}
    (frames : batch id (js.map (fun j=>j.request k))=batch template (joined gs))
    (run : Valid none gs) (fit : NarrowGroupedPassCm.frameFits cap M (joined gs))
    (trace : Trace entry (bulk k) cap gs out w coins work) :
    let p := NarrowFieldPacketRequestsCm.finished js
    (block k).Exec (bank (NarrowFieldPacketRequestsCm.unopened js) (NarrowGroupedPassCm.start [] cap prior))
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
  obtain ⟨ran,fair⟩ := consumed k p prior read run fit trace
  exact ⟨by simpa only [block,List.nil_append] using split.draw.seq ran,fair⟩

end NarrowPacketGroupedPassCm

#print axioms NarrowPacketGroupedPassCm.reached
