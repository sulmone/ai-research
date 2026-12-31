/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupQueueCm

public section

/-! Turn the actual chronological field-request tape into address runs,
then consume those runs with one paid rational census per address. -/
noncomputable section
namespace NarrowGroupedPassCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open NarrowAddressRunsCm (Group Valid joined requests)
open NarrowGroupFramesCm (template context last)
open NarrowGroupQueueCm (Trace)

set_option maxRecDepth 35000
set_option maxHeartbeats 5400000
set_option synthInstance.maxSize 130000

abbrev Tape := Walk.Port ⊕ NarrowGroupQueueCm.Tape
local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (walk : Store Walk.Port Cell) (paid : Store NarrowGroupQueueCm.Tape Cell) : Store Tape Cell :=
  Sum.elim walk paid

@[expose] def input : Tape := .inl .src
@[expose] def output : Tape := .inr NarrowGroupQueueCm.output

@[expose] def start (source : List Cell) (cap : ℕ) (prior : List Cell) :=
  bank (Walk.place source (context none cap) []) (NarrowGroupQueueCm.start [] prior)

@[expose] def finished (tail : Option NarrowAddressRequestCm.Address) (cap : ℕ) (out : List Cell) :=
  bank (Walk.place [] (context tail cap) []) (NarrowGroupQueueCm.start [] out)

private def frameLink := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def queueLink := injection (J:=Tape) Sum.inr (fun _ _ h=>Sum.inr.inj h)
private def transfer := Block.move input (.inr NarrowGroupQueueCm.more) (by nofun)

def block (entry : T) (bulk : Bool) :=
  ((frameLink.subcall NarrowGroupFramesCm.block).seq transfer).draw.seq
    (queueLink.drawSub (NarrowGroupQueueCm.block entry bulk))

@[expose] def frameFits {N : ℕ} (cap M : ℕ) (jobs : List (NarrowGroupFramesCm.Job N)) :=
  ∀ j∈jobs,∀ old,NarrowGroupFramesCm.visits cap j≤M ∧ TreeIO.width (template j)≤M ∧
    TreeIO.width (context old cap)≤M ∧ TreeIO.width (context (some (NarrowAddressRequestCm.address j.request)) cap)≤M ∧
    (NarrowGroupFramesCm.emitted old cap j).length≤M

@[expose] def fee {N : ℕ} (cap M : ℕ) (gs : List (Group N)) (work : ℕ) :=
  Walk.price NarrowGroupFramesCm.program M (joined gs).length+1+4*(requests cap gs).length+7+1+(work+1)

theorem reached {N : ℕ} {entry : T} {bulk : Bool} {cap M : ℕ} {gs : List (Group N)}
    {out : List Cell} {w : Stream} {coins : List Bool} {work : ℕ} (prior : List Cell)
    (run : Valid none gs) (fit : frameFits cap M (joined gs))
    (trace : Trace entry bulk cap gs out w coins work) :
    (block entry bulk).Exec (start (batch template (joined gs)) cap prior)
      (finished (last none (joined gs)) cap (out++prior)) coins (fee cap M gs work) ∧ Draw.Covers w 0 coins := by
  let jobs := joined gs
  let ctx := context (last none jobs) cap
  let pending := requests cap gs
  let before := start (batch template jobs) cap prior
  let framed := bank (Walk.place pending ctx []) (NarrowGroupQueueCm.start [] prior)
  let ready := bank (Walk.place [] ctx []) (NarrowGroupQueueCm.start pending prior)
  let done := finished (last none jobs) cap (out++prior)
  have raw := NarrowGroupFramesCm.reached cap M jobs fit none
  rw [NarrowAddressRunsCm.exact_stream cap run] at raw
  have a := frameLink.subrun raw (m:=before) (s:=framed) (fun _=>rfl) (fun _=>rfl) (by
    rintro (i|_) off
    · cases (off.symm.trans (frameLink.forward i (.inl i) rfl))
    · rfl)
  have b : transfer.Exec framed ready (4*pending.length+7) :=
    Block.move_exec input (.inr NarrowGroupQueueCm.more) (by nofun) rfl rfl rfl rfl (by
      rintro (i|(i|q)) off target
      · cases i <;> first | rfl | exact (off rfl).elim
      · cases i <;> first | rfl | exact (target rfl).elim
      · rfl)
  obtain ⟨paid,covered⟩ := NarrowGroupQueueCm.reached prior trace
  have c := queueLink.drawRun paid (m:=ready) (s:=done) (fun _=>rfl) (fun _=>rfl) (by
    rintro (_|i) off
    · rfl
    · cases (off.symm.trans (queueLink.forward i (.inr i) rfl)))
  exact ⟨by simpa only [block,List.nil_append,fee,jobs,pending,Nat.add_assoc] using
    (a.seq b).draw.seq c,covered⟩

end NarrowGroupedPassCm

#print axioms NarrowGroupedPassCm.reached
