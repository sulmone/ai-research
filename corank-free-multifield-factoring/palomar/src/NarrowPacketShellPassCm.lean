/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowPacketGroupedPassCm
public import NarrowArchiveShellMountCm

public section

/-! The physical sampler's short algebraic replies feed the shell reader. -/
noncomputable section
namespace NarrowPacketShellPassCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open NarrowFieldPacketRequestsCm (Kind)
open NarrowArchiveShellMountCm (start endState)
open NarrowShellRequestFramesCm (raw visits kept bounds)

set_option maxRecDepth 35000
set_option maxHeartbeats 5800000
set_option synthInstance.maxSize 150000

abbrev Pass := NarrowPacketGroupedPassCm.Tape
abbrev Shell := NarrowArchiveShellMountCm.Tape
abbrev Tape := Pass ⊕ Shell
local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (p : Store Pass Cell) (r : Store Shell Cell) : Store Tape Cell := Sum.elim p r

private def pass := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def shell := injection (J:=Tape) Sum.inr (fun _ _ h=>Sum.inr.inj h)
private def channel := Block.move (.inl NarrowPacketGroupedPassCm.output : Tape)
  (.inr NarrowArchiveShellMountCm.input) (by nofun)

def block (k : Kind) := (pass.drawSub (NarrowPacketGroupedPassCm.block k)).seq
  ((channel.seq (shell.subcall NarrowArchiveShellMountCm.block)).draw)

@[expose] def drained (p : Store Pass Cell) : Store Pass Cell :=
  fun i=>if i=NarrowPacketGroupedPassCm.output then [] else p i

@[expose] def fits (lo hi M : ℕ) (rs : List (Option BandShellRequestsCm.Request)) :=
  ∀ r∈rs, visits r≤M ∧ TreeIO.width (raw r)≤M ∧ TreeIO.width (bounds lo hi)≤M ∧
    (kept r).length≤M ∧ ∀ a∈r.toList,a.lower=lo ∧ a.upper=hi

theorem continued {k : Kind} {before after : Store Pass Cell} {u : List Bool} {n : ℕ}
    (ran : (NarrowPacketGroupedPassCm.block k).Exec before after u n)
    (lo hi M : ℕ) (rs : List (Option BandShellRequestsCm.Request))
    (data : after NarrowPacketGroupedPassCm.output=FieldArchiveDecodeCm.archive (rs.map raw))
    (fit : fits lo hi M rs) :
    (block k).Exec (bank before (start lo hi []))
      (bank (drained after) (endState lo hi (batch BandShellRequestsCm.input (rs.filterMap id)))) u
      (n+1+(4*(after NarrowPacketGroupedPassCm.output).length+7)+1+NarrowArchiveShellMountCm.price M rs) := by
  let archive := FieldArchiveDecodeCm.archive (rs.map raw)
  let saved := bank after (start lo hi [])
  let ready := bank (drained after) (start lo hi archive)
  let done := bank (drained after) (endState lo hi (batch BandShellRequestsCm.input (rs.filterMap id)))
  have a := pass.drawRun ran (m:=bank before (start lo hi [])) (s:=saved)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) off
      · cases (off.symm.trans (pass.forward i (.inl i) rfl))
      · rfl)
  have b : channel.Exec saved ready (4*archive.length+7) :=
    Block.move_exec (m:=saved) (s:=ready) (a:=archive) _ _ _ data rfl (by
      change (if NarrowPacketGroupedPassCm.output=NarrowPacketGroupedPassCm.output then []
        else after NarrowPacketGroupedPassCm.output)=[]
      rw [ite_eq_left rfl]) rfl (by
      rintro (p|(p|_)) off target
      · have same : p≠NarrowPacketGroupedPassCm.output := fun h=>off (congrArg Sum.inl h)
        change after p=(if p=NarrowPacketGroupedPassCm.output then [] else after p)
        rw [ite_eq_right same]
      · cases p <;> first | rfl | exact (target rfl).elim
      · rfl)
  have c := shell.subrun (NarrowArchiveShellMountCm.reached lo hi M rs fit)
    (m:=ready) (s:=done) (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|i) off
      · rfl
      · cases (off.symm.trans (shell.forward i (.inr i) rfl)))
  simpa only [block,List.append_nil,data,archive,Nat.add_assoc] using a.seq (b.seq c).draw

end NarrowPacketShellPassCm

#print axioms NarrowPacketShellPassCm.continued
