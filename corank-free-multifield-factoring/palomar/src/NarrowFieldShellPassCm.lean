/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOrdinalPlanMountCm
public import NarrowPacketShellPassCm

public section

/-! The live field planner directly supplies the physical grouped shell pass. -/
noncomputable section
namespace NarrowFieldShellPassCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open NarrowFieldPacketRequestsCm (Kind)

set_option maxRecDepth 36000
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 150000

abbrev Plan := NarrowOrdinalPlanMountCm.Tape
abbrev Shell := NarrowPacketShellPassCm.Tape
abbrev Tape := Plan ⊕ Shell
local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (p : Store Plan Cell) (s : Store Shell Cell) : Store Tape Cell := Sum.elim p s

private def plan := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def shell := injection (J:=Tape) Sum.inr (fun _ _ h=>Sum.inr.inj h)

@[expose] def packetAt : Shell := .inl (.inl NarrowFieldPacketRequestsCm.pendingAt)
@[expose] def output : Tape := .inr (.inr NarrowArchiveShellMountCm.output)
private def move := Block.move (.inl NarrowOrdinalPlanMountCm.resultAt : Tape) (.inr packetAt) (by nofun)

def block (k : Kind) := ((plan.subcall NarrowOrdinalPlanMountCm.block).seq move).draw.seq
  (shell.drawSub (NarrowPacketShellPassCm.block k))

@[expose] def put (s : Store Shell Cell) (bs : List Cell) : Store Shell Cell := fun p=>if p=packetAt then bs else s p
@[expose] def drained (p : Store Plan Cell) : Store Plan Cell :=
  fun i=>if i=NarrowOrdinalPlanMountCm.resultAt then [] else p i

theorem mounted {k : Kind} {first planned : Store Plan Cell} {blank done : Store Shell Cell}
    {work fee : ℕ} {u : List Bool} {bs : List Cell}
    (planner : NarrowOrdinalPlanMountCm.block.Exec first planned work)
    (records : planned NarrowOrdinalPlanMountCm.resultAt=bs) (vacant : blank packetAt=[])
    (search : (NarrowPacketShellPassCm.block k).Exec (put blank bs) done u fee) :
    (block k).Exec (bank first blank) (bank (drained planned) done) u (work+1+(4*bs.length+7)+1+fee) := by
  let saved := bank planned blank
  let ready := bank (drained planned) (put blank bs)
  have a := plan.subrun planner (m:=bank first blank) (s:=saved) (fun _=>rfl) (fun _=>rfl) (by
    rintro (i|_) off
    · cases (off.symm.trans (plan.forward i (.inl i) rfl))
    · rfl)
  let src : Tape := .inl NarrowOrdinalPlanMountCm.resultAt
  let dst : Tape := .inr packetAt
  have wrote : ready dst=bs := by
    change (if packetAt=packetAt then bs else blank packetAt)=bs
    rw [ite_eq_left rfl]
  have cleared : ready src=[] := by
    change (if NarrowOrdinalPlanMountCm.resultAt=NarrowOrdinalPlanMountCm.resultAt then []
      else planned NarrowOrdinalPlanMountCm.resultAt)=[]
    rw [ite_eq_left rfl]
  have same (i : Tape) (a : i≠src) (b : i≠dst) : saved i=ready i := by
    rcases i with i|i
    · have off : i≠NarrowOrdinalPlanMountCm.resultAt := fun h=>a (congrArg Sum.inl h)
      change planned i=(if i=NarrowOrdinalPlanMountCm.resultAt then [] else planned i)
      rw [ite_eq_right off]
    · have off : i≠packetAt := fun h=>b (congrArg Sum.inr h)
      change blank i=(if i=packetAt then bs else blank i)
      rw [ite_eq_right off]
  have b : move.Exec saved ready (4*bs.length+7) :=
    Block.move_exec (m:=saved) (s:=ready) (a:=bs) src dst (by nofun) records vacant cleared wrote same
  have c := shell.drawRun search (m:=ready) (s:=bank (drained planned) done) (fun _=>rfl) (fun _=>rfl) (by
    rintro (_|i) off
    · rfl
    · cases (off.symm.trans (shell.forward i (.inr i) rfl)))
  simpa only [block,List.nil_append,Nat.add_assoc] using (a.seq b).draw.seq c

end NarrowFieldShellPassCm

#print axioms NarrowFieldShellPassCm.mounted
