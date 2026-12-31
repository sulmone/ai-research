/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowHistoryCapsMountCm
public import Batteries.Tactic.OpenPrivate
import all NarrowHistoryCapsMountCm

public section

/-! The compound bulk keys and ticket numbers have a separate width. -/
noncomputable section
namespace NarrowHistoryWidthMountCm

open BitTape BitXCode BitYCost BitTape.Packing
open NarrowHistoryShellMountCm (Tape)
open NarrowHistoryCapsMountCm (Full Scratch bank headerAt)
open private project first firstPort arm located from NarrowHistoryCapsMountCm
open TreeIO (tape)

local instance : DecidableEq Tape := Classical.decEq _

set_option maxHeartbeats 3800000
set_option maxRecDepth 34000

@[expose] def width (N : ℕ) := 32*(N.size+1)

private def body := ((mulCode.app (.literal (num 32))).app (succCode.app (sizeCode.app T.arg))).mk
  (.literal (.bit false))
def program : T := .pair body .nil
@[expose] def visits (N : ℕ) := 3000*(N.size+1)

theorem counted (N : ℕ) : Call program (num N) (.pair (num (width N)) (.bit false)) (visits N) := by
  apply Call.body
  let env := TreeIO.frame body (num N) .nil
  have arg : Within .arg env (num N) 2 := .arg
  have length := BitYPre.size_apply arg
  have successor := BitYPre.succ_apply length
  have multiplied := BitYPre.mul_apply (Within.literal (y:=num 32)) successor
  have bits : (N.size+1).size≤N.size+1 := BitYPre.size_self _
  have lengthBits : N.size.size≤N.size := BitYPre.size_self _
  exact (multiplied.mk (Within.literal (y:=T.bit false))).mono (by
    unfold visits
    simp only [show (32:ℕ).size=6 by decide]
    omega)

@[expose] def numericAt : Tape := .inl NarrowHistoryBulkInputCm.numericAt
private def send := Block.move (firstPort .x) (.inl numericAt : Full) (by nofun)
private def inside := (((project.subcall NarrowBandContextWireCm.readN).seq arm).seq
  (first.subcall (TreeIO.body program))).seq send
def block := BitTape.Mod.Mount.hide inside

@[expose] def placed (m : Store Tape Cell) (N : ℕ) : Store Tape Cell :=
  fun i=>if i=numericAt then tape (num (width N)) else m i

theorem reached (m : Store Tape Cell) (N n Q r : ℕ) (seed : T)
    (read : m headerAt=tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed))
    (blank : m numericAt=[]) :
    ∃ work, block.Exec m (placed m N) work := by
  let empty := RunBandPlanCm.emptyPair
  let input := bank m (TreeIO.state (num N) false) empty
  let armed := bank m (TreeIO.state (num N) true) empty
  let encoded := bank m (TreeIO.state (num (width N)) false) empty
  let waiting := Block.fill Scratch (placed m N)
  have head := located m N n Q r seed read
  have marked : arm.Exec input armed 1 := by
    apply Order.Control.exec
    rintro (_|(p|_))
    · rfl
    · cases p <;> rfl
    · rfl
  have numeric := first.subrun (TreeIO.one (counted N)) (m:=armed) (s:=encoded)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(p|_)) off
      · rfl
      · cases (off.symm.trans (first.forward p (firstPort p) rfl))
      · rfl)
  let data := tape (num (width N))
  have posted : send.Exec encoded waiting (4*data.length+7) :=
    Block.move_exec (m:=encoded) (s:=waiting) (a:=data) _ _ _ rfl blank rfl (by
      change (if numericAt=numericAt then data else m numericAt)=data
      rw [ite_eq_left rfl]) (by
      rintro (p|(q|r)) off target
      · have h : p≠numericAt := fun h=>target (congrArg Sum.inl h)
        change m p=(if p=numericAt then data else m p)
        rw [ite_eq_right h]
      · cases q <;> first | rfl | exact (off rfl).elim
      · cases r <;> rfl)
  have initial : bank m empty empty=Block.fill Scratch m := by
    funext i
    rcases i with (_|(p|p))
    · rfl
    · cases p <;> rfl
    · cases p <;> rfl
  have total := ((head.seq marked).seq numeric).seq posted
  rw [initial] at total
  exact ⟨_,BitTape.Mod.Mount.hide_exec (P:=inside) total⟩

end NarrowHistoryWidthMountCm

#print axioms NarrowHistoryWidthMountCm.reached
