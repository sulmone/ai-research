/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalCRTResidentContextsCm
public import CofinalPostNarrowArchiveCm
public import ResidentTreeProjectionCm
import all CofinalPostNarrowRecipeSlotsCm
import all CofinalCRTResidentContextsCm

public section

/-! Split one reached mixed family packet into the actual native
recipe, rational evaluator, and mixed parity input registers. -/
noncomputable section
namespace CofinalCRTContextMountCm

open BitTape BitXCode
open TreeIO (tape)
open ExpandedRadixRecoveryCm (injection)
open CofinalPostNarrowArchiveCm (Joined)
open CofinalCRTResidentContextsCm (rationalHeader)
open CofinalPostNarrowRecipeSlotsCm (recipeContext)

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 8600000
set_option synthInstance.maxSize 167000

abbrev Tape := Joined ⊕ Unit
abbrev Full := Tape ⊕ Pair.Port
local instance : DecidableEq Joined := Classical.decEq _
local instance : DecidableEq Full := Classical.decEq _

@[expose] def recipe : Joined := .inl recipeContext
@[expose] def rational : Joined := .inl rationalHeader
@[expose] def counts : Joined := .inr (.inr .counts)

@[expose] def bank (m : Store Joined Cell) (packet : List Cell) : Store Tape Cell := Sum.elim m (fun _=>packet)

@[expose] def write (m : Store Joined Cell) (p : Joined) (v : List Cell) : Store Joined Cell :=
  fun i=>if i=p then v else m i

private def port (p : Joined) : ResidentTreeProjectionCm.Tape→Full
  | .inl i=>.inr i
  | .inr false=>.inl (.inr ())
  | .inr true=>.inl (.inl p)
private def link (p : Joined) := injection (port p) (by
  rintro (i|i) (j|j) h
  · cases h; rfl
  · cases j <;> cases h
  · cases i <;> cases h
  · cases i <;> cases j <;> cases h <;> rfl)

private def project (p : Joined) (path : List Bool) := (link p).subcall (ResidentTreeProjectionCm.block path)
private def push := Order.Control.one (fun (_ : View Full Cell) i=>
  if i=(.inl (.inl rational) : Full) then .push (.bit false) else .stay)
private def inside := (((project recipe [false,false]).seq (project rational [false,true])).seq
  (project counts [true,false])).seq push

def block : Block Tape := BitTape.Mod.Mount.hide inside

private theorem projected (m : Store Joined Cell) (dst : Joined) (path : List Bool) (packet : T)
    (empty : m dst=[]) :
    (project dst path).Exec (Block.fill Pair.Port (bank m (tape packet)))
      (Block.fill Pair.Port (bank (write m dst (tape (RunBandPlanCm.follow path packet))) (tape packet)))
      (ResidentTreeProjectionCm.fee path packet) := by
  apply (link dst).subrun (ResidentTreeProjectionCm.run path packet)
  · rintro (q|b)
    · cases q <;> rfl
    · cases b
      · rfl
      · exact empty.symm
  · rintro (q|b)
    · cases q <;> rfl
    · cases b
      · rfl
      · exact (ite_eq_left rfl).symm
  · rintro ((i|_)|_) off
    · have apart : i≠dst := by
        intro eq
        subst i
        cases (off.symm.trans ((link dst).forward (.inr true) (.inl (.inl dst)) rfl))
      exact (ite_eq_right apart).symm
    · rfl
    · rfl

@[expose] def installed (m : Store Joined Cell) (packet : T) : Store Joined Cell :=
  write (write (write m recipe (tape packet.left.left)) counts (tape packet.right.left)) rational
    (.bit false::tape packet.left.right)

theorem reached (m : Store Joined Cell) (packet : T)
    (recipeFree : m recipe=[]) (rationalFree : m rational=[]) (countsFree : m counts=[]) :
    ∃ work,block.Exec (bank m (tape packet)) (bank (installed m packet) (tape packet)) work := by
  let a := write m recipe (tape packet.left.left)
  let b := write a rational (tape packet.left.right)
  let c := write b counts (tape packet.right.left)
  have first := projected m recipe [false,false] packet recipeFree
  have second := projected a rational [false,true] packet
    ((show a rational=m rational from ite_eq_right (by nofun)).trans rationalFree)
  have third := projected b counts [true,false] packet
    ((show b counts=a counts from ite_eq_right (by nofun)).trans
      ((show a counts=m counts from ite_eq_right (by nofun)).trans countsFree))
  have endRun : push.Exec (Block.fill Pair.Port (bank c (tape packet)))
      (Block.fill Pair.Port (bank (installed m packet) (tape packet))) 1 := by
    apply Order.Control.exec
    rintro ((p|u)|q)
    · by_cases same : p=rational
      · subst p
        have rcount : rational≠counts := by nofun
        have rrec : rational≠recipe := by nofun
        simp [push, bank, c, b, a, installed, write, Block.fill, Cmd.act, rcount, rrec]
      · by_cases hit : p=counts
        · subst p
          have crat : counts≠rational := by nofun
          have crec : counts≠recipe := by nofun
          simp [push, bank, c, b, a, installed, write, Block.fill, Cmd.act, crat, crec]
        · by_cases recp : p=recipe
          · subst p
            have rrat : recipe≠rational := by nofun
            have rcnt : recipe≠counts := by nofun
            simp [push, bank, c, b, a, installed, write, Block.fill, Cmd.act, rrat, rcnt]
          · simp [push, bank, c, b, a, installed, write, Block.fill, Cmd.act, same, hit, recp]
    · cases u; simp [push, bank, Block.fill, Cmd.act]
    · cases q <;> simp [push, bank, Block.fill, Cmd.act]
  exact ⟨_,BitTape.Mod.Mount.hide_exec (((first.seq second).seq third).seq endRun)⟩

end CofinalCRTContextMountCm

#print axioms CofinalCRTContextMountCm.reached
