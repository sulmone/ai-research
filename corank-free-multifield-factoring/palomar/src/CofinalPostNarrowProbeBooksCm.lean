/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPostNarrowArchiveCm
public import TreeTapePairCm

public section

/-! Supply the mixed resident builder with the three actual compact
probe books, in canonical Main, wide and narrow order. -/
noncomputable section
namespace CofinalPostNarrowProbeBooksCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open ExpandedRadixRecoveryCm (injection)
open CofinalPostNarrowArchiveCm (Tape Resident Joined bank)

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 169000

abbrev Full := Joined ⊕ Once.Port
local instance : DecidableEq Full := Classical.decEq _

@[expose] def mainAt : Tape := CofinalWinningDriverCm.mainPort
  (.inl (.inl (CofinalMainResidentReadCm.corePort CompactSourcePlanCm.bookPort)))
@[expose] def wideAt : Tape := CofinalWidePortsMountCm.sourceAt (CofinalFreshAuxCm.port (.inl CompactSourcePlanCm.bookPort))
@[expose] def narrowAt : Tape := CofinalHistoryResidentMountCm.source CompactSourcePlanCm.bookPort

private def live (p : Pair.Port) : Joined := .inr (.inl p)
private def scratch (p : Once.Port) : Full := .inr p
private def pair := (injection scratch (fun _ _ h=>Sum.inr.inj h)).subcall TreeTapePairCm.block
private def wide := Block.copy (.inl (.inl wideAt) : Full) (scratch .x) (by nofun)
private def narrow := Block.copy (.inl (.inl narrowAt) : Full) (scratch .out) (by nofun)
private def main := Block.copy (.inl (.inl mainAt) : Full) (scratch .x) (by nofun)
private def save := Block.move (scratch .out) (.inl (live .x)) (by nofun)
private def arm := Order.Control.one (fun (_ : View Full Cell) p=>
  if p=(.inl (live .second) : Full) then .push (.bit true) else .stay)
private def inside := (((((wide.seq narrow).seq pair).seq main).seq pair).seq save).seq arm

def block : Block Joined := BitTape.Mod.Mount.hide inside

@[expose] def stored (r : Store Resident Cell) (payload : List Cell) (flag : List Cell) : Store Resident Cell
  | .inl .x=>payload
  | .inl .second=>flag
  | p=>r p

private def staged (m : Store Joined Cell) (a b : List Cell) : Store Full Cell := Sum.elim m (Once.bank a b)

theorem reached (m : Store Tape Cell) (r : Store Resident Cell) (M W A : T)
    (mainRead : m mainAt=tape M) (wideRead : m wideAt=tape W) (narrowRead : m narrowAt=tape A)
    (room : r (.inl .x)=[]) (flag : r (.inl .second)=[]) :
    let books := tape (MixedProbeBooksCm.input M W A)
    ∃ work,block.Exec (bank m r) (bank m (stored r books [.bit true])) work := by
  intro books
  let before := bank m r
  let packed := tape (T.pair W A)
  let ready := bank m (stored r books [])
  let final := bank m (stored r books [.bit true])
  have a : wide.Exec (Block.fill Once.Port before) (staged before (tape W) []) (3*(tape W).length+4) :=
    Block.copy_exec _ _ _ wideRead rfl rfl (by
      rintro (_|i) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim)
  have b : narrow.Exec (staged before (tape W) []) (staged before (tape W) (tape A)) (3*(tape A).length+4) :=
    Block.copy_exec _ _ _ narrowRead rfl rfl (by
      rintro (_|i) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim)
  have pairRun (x y : T) : pair.Exec (staged before (tape x) (tape y))
      (staged before [] (tape (.pair x y))) (TreeTapePairCm.fee x) := by
    let copyLink := injection scratch (fun _ _ h=>Sum.inr.inj h)
    exact copyLink.subrun (TreeTapePairCm.exec x y) (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|i) off
      · rfl
      · cases (off.symm.trans (copyLink.forward i (scratch i) rfl)))
  have c : main.Exec (staged before [] packed) (staged before (tape M) packed) (3*(tape M).length+4) :=
    Block.copy_exec _ _ _ mainRead rfl rfl (by
      rintro (_|i) off
      · rfl
      · cases i <;> first | rfl | exact (off rfl).elim)
  have sent : save.Exec (staged before [] books) (staged ready [] []) (4*books.length+7) :=
    Block.move_exec (a:=books) _ _ _ rfl room rfl rfl (by
      rintro ((_ | (p|p))|i) off other
      · rfl
      · cases p <;> first | rfl | exact flag | exact (other rfl).elim
      · cases p <;> rfl
      · cases i <;> first | rfl | exact (off rfl).elim)
  have armed : arm.Exec (staged ready [] []) (Block.fill Once.Port final) 1 := by
    apply Order.Control.exec
    rintro ((_ | (p|p))|i)
    · rw [ite_eq_right (by intro h; cases h)]
      rfl
    · cases p <;> simp [live, staged, ready, final, bank, stored, Block.fill, Cmd.act]
    · cases p <;> (rw [ite_eq_right (by intro h; cases h)]; rfl)
    · cases i <;> (rw [ite_eq_right (by intro h; cases h)]; rfl)
  exact ⟨_,BitTape.Mod.Mount.hide_exec ((((((a.seq b).seq (pairRun W A)).seq c).seq
    (pairRun M (.pair W A))).seq sent).seq armed)⟩

end CofinalPostNarrowProbeBooksCm

#print axioms CofinalPostNarrowProbeBooksCm.reached
