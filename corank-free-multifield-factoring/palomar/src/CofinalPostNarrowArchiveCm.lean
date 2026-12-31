/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPostNarrowRulesCm
public import MixedExpandedResidentMountCm
public import ReversePublicFrontierTreeCm
public import CofinalWinningDriverCm

public section

/-! Index the exact chronological narrow public archive for mixed parity.
Both live reverse logs are kept for the CRT interpretation. -/
noncomputable section
namespace CofinalPostNarrowArchiveCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open ExpandedRadixRecoveryCm (injection)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8800000
set_option synthInstance.maxSize 170000

abbrev Tape := CofinalWinningDriverCm.Tape
abbrev Resident := MixedExpandedResidentMountCm.Port
abbrev Joined := Tape ⊕ Resident
abbrev Scratch := Once.Port ⊕ Pair.Port
abbrev Full := Joined ⊕ Scratch

local instance : DecidableEq Full := Classical.decEq _

@[expose] def pastAt : Tape := CofinalHistoryJobsMountCm.historyAt (.inl HistoryDemandLiveInputCm.oldLedger)
@[expose] def frontAt : Tape := CofinalHistoryJobsMountCm.historyAt (.inl HistoryDemandLiveInputCm.liveLedger)
@[expose] def archiveAt : Resident := .inr .archive

private def raw (i : Once.Port) : Full := .inr (.inl i)
private def pair (i : Pair.Port) : Full := .inr (.inr i)
private def rawLink := injection raw (fun _ _ h=>Sum.inl.inj (Sum.inr.inj h))
private def pairLink := injection pair (fun _ _ h=>Sum.inr.inj (Sum.inr.inj h))
private def reverseAt : Bool→Full
  | false=>raw .out
  | true=>pair .x
private def reverseLink := injection reverseAt (by intro i j h;cases i <;> cases j <;> cases h <;> rfl)
private def copyPast := Block.copy (.inl (.inl pastAt) : Full) (raw .out) (by nofun)
private def copyFront := Block.copy (.inl (.inl frontAt) : Full) (raw .x) (by nofun)
private def merge := rawLink.subcall Wire.Cat.block
private def tree := reverseLink.subcall ReversePublicFrontierTreeCm.block
private def arm := Order.Control.one (fun (_ : View Full Cell) i=>if i=pair .second then .push (.bit true) else .stay)
private def index := pairLink.subcall PairedArchiveParityOrdinalCm.indexBlock
private def save := Block.move (pair .x) (.inl (.inr archiveAt)) (by nofun)
private def clear := Block.clear (pair .second)
private def inside := ((((((copyPast.seq copyFront).seq merge).seq tree).seq arm).seq index).seq save).seq clear

def block : Block Joined := BitTape.Mod.Mount.hide inside

@[expose] def bank (m : Store Tape Cell) (resident : Store Resident Cell) : Store Joined Cell := Sum.elim m resident

@[expose] def installed (resident : Store Resident Cell) (xs : List Public) : Store Resident Cell
  | .inr .archive=>tape (PairedArchiveParityOrdinalCm.table 0 xs)
  | i=>resident i

private def store (m : Store Joined Cell) (a b : List Cell) (p : Store Pair.Port Cell) : Store Full Cell :=
  Sum.elim m (Sum.elim (Once.bank a b) p)

private theorem histories_append (old frontier : List Public) :
    (stream (old++frontier)).reverse=(stream frontier).reverse++(stream old).reverse := by
  simp [stream,batch,List.flatMap_append,List.reverse_append]

theorem reached (m : Store Tape Cell) (r : Store Resident Cell) (old frontier : List Public)
    (pastRead : m pastAt=(stream old).reverse) (frontierRead : m frontAt=(stream frontier).reverse)
    (blank : r archiveAt=[]) :
    ∃ work,block.Exec (bank m r) (bank m (installed r (old++frontier))) work := by
  let before := bank m r
  let after := bank m (installed r (old++frontier))
  let a := (stream old).reverse
  let b := (stream frontier).reverse
  let rows := ReversePublicFrontierTreeCm.rows (old++frontier)
  let table := PairedArchiveParityOrdinalCm.table 0 (old++frontier)
  let empty : Store Pair.Port Cell := fun _ => []
  have first : copyPast.Exec (Block.fill Scratch before) (store before [] a empty) (3*a.length+4) :=
    Block.copy_exec _ _ _ pastRead rfl rfl (by
      rintro (_|(p|_)) off
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim
      · rfl)
  have next : copyFront.Exec (store before [] a empty) (store before b a empty) (3*b.length+4) :=
    Block.copy_exec _ _ _ frontierRead rfl rfl (by
      rintro (_|(p|_)) off
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim
      · rfl)
  have merged := rawLink.subrun (Wire.Cat.exec b a) (m:=store before b a empty) (s:=store before [] (b++a) empty)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(p|_)) off
      · rfl
      · cases (off.symm.trans (rawLink.forward p (raw p) rfl))
      · rfl)
  have ordered := ReversePublicFrontierTreeCm.run (old++frontier)
  rw [histories_append] at ordered
  have unpack := reverseLink.subrun ordered (m:=store before [] (b++a) empty)
    (s:=store before [] [] (TreeIO.state rows false))
    (by intro p; cases p <;> rfl) (by intro p; cases p <;> rfl) (by
      rintro (_|(p|p)) off
      · rfl
      · cases p <;> first | rfl | cases (off.symm.trans (reverseLink.forward false (raw .out) rfl))
      · cases p <;> first | rfl | cases (off.symm.trans (reverseLink.forward true (pair .x) rfl)))
  have armed : arm.Exec (store before [] [] (TreeIO.state rows false))
      (store before [] [] (TreeIO.state rows true)) 1 := by
    apply Order.Control.exec
    rintro (_|(_|p))
    · rw [ite_eq_right (by intro h; cases h)]
      rfl
    · rw [ite_eq_right (by intro h; cases h)]
      rfl
    · cases p <;> simp [pair, store, TreeIO.state, Cmd.act, Pair.setup, Compact.bin] <;> decide
  have built := pairLink.subrun (PairedArchiveParityOrdinalCm.indexed (old++frontier))
    (m:=store before [] [] (TreeIO.state rows true)) (s:=store before [] [] (TreeIO.state table true))
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(_|p)) off
      · rfl
      · rfl
      · cases (off.symm.trans (pairLink.forward p (pair p) rfl)))
  let done := store after [] [] (Pair.setup [] [] [] [.bit true])
  have sent : save.Exec (store before [] [] (TreeIO.state table true)) done (4*(tape table).length+7) :=
    Block.move_exec (a:=tape table) _ _ _ rfl blank rfl rfl (by
      rintro ((_ | (i|i))|(_|p)) off away
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (away rfl).elim
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim)
  have cleared : clear.Exec done (Block.fill Scratch after) 3 :=
    Block.clear_exec (a:=[Cell.bit true]) _ rfl rfl (by
      rintro (_|(p|p)) off
      · rfl
      · cases p <;> first | rfl | exact (off rfl).elim
      · cases p <;> first | rfl | exact (off rfl).elim)
  exact ⟨_,BitTape.Mod.Mount.hide_exec (((((((first.seq next).seq merged).seq unpack).seq armed).seq built).seq sent).seq cleared)⟩

end CofinalPostNarrowArchiveCm

#print axioms CofinalPostNarrowArchiveCm.reached
