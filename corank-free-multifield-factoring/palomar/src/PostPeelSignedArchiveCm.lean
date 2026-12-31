/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedPrivateOrdinalMountCm
public import PrivateRowChronologyCm
public import Batteries.Tactic.OpenPrivate
public import BitYLocalAccess
import all PrivateRowChronologyCm
import all BitYLocalAccess
import all PairedSubstitutionPeelCm
import all CappedPrivateFirstBandCm

public section

/-! Retain each reached post-peel row on a reverse archive before
the independent parity projection. Keep its physical row and ordinal. -/
noncomputable section
namespace PostPeelSignedArchiveCm

open BitTape BitTape.Packing BitXCode
open PhysicalSignedPeelingCm (Row StampedAtom atomTree)
open private transfer transferExec finish from PrivateRowChronologyCm

set_option maxHeartbeats 1200000
set_option maxRecDepth 29000

abbrev SignedRow := Row StampedAtom
abbrev Peel := PairedSubstitutionPeelCm.Port
abbrev Tape := Peel ⊕ Bool

local instance : DecidableEq Tape := Classical.decEq _

def bank (s : Store Peel Cell) (scratch archive : List Cell) : Store Tape Cell
  | .inl i => s i
  | .inr false => scratch
  | .inr true => archive

@[expose] def rowSource : Peel := .inr (.inr (.inl .ctx))
@[expose] def rawArchive : Tape := .inr true

@[expose] def frame (row : SignedRow) := row.tree atomTree
@[expose] def stream (rows : List SignedRow) := batch frame rows

private def copy := Block.copy (.inl rowSource : Tape) (.inr false) (by nofun)

private def archiveLink : Link Bool Tape where
  toSlot b := some (.inr b)
  fromSlot | .inr b => some b | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (_|_) i h <;> cases h
    rfl

private def peelLink : Link Peel Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (_|_) i h <;> cases h
    rfl

def archive := copy.seq (archiveLink.subcall (transfer (some .last)))
def block := (peelLink.subcall PairedPrivateOrdinalMountCm.block).seq archive

@[expose] def archiveFee (r : SignedRow) := 3*TreeIO.width (frame r)+4+1+(TreeIO.width (frame r)+1)

theorem appended (s : Store Peel Cell) (r : SignedRow) (prior : List SignedRow)
    (actual : s rowSource = TreeIO.tape (frame r)) :
    archive.Exec (bank s [] (stream prior).reverse)
      (bank s [] (stream (prior++[r])).reverse) (archiveFee r) := by
  let payload := TreeIO.tape (frame r)
  let tail := (stream prior).reverse
  have kept := Block.copy_exec (.inl rowSource : Tape) (.inr false) (by nofun)
    (m := bank s [] tail) (s := bank s payload tail)
    actual rfl rfl (by
      rintro (_|b) h
      · rfl
      · cases b
        · exact (h rfl).elim
        · rfl)
  have saved := archiveLink.subrun (transferExec (some .last) payload tail)
    (m := bank s payload tail) (s := bank s [] (Cell.last :: (payload.reverse++tail)))
    (by intro b; cases b <;> rfl) (by intro b; cases b <;> rfl) (by
      rintro (_|b) h
      · rfl
      · cases b <;> cases h)
  have same : (stream (prior++[r])).reverse = Cell.last :: (payload.reverse++tail) := by
    simp [payload, tail, stream, batch, Packing.segment, List.flatMap_append]
  rw [same]
  simpa only [archive, copy, archiveFee, payload, TreeIO.tape_len] using kept.seq saved

theorem reached {M limit N lo hi base : ℕ} (b : Store PairedSubstitutionPeelCm.Band Cell)
    (r : SignedRow) (ctx : T) (first later : List PairedBandSubstitutionCm.PairReceipt)
    (prior : List SignedRow)
    (live : b PairedPrivateOrdinalMountCm.countSource =
      TreeIO.tape (PairedPrivateOrdinalMountCm.context N lo hi ctx base))
    (firstRead : b PrivateSeededPairedBandsCm.firstKeyPort =
      (PairedBandSubstitutionCm.certificates first).reverse)
    (laterRead : b PrivateSeededPairedBandsCm.laterKeyPort =
      (PairedBandSubstitutionCm.certificates later).reverse)
    (fits : PairedBandSubstitutionCm.Fits M base (first++later))
    (fitsPeel : OrderedPhysicalPeelCm.Fits atomTree limit (PairedBandSubstitutionCm.rules base (first++later)) r) :
    let rs := PairedBandSubstitutionCm.rules base (first++later)
    let final := OrderedPhysicalPeelCm.peeled r rs
    let input := PairedSubstitutionPeelCm.bank b (Walk.bank [] [] [] [] [])
      (Walk.place [] (r.tree atomTree) []) []
    let output := PairedSubstitutionPeelCm.bank b
      (Walk.place (OrderedPhysicalPeelCm.frames atomTree rs) (num (base+2*(first++later).length)) [])
      (Walk.place [] (final.tree atomTree) []) []
    block.Exec (bank input [] (stream prior).reverse) (bank output [] (stream (prior++[final])).reverse)
      (PairedPrivateOrdinalMountCm.loadFee N lo hi ctx base + 1 +
        PairedSubstitutionPeelCm.fee M limit base first later + 1 + archiveFee final) ∧
      final.row = r.row ∧ final.ordinal = r.ordinal := by
  intro rs final input output
  have peeled := PairedPrivateOrdinalMountCm.mounted b r ctx first later live firstRead laterRead fits fitsPeel
  have one := peelLink.subrun peeled (m := bank input [] (stream prior).reverse)
    (s := bank output [] (stream prior).reverse) (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|w) h
      · cases h
      · cases w <;> rfl)
  have identical : final.identity = r.identity := OrderedPhysicalPeelCm.identity_preserved r rs
  have both := T.pair.inj identical
  exact ⟨one.seq (appended output final prior rfl), BitYLocal.num_inj both.1, BitYLocal.num_inj both.2⟩

end PostPeelSignedArchiveCm

#print axioms PostPeelSignedArchiveCm.reached
