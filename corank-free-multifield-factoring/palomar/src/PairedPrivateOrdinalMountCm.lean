/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedSubstitutionPeelCm
public import CappedPrivateFirstBandCm
import all CappedPrivateFirstBandCm
import all PairedSubstitutionPeelCm

public section

/-! Start band atom ordinals at the exact counter of the reached capped
private rows. Copy the counter's context and retain the sealed source. -/
noncomputable section
namespace PairedPrivateOrdinalMountCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (tape width)
open PairedSubstitutionPeelCm (Band Port bank)
open PairedBandSubstitutionCm (PairReceipt rules Fits certificates)
open PhysicalSignedPeelingCm (Row StampedAtom atomTree)

set_option maxRecDepth 29000
set_option maxHeartbeats 2400000

local instance : DecidableEq Port := Classical.decEq _

@[expose] def countSource : Band := .inl (.inl (.inl (.inr (.inl .ctx))))
private def counter : Port := .inr (.inl .ctx)

private def copy := Block.copy (.inl countSource : Port) counter (by nofun)

@[expose] def code : T := .pair (.mk T.arg.snd.fst.fst (.literal (.bit false))) .nil

private def projectLink : Link Pair.Port Port where
  toSlot
    | .x => some counter
    | .arg => some (.inr (.inl .tmp))
    | .first => some (.inr (.inl .out))
    | .second => some (.inr (.inl .flag))
  fromSlot
    | .inr (.inl .ctx) => some .x
    | .inr (.inl .tmp) => some .arg
    | .inr (.inl .out) => some .first
    | .inr (.inl .flag) => some .second
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_|(p|_)) i h
    · cases h
    · cases p <;> cases h <;> rfl
    · cases h

private def armRule (_ : View Port Cell) (p : Port) : Cmd Cell :=
  if p = .inr (.inl .flag) then Cmd.push (.bit true) else .stay

private def arm := Order.Control.one armRule

def load := (copy.seq arm).seq (projectLink.subcall (TreeIO.body code))

@[expose] def context := CappedPrivateDescendantWalkCm.context

theorem projected (N lo hi : ℕ) (ctx : T) (base : ℕ) :
    Call code (context N lo hi ctx base) (.pair (num base) (.bit false)) 7 :=
  Call.body (Within.arg.right.left.left.mk Within.literal)

@[expose] def loadFee (N lo hi : ℕ) (ctx : T) (base : ℕ) :=
  (3*width (context N lo hi ctx base)+4) + 1 + 1 + 1 +
    TreeIO.bill code (context N lo hi ctx base) (num base) false 7

theorem loaded (b : Store Band Cell) (row : Store Walk.Port Cell)
    (N lo hi : ℕ) (ctx : T) (base : ℕ)
    (live : b countSource = tape (context N lo hi ctx base)) :
    load.Exec (bank b (Walk.bank [] [] [] [] []) row [])
      (bank b (Walk.place [] (num base) []) row []) (loadFee N lo hi ctx base) := by
  let data := context N lo hi ctx base
  let inWire := bank b (Walk.place [] data []) row []
  have copied := Block.copy_exec (.inl countSource : Port) counter (by nofun)
    (m:=bank b (Walk.bank [] [] [] [] []) row []) (s:=inWire) live rfl rfl (by
      rintro (_|(p|(_|_))) h
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · rfl
      · rfl)
  let armed := bank b (Walk.bank [] (tape data) [] [] [.bit true]) row []
  have ready : arm.Exec inWire armed 1 := by
    apply Order.Control.exec
    rintro (_|(p|(_|_)))
    · simp [armRule, Cmd.act, inWire, armed, bank]
    · cases p <;> simp [armRule, Cmd.act, inWire, armed, bank, Walk.bank, Walk.place]
    · simp [armRule, Cmd.act, inWire, armed, bank]
    · simp [armRule, Cmd.act, inWire, armed, bank]
  have evaluated := projectLink.subrun (TreeIO.one (projected N lo hi ctx base))
    (m:=armed) (s:=bank b (Walk.place [] (num base) []) row [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (_|(p|(_|_))) h
      · rfl
      · cases p <;> first | rfl | cases h
      · rfl
      · rfl)
  simpa only [TreeIO.tape_len, load, copy, loadFee] using (copied.seq ready).seq evaluated

theorem actual_counter {N : ℕ} (m : Store CappedPrivateDescendantBatchCm.Cap Cell)
    (old : Store CorrectedRuntimeBandQueueCm.Port Cell) (lo hi : ℕ) (ctx : T) (base : ℕ)
    (tags early late failed : List Cell) (source : List (CappedPrivateDescendantDemandCm.Record N)) :
    PrivateSeededPairedBandsCm.bank
      (PrivateSeededRuntimeBandCm.bank
        (CappedPrivateFirstBandCm.output (CappedPrivateDescendantBatchCm.output m N lo hi ctx base tags) lo hi source)
        old) [] early late failed countSource = tape (context N lo hi ctx base) := by rfl

theorem main_below {N base : ℕ} (records : List (CappedPrivateDescendantDemandCm.Record N))
    (numbered : records.map Prod.fst = List.range' 0 base) (p : CappedPrivateDescendantDemandCm.Record N)
    (live : p ∈ records) : p.1 < base := by
  have ordinal := List.mem_map_of_mem (f:=Prod.fst) live
  rw [numbered] at ordinal
  obtain ⟨j, bound, atJ⟩ := List.mem_range'.mp ordinal
  simpa [atJ] using bound

def block := load.seq PairedSubstitutionPeelCm.block

theorem mounted {M limit N lo hi base : ℕ} (b : Store Band Cell) (row : Row StampedAtom)
    (ctx : T) (first later : List PairReceipt)
    (live : b countSource = tape (context N lo hi ctx base))
    (firstRead : b PrivateSeededPairedBandsCm.firstKeyPort = (certificates first).reverse)
    (laterRead : b PrivateSeededPairedBandsCm.laterKeyPort = (certificates later).reverse)
    (fits : Fits M base (first++later))
    (fitsPeel : OrderedPhysicalPeelCm.Fits atomTree limit (rules base (first++later)) row) :
    let rs := rules base (first++later)
    block.Exec (bank b (Walk.bank [] [] [] [] []) (Walk.place [] (row.tree atomTree) []) [])
      (bank b (Walk.place (OrderedPhysicalPeelCm.frames atomTree rs) (num (base+2*(first++later).length)) [])
        (Walk.place [] ((OrderedPhysicalPeelCm.peeled row rs).tree atomTree) []) [])
      (loadFee N lo hi ctx base + 1 + PairedSubstitutionPeelCm.fee M limit base first later) := by
  intro rs
  have origin := loaded b (Walk.place [] (row.tree atomTree) []) N lo hi ctx base live
  exact origin.seq (PairedSubstitutionPeelCm.mounted b row first later firstRead laterRead fits fitsPeel)

end PairedPrivateOrdinalMountCm

#print axioms PairedPrivateOrdinalMountCm.mounted
