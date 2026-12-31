/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideRuleProjectionCm
public import BitTapePackWire
import all BitTapePackWire
import all OrderedPhysicalPeelCm
import all WideRuleProjectionCm

public section

/-! Prepend the reached wide signed replacement frames to the
narrow frames physically before the ordered peel. -/
noncomputable section
namespace WideNarrowRuleWireCm

open BitTape BitXCode BitTape.Packing
open PhysicalSignedPeelingCm (StampedAtom Row atomTree)
open OrderedPhysicalPeelCm (Rule frames peeled)

set_option maxRecDepth 28000
set_option maxHeartbeats 2400000

abbrev Port := Walk.Port ⊕ Walk.Port

@[expose] def bank (wide narrow : Store Walk.Port Cell) : Store Port Cell := Sum.elim wide narrow

private def catLink : Link Once.Port Port where
  toSlot | .x => some (.inl .src) | .out => some (.inr .src)
  fromSlot | .inl .src => some .x | .inr .src => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (p|p) i h <;> cases p <;> cases h <;> rfl

private def peelLink : Link Walk.Port Port where
  toSlot p := some (.inr p)
  fromSlot | .inr p => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

def merge := catLink.subcall Wire.Cat.block
def block := merge.seq (peelLink.subcall OrderedPhysicalPeelCm.block)

theorem frames_append (wide narrow : List (Rule StampedAtom)) :
    frames atomTree (wide++narrow) = frames atomTree wide ++ frames atomTree narrow := by
  simp [frames, batch, List.flatMap_append]

theorem wide_frames {N : ℕ} (rs : List (WideRuleProjectionCm.Record N)) :
    rs.flatMap (WideRuleProjectionCm.Record.segment false) =
      frames atomTree (rs.filterMap WideRuleProjectionCm.Record.replacement) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [frames, batch] at ih
    cases h : r.replacement <;>
      simp [WideRuleProjectionCm.Record.segment, WideRuleProjectionCm.Record.payload, frames, batch,
        h, ih]

theorem exec {limit : ℕ} (wide narrow : List (Rule StampedAtom)) (row : Row StampedAtom)
    (wideContext : T) (fits : OrderedPhysicalPeelCm.Fits atomTree limit (wide++narrow) row) :
    block.Exec (bank (Walk.place (frames atomTree wide) wideContext [])
      (Walk.place (frames atomTree narrow) (row.tree atomTree) []))
      (bank (Walk.place [] wideContext []) (Walk.place [] ((peeled row (wide++narrow)).tree atomTree) []))
      (2*(frames atomTree wide).length+2+1+Walk.price OrderedPhysicalPeelCm.program limit (wide++narrow).length) := by
  let wf := frames atomTree wide
  let nf := frames atomTree narrow
  let start := row.tree atomTree
  let done := (peeled row (wide++narrow)).tree atomTree
  have combined : frames atomTree (wide++narrow) = wf++nf := frames_append wide narrow
  have a := catLink.subrun (Wire.Cat.exec wf nf)
    (m:=bank (Walk.place wf wideContext []) (Walk.place nf start []))
    (s:=bank (Walk.place [] wideContext []) (Walk.place (wf++nf) start []))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (p|p) h <;> cases p <;> first | rfl | cases h)
  have executed := OrderedPhysicalPeelCm.exec fits
  rw [combined] at executed
  have b := peelLink.subrun executed
    (m:=bank (Walk.place [] wideContext []) (Walk.place (wf++nf) start []))
    (s:=bank (Walk.place [] wideContext []) (Walk.place [] done []))
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h <;> first | rfl | cases h)
  exact a.seq b

end WideNarrowRuleWireCm

#print axioms WideNarrowRuleWireCm.exec
