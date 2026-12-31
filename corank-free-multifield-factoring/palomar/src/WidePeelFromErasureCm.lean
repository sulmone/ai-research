/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideErasureUseCm
public import WideNarrowPeelGateCm

public section

/-! Read the saved first-narrow failure directly from the erasure
gate. The same physical bit controls the signed wide rule prefix. -/
noncomputable section
namespace WidePeelFromErasureCm

open BitTape BitXCode BitTape.Packing
open LaterBandTargetLatchCm (latch missed)
open WideCompletionGateCm (eligible)
open PhysicalSignedPeelingCm (StampedAtom Row atomTree)
open OrderedPhysicalPeelCm (Rule frames peeled)

set_option maxRecDepth 30000
set_option maxHeartbeats 3100000

abbrev Port := WideQualifiedMaskCm.Port ⊕ WideNarrowPeelGateCm.Port

local instance : DecidableEq Port := Classical.decEq _

@[expose] def bank (erasure : Store WideQualifiedMaskCm.Port Cell) (peel : Store WideNarrowPeelGateCm.Port Cell) :=
  Sum.elim erasure peel

@[expose] def latchSource : WideQualifiedMaskCm.Port := .inr (.inr (.inl .firstFailure))

private def save := Block.copy (.inl latchSource : Port) (.inr (.inr true)) (by nofun)

private def peelLink : Link WideNarrowPeelGateCm.Port Port where
  toSlot p := some (.inr p)
  fromSlot | .inr p => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

def block := save.seq (peelLink.subcall WideNarrowPeelGateCm.block)

theorem mounted {limit : ℕ} (erasure : Store WideQualifiedMaskCm.Port Cell)
    (wide narrow : List (Rule StampedAtom)) (report : List Bool) (row : Row StampedAtom) (context : T)
    (guard : erasure latchSource = latch (missed report))
    (fits : OrderedPhysicalPeelCm.Fits atomTree limit (eligible report wide++narrow) row) :
    let first := WideNarrowRuleWireCm.bank (Walk.place [] context [])
      (Walk.place (frames atomTree narrow) (row.tree atomTree) [])
    let after := WideNarrowRuleWireCm.bank (Walk.place [] context [])
      (Walk.place [] ((peeled row (eligible report wide++narrow)).tree atomTree) [])
    block.Exec (bank erasure (WideNarrowPeelGateCm.bank first (frames atomTree wide) []))
      (bank erasure (WideNarrowPeelGateCm.bank after (frames atomTree wide) (latch (missed report))))
      (3*(latch (missed report)).length+4+1+WideNarrowPeelGateCm.fee wide narrow report limit) := by
  intro first after
  let stored := WideNarrowPeelGateCm.bank first (frames atomTree wide) (latch (missed report))
  have saved := Block.copy_exec (.inl latchSource : Port) (.inr (.inr true)) (by nofun)
    (m:=bank erasure (WideNarrowPeelGateCm.bank first (frames atomTree wide) []))
    (s:=bank erasure stored) guard rfl rfl (by
      rintro (_|(_|b)) h
      · rfl
      · rfl
      · cases b <;> first | rfl | exact (h rfl).elim)
  have run := peelLink.subrun (WideNarrowPeelGateCm.mounted wide narrow report row context fits)
    (m:=bank erasure stored)
    (s:=bank erasure (WideNarrowPeelGateCm.bank after (frames atomTree wide) (latch (missed report))))
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h <;> first | rfl | cases h)
  exact saved.seq run

end WidePeelFromErasureCm

#print axioms WidePeelFromErasureCm.mounted
