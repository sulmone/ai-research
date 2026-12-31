/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MixedPeeledFrameCm
public import ExpandedFrameWalkCm

public section

/-! A retained indexed Main receipt becomes one opaque expanded
frame. Keep the same mixed erasure and probe context across calls. -/
noncomputable section
namespace MixedMainFrameCallbackCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (tape width state)
open PhysicalSignedPeelingCm (StampedAtom Row atomTree)
open OrderedPhysicalPeelCm (Rule frames peeled)
open ExpandedLedgerSurveyCm (Record frame)
open LaterBandTargetLatchCm (latch missed)
open WideCompletionGateCm (eligible)
open InitialMainSignedLedgerCm (ReachedRow)

set_option maxRecDepth 35000
set_option maxHeartbeats 5700000
set_option synthInstance.maxSize 100000

structure Resident where
  erasure : Store WideQualifiedMaskCm.Port Cell
  wide : List (Rule StampedAtom)
  narrow : List (Rule StampedAtom)
  aux : T
  probes : MixedExpandedFlagsCm.Resident

abbrev Work := MixedPeeledFrameCm.Port ⊕ Unit
abbrev Port := Pair.Port ⊕ Work

local instance : DecidableEq Port := Classical.decEq _

@[expose] def narrowSource : Port := .inr (.inr ())
private def workFrame : Port := .inr (.inl (.inr (.inl .x)))
private def jobWire : Port := .inr (.inl (.inl (.inr (.inl .x))))
private def jobFlag : Port := .inr (.inl (.inl (.inr (.inl .second))))
private def savedOriginal : Port := .inr (.inl (.inl (.inr (.inr ()))))
private def peelWord : Port := .inr (.inl (.inl (.inl (.inr (.inl (.inr .ctx))))))
private def targetRules : Port := .inr (.inl (.inl (.inl (.inr (.inl (.inr .src))))))
private def savedGuard : Port := .inr (.inl (.inl (.inl (.inr (.inr true)))))

@[expose] def bank (row : Store Pair.Port Cell) (c : Resident) (base : Store RetainedMainPeelCm.Port Cell)
    (exp : Store Pair.Port Cell) : Store Port Cell :=
  Sum.elim row (Sum.elim (MixedPeeledFrameCm.bank base exp (tape c.probes.tree) [])
    (fun _=>frames atomTree c.narrow))

@[expose] def work (c : Resident) : Store Work Cell :=
  Sum.elim (MixedPeeledFrameCm.bank
    (RetainedMainPeelCm.bank (RetainedMainPeelCm.initial c.erasure c.wide [] c.aux [])
      (Pair.setup [] [] [] [.bit true]) [])
    (Pair.setup [] [] [] [.bit true]) (tape c.probes.tree) []) (fun _=>frames atomTree c.narrow)

private def inputLink : Link Pair.Port Port where
  toSlot p := some (.inl p)
  fromSlot | .inl p => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def peelLink : Link RetainedMainPeelCm.Port Port where
  toSlot p := some (.inr (.inl (.inl p)))
  fromSlot | .inr (.inl (.inl p)) => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|((_|_)|_)) i h <;> cases h; rfl

private def frameLink : Link MixedPeeledFrameCm.Port Port where
  toSlot p := some (.inr (.inl p))
  fromSlot | .inr (.inl p) => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|(_|_)) i h <;> cases h; rfl

@[expose] def unwrap : T := .pair (.mk T.arg.snd (.literal (.bit true))) .nil
private def project := inputLink.subcall (TreeIO.body unwrap)
private def load := Block.move (.inl .x : Port) jobWire (by nofun)
private def copyRules := Block.copy narrowSource targetRules (by nofun)
private def peel := peelLink.subcall RetainedMainPeelCm.block
private def expand := frameLink.subcall MixedPeeledFrameCm.block
private def answer := Block.move workFrame (.inl .x) (by nofun)
private def stop := Block.clear (.inl .second : Port)
private def armRule (_ : View Port Cell) : Port → Cmd Cell
  | .inr (.inl (.inl (.inr (.inl .second)))) => .push (.bit true)
  | _ => .stay
private def reset := (((Block.clear savedOriginal).seq (Block.clear peelWord)).seq
  (Block.clear savedGuard)).seq (Order.Control.one armRule)

def block := ((((((project.seq load).seq copyRules).seq peel).seq expand).seq answer).seq stop).seq reset

theorem unwrap_run (ctx row : T) :
    Call unwrap (.pair ctx row) (.pair row (.bit true)) 5 :=
  Call.body (Within.arg.right.mk Within.literal)

theorem named_ports (c : Resident) :
    (work c) (.inr ())=frames atomTree c.narrow ∧
      (work c) (.inl MixedPeeledFrameCm.residentPort)=tape c.probes.tree := ⟨rfl,rfl⟩

end MixedMainFrameCallbackCm

#print axioms MixedMainFrameCallbackCm.unwrap_run
