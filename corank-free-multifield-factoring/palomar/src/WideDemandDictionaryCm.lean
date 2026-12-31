/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryDemandSurveyCm
public import TerminalKeyFramesCm

public section

/-! Convert the reached numbered wide Main requests into the existing
ordered deduplicated prime/address frame format. -/
noncomputable section
namespace WideDemandDictionaryCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open Survey.Before (Info)
open BandDemandTargetMountCm (keys)

set_option maxRecDepth 29000
set_option maxHeartbeats 2300000

abbrev Port := Once.Port ⊕ Once.Port

@[expose] def bank (data width zeros req : List Cell) : Store Port Cell :=
  Sum.elim (Once.bank data req) (Once.bank width zeros)

private def headerLink (unary : Bool) : Link Once.Port Port where
  toSlot | .x => some (.inl .x) | .out => some (.inr (if unary then .out else .x))
  fromSlot
    | .inl .x => some .x
    | .inr .x => if unary then none else some .out
    | .inr .out => if unary then some .out else none
    | _ => none
  forward := by intro i j h; cases unary <;> cases i <;> cases h <;> rfl
  backward := by rintro (p|p) i h <;> cases unary <;> cases p <;> cases h <;> rfl

private def dataLink (unary : Bool) : Link Once.Port Port where
  toSlot | .x => some (.inr (if unary then .out else .x)) | .out => some (.inl .out)
  fromSlot
    | .inl .out => some .out
    | .inr .x => if unary then none else some .x
    | .inr .out => if unary then some .x else none
    | _ => none
  forward := by intro i j h; cases unary <;> cases i <;> cases h <;> rfl
  backward := by rintro (p|p) i h <;> cases unary <;> cases p <;> cases h <;> rfl

private def binWidth := (headerLink false).subcall (Survey.Before.block false)
private def unaryWidth := (headerLink true).subcall (Survey.Before.block true)
private def emit := (dataLink false).subcall (Wire.walk Emit.fast.code)
private def dictionary := (dataLink true).subcall (Demand.Dictionary.program.seq TerminalKeyFramesCm.block)

def block := ((binWidth.seq emit).seq unaryWidth).seq dictionary

@[expose] def fee (info : Info) (rs : List (List ℕ)) :=
  ((Survey.Before.cost false info.size + 1 +
    Walk.price Emit.fast.code (Emit.fast.fee (Emit.cap info.u)) rs.length) + 1 +
    Survey.Before.cost true info.size) + 1 +
    (Demand.Dictionary.cost info.u (Emit.pairs rs 0).length + 1 +
      TerminalKeyFramesCm.price info.u (keys rs).length)

theorem exec (info : Info) (rs : List (List ℕ)) (n : info.i=rs.length) (d : info.d=Survey.largest rs) :
    block.Exec (bank (tape info.h) [] [] (Survey.records rs 0))
      (bank (tape info.h) (tape (num info.u)) (RelaxedTerminalQueueCm.records info.u (keys rs)) [])
      (fee info rs) := by
  let measured := tape info.h
  let numbered := Survey.records rs 0
  let size := tape (num info.u)
  let widths := Rank.zeros info.u
  let packed := Emit.stream info.u rs 0
  let done := RelaxedTerminalQueueCm.records info.u (keys rs)
  have normalized : info.u = Emit.space rs.length (Survey.largest rs) := by
    unfold Survey.Before.Info.u
    rw [n,d]
  have a := (headerLink false).subrun (Survey.Before.exec false info le_rfl)
    (m:=bank measured [] [] numbered) (s:=bank measured size [] numbered)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (p|p) h <;> cases p <;> first | rfl | cases h)
  have shape : Walk.Rounds Emit.fast.code (Emit.fast.fee (Emit.cap info.u)) numbered
      (num info.u) packed (num info.u) rs.length := by
    simpa only [numbered, packed, normalized] using Emit.compiled rs
  have b := (dataLink false).subrun (Wire.walk_run shape)
    (m:=bank measured size [] numbered) (s:=bank measured size [] packed)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (p|p) h <;> cases p <;> first | rfl | cases h)
  have c := (headerLink true).subrun (Survey.Before.exec true info le_rfl)
    (m:=bank measured size [] packed) (s:=bank measured size widths packed)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (p|p) h <;> cases p <;> first | rfl | cases h)
  have framed := TerminalKeyFramesCm.from_requests rs
  change (Demand.Dictionary.program.seq TerminalKeyFramesCm.block).Exec
    (Once.bank (Rank.zeros (Emit.space rs.length (Survey.largest rs)))
      (Emit.stream (Emit.space rs.length (Survey.largest rs)) rs 0))
    (Once.bank (RelaxedTerminalQueueCm.records (Emit.space rs.length (Survey.largest rs)) (keys rs)) [])
    (Demand.Dictionary.cost (Emit.space rs.length (Survey.largest rs)) (Emit.pairs rs 0).length + 1 +
      TerminalKeyFramesCm.price (Emit.space rs.length (Survey.largest rs)) (keys rs).length) at framed
  rw [← normalized] at framed
  have e := (dataLink true).subrun framed (m:=bank measured size widths packed) (s:=bank measured size done [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (p|p) h <;> cases p <;> first | rfl | cases h)
  exact ((a.seq b).seq c).seq e

end WideDemandDictionaryCm

#print axioms WideDemandDictionaryCm.exec
