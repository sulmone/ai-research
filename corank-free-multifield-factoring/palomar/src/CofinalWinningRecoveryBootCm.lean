/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalCRTResidentContextsCm
public import CofinalPostNarrowRulesCm
public import ResidentTreeProjectionCm
public import BitTapePrePad
public import CofinalWinningDriverCm
import all BitTapePrePad
public import PrivateMixedRecoveryTailCm
import all PrivateMixedRecoveryTailCm
import all CofinalCRTResidentContextsCm

public section

/-! Initialize recovery with the actual modulus, its measured width,
the native unit, and the fixed empty reader records. -/
noncomputable section
namespace CofinalWinningRecoveryBootCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open ExpandedRadixRecoveryCm (injection)
open CofinalPrepareReceiptsCm (Tape recoveryAt)
open CofinalPostNarrowRulesCm (workerAt producerAt)
open private rationalAt scalarAt productAt from PrivateMixedRecoveryTailCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9200000
set_option synthInstance.maxSize 178000

abbrev Port := Tape ⊕ Unit
abbrev Full := Port ⊕ Pair.Port
local instance : DecidableEq Full := Classical.decEq _

@[expose] def original : Tape := .inl .x

@[expose] def localAt (p : PrivateMixedRecoveryTailCm.Tape) : Tape := recoveryAt (.inr (.inr (.inl p)))
@[expose] def radixAt (p : DescendantInstalledRadixMaskCm.Tape) : Tape :=
  recoveryAt (.inr (.inl (.inl (.inl (.inr (.inl p))))))

@[expose] def queryWidth : Tape := radixAt (.inl (.inl (.inr (.inl false))))
@[expose] def queryZeros : Tape := radixAt (.inl (.inl (.inr (.inl true))))
@[expose] def queryContext : Tape := radixAt (.inl (.inl (.inl (.inr (.inl .ctx)))))
@[expose] def regroupZeros : Tape := radixAt (.inl (.inr (.inr .counter)))
@[expose] def tableWidth : Tape := radixAt (.inr (.inl .ctx))

def scalarWidth : Tape := localAt (scalarAt (.inl (.inr (.inl .x))))
def scalarMod : Tape := localAt (scalarAt (.inr (.inr .modulus)))
def scalarAcc : Tape := localAt (scalarAt (.inr (.inr .base)))
def productMod : Tape := localAt (productAt (.inl (.inr false)))
def rationalMod : Tape := localAt (rationalAt (.inr ()))

def rationalView : Tape := localAt (rationalAt (.inl (.inl (.inr ReachedSignedViewArchiveCm.fieldAt))))
def rationalViewFlag : Tape := localAt (rationalAt (.inl (.inl (.inr (.inl (.inl .second))))))
def rationalEval : Tape := localAt (rationalAt (.inl (.inr (.inr (.inl .x)))))
def rationalEvalFlag : Tape := localAt (rationalAt (.inl (.inr (.inr (.inl .second)))))

@[expose] def rowsContext : Tape := producerAt (.inr (.inl (.inl .ctx)))
@[expose] def peelContext : Tape := workerAt (.inl (.inl (.inl (.inr (.inl (.inl .ctx))))))
@[expose] def peelFlag : Tape := workerAt (.inl (.inl (.inr (.inl .second))))
@[expose] def parityFlag : Tape := workerAt (.inl (.inr (.inl .second)))

@[expose] def sparseAt (p : ExpandedSparseCm.Tape) : Tape :=
  localAt (.inl (.inr (.inr (.inr (.inl p)))))
@[expose] def sparseHeader : Tape := sparseAt (.inl SparseDimensionMountCm.survey)

@[expose] def publicAt (p : Tape) : Full := .inl (.inl p)
private def scratch (p : Pair.Port) : Full := .inr p
private def projection : ResidentTreeProjectionCm.Tape→Full
  | .inl p=>scratch p
  | .inr false=>.inl (.inr ())
  | .inr true=>publicAt queryWidth
private def project := injection projection (by
  rintro (a|a) (b|b) h
  · cases h; rfl
  · cases b <;> cases h
  · cases a <;> cases h
  · cases a <;> cases b <;> cases h <;> rfl)

private def copy (i j : Tape) (apart : i≠j) := Block.copy (publicAt i) (publicAt j)
  (fun h=>apart (Sum.inl.inj (Sum.inl.inj h)))
private def width := project.subcall (ResidentTreeProjectionCm.block [false,true,false])
private def copyPad := Block.copy (publicAt original) (scratch .arg) (by nofun)
private def padPort (one : Bool) : Bool→Full
  | false=>scratch .arg
  | true=>publicAt (if one then scalarAcc else queryZeros)
private def padLink (one : Bool) := injection (padPort one) (by
  intro i j h; cases i <;> cases j <;> cases h <;> rfl)
private def pad (one : Bool) := (padLink one).subcall PrePad.block
private def seedOne := Order.Control.one (fun (_ : View Full Cell) p=>
  if p=publicAt scalarAcc then .push (.bit true) else .stay)

private def setCell (dst : Tape) (c : Cell) := Order.Control.one (fun (_ : View Full Cell) p=>
  if p=publicAt dst then .push c else .stay)
private def pushAll (dst : Tape) : List Cell→Block Full
  | []=>Order.Control.one (fun _ _=>.stay)
  | c::cs=>(pushAll dst cs).seq (setCell dst c)

def constant : Block Full :=
  let a := (setCell rowsContext (.bit true)).seq (setCell peelContext (.bit true))
  let b := a.seq (setCell peelFlag (.bit true))
  let c := b.seq (setCell parityFlag (.bit true))
  let d := c.seq (setCell rationalView (.bit true))
  let e := d.seq (setCell rationalViewFlag (.bit true))
  let f := e.seq (setCell rationalEval (.bit true))
  let g := f.seq (setCell rationalEvalFlag (.bit true))
  let h := g.seq (setCell queryContext (.bit true))
  h.seq (pushAll sparseHeader (tape (Survey.state .nil 0 0)))

def numeric :=
  let a := (width.seq (copy queryWidth tableWidth (by nofun))).seq (copy queryWidth scalarWidth (by nofun))
  let b := (a.seq copyPad).seq (pad false)
  let c := b.seq (copy queryZeros regroupZeros (by nofun))
  let d := ((c.seq copyPad).seq seedOne).seq (pad true)
  let e := d.seq (copy original scalarMod (by nofun))
  let f := e.seq (copy original productMod (by nofun))
  f.seq (copy original rationalMod (by nofun))

def block : Block Port := BitTape.Mod.Mount.hide (numeric.seq constant)

theorem width_packet (N k : ℕ) (f : T) :
    RunBandPlanCm.follow [false,true,false] (CofinalCRTResidentContextsCm.output N N.size k f)=num N.size := by rfl

theorem fixed_width (N : ℕ) : Compact.bin N=Pick.Scalar.num N.size N := by
  rw [Compact.bin,Pick.Scalar.num,BitTape.Mod.Update.low_eq]

theorem zero_width (N : ℕ) :
    bits (BitXHeap.encode N.size 0)=Tickets.template N.size ∧
    bits (BitXHeap.encode N.size 0)=bits (low 0 N.size) := by
  exact ⟨by rw [Verify.encode_zero,Tickets.template],by rw [BitTape.Mod.Update.low_eq]⟩

end CofinalWinningRecoveryBootCm

#print axioms CofinalWinningRecoveryBootCm.width_packet
#print axioms CofinalWinningRecoveryBootCm.fixed_width
#print axioms CofinalWinningRecoveryBootCm.zero_width
