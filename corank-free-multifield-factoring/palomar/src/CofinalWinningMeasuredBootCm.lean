/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMeasuredRadixBootCm
public import ResidentTreeProjectionCm
public import TreeNumericPortCm
public import Batteries.Tactic.OpenPrivate
public import CofinalWinningRecoveryBootCm
import all CofinalWinningRecoveryBootCm

public section

/-! Use the measured radix template from the stock survey. The scalar
and product registers still use the original modulus bit width, and
`scalarAcc` is seeded from the resident Stage-1 shared class norm `I.a`
(`model.left.right.left.left = num I.a`, padded to width `N.size` via
`PrePad.block`) rather than hardcoding `1`. -/
noncomputable section
namespace CofinalWinningMeasuredBootCm

open BitTape BitXCode
open ExpandedRadixRecoveryCm (injection)
open CofinalPrepareReceiptsCm (Tape)
open CofinalWinningRecoveryBootCm (Port Full original scalarWidth scalarAcc scalarMod productMod rationalMod)
open CofinalWinningRecoveryBootCm (publicAt constant)
open private scratch copyPad pad copy from CofinalWinningRecoveryBootCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9200000
set_option synthInstance.maxSize 175000

local instance : DecidableEq Full := Classical.decEq _

/-- Resident Stage-1 shared-boot tape holding `TreeIO.tape (PrivateSharedBootCm.model ctx caps I)`,
whose subtree along `[false, true, false, false]` is `num I.a = num (canonPair startClass).a`. -/
@[expose] def seedSource : Tape :=
  .inr (.inl (.inl (.inl (CofinalMainSignedMountCm.capPort (.inl (.inl (.inl .boot)))))))

private def select : ResidentTreeProjectionCm.Tape → Full
  | .inl p => scratch p
  | .inr false => .inl (.inr ())
  | .inr true => publicAt scalarWidth
private def link := injection select (by
  rintro (i | i) (j | j) h
  · cases h; rfl
  · cases j <;> cases h
  · cases i <;> cases h
  · cases i <;> cases j <;> cases h <;> rfl)

private def seedSelect : ResidentTreeProjectionCm.Tape → Full
  | .inl p => scratch p
  | .inr false => publicAt seedSource
  | .inr true => publicAt scalarAcc
private def seedLink := injection seedSelect (by
  rintro (i | i) (j | j) h
  · cases h; rfl
  · cases j <;> cases h
  · cases i <;> cases h
  · cases i <;> cases j <;> cases h <;> rfl)

private def decodeSeedPort : Pair.Port → Full
  | .first => publicAt scalarAcc
  | p => scratch p
private def decodeSeedLink := injection decodeSeedPort (by
  intro i j h
  cases i <;> cases j <;> first | rfl | cases h)

private def width := link.subcall (ResidentTreeProjectionCm.block [false, true, false])
private def seedProject := seedLink.subcall (ResidentTreeProjectionCm.block [false, true, false, false])
private def moveSeed := Block.move (publicAt scalarAcc) (scratch .x) (by nofun)
private def decodeSeed := decodeSeedLink.subcall (TreeNumericPortCm.block false)
private def clearSeed := Block.clear (scratch .x)

private def inner :=
  ((((((((((width.seq seedProject).seq moveSeed).seq decodeSeed).seq clearSeed).seq copyPad).seq (pad true)).seq
    (copy original scalarMod (by nofun))).seq (copy original productMod (by nofun))).seq
    (copy original rationalMod (by nofun))).seq constant)

def scalar : Block Port := BitTape.Mod.Mount.hide inner

def block : Block Port := CofinalMeasuredRadixBootCm.block.seq scalar

theorem preserves_choice {m a b : Store Port Cell} {x y : ℕ}
    (radix : CofinalMeasuredRadixBootCm.block.Exec m a x) (legacyScalar : scalar.Exec a b y) :
    block.Exec m b (x + 1 + y) := radix.seq legacyScalar

end CofinalWinningMeasuredBootCm

#print axioms CofinalWinningMeasuredBootCm.preserves_choice
