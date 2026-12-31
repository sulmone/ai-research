/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetainedSignedMainFramesCm
public import WideQualifiedMaskCm

public section

/-! Select the actual signed Main receipts with the live mixed erasure
mask. The framed row identity and the source mask remain available. -/
noncomputable section
namespace QualifiedRetainedMainCm

open BitTape BitXCode BitTape.Packing
open RetainedSignedMainFramesCm (Entry inputRows retained framed decisions)

set_option maxRecDepth 30000
set_option maxHeartbeats 2900000

abbrev Mask := WideQualifiedMaskCm.Port
abbrev Signed := InitialMainSignedLedgerCm.Port
abbrev Port := (Mask ⊕ Signed) ⊕ CompletedPrivatePrefixCm.Tape

local instance : DecidableEq Port := Classical.decEq _

def bank (mask : Store Mask Cell) (signed : Store Signed Cell)
    (filter : Store CompletedPrivatePrefixCm.Tape Cell) : Store Port Cell :=
  Sum.elim (Sum.elim mask signed) filter

@[expose] def outputPort : Port := .inr .resident
@[expose] def countPort : Port := .inr .count
private def maskSource : Port := .inl (.inl WideQualifiedMaskCm.maskPort)
private def signedSource : Port := .inl (.inr CappedPrivateDescendantBatchCm.descendantPort)

private def filterLink : Link CompletedPrivatePrefixCm.Tape Port where
  toSlot i := some (.inr i)
  fromSlot | .inr i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def copyRows := Block.copy signedSource outputPort (by nofun)
private def copyMask := Block.copy maskSource (.inr .completion) (by nofun)
private def filter := filterLink.drawSub RetainedSignedMainFramesCm.block
def block := (copyRows.seq copyMask).draw.seq filter

@[expose] def fee (xs : List Entry) :=
  (3*(framed (inputRows xs)).length+4+1+(3*(decisions xs).length+4))+1+RetainedSignedMainFramesCm.fee xs

theorem exec (mask : Store Mask Cell) (signed : Store Signed Cell) (xs : List Entry)
    (ledger : signed CappedPrivateDescendantBatchCm.descendantPort = (framed (inputRows xs)).reverse)
    (qualified : mask WideQualifiedMaskCm.maskPort = decisions xs) :
    block.Exec (bank mask signed (CompletedPrivatePrefixCm.bank [] [] [] 0))
      (bank mask signed (RetainedSignedMainFramesCm.output xs)) [] (fee xs) := by
  let raw := (framed (inputRows xs)).reverse
  let active := bank mask signed (CompletedPrivatePrefixCm.bank raw [] [] 0)
  have a := Block.copy_exec signedSource outputPort (by nofun)
    (m:=bank mask signed (CompletedPrivatePrefixCm.bank [] [] [] 0)) (s:=active)
    ledger rfl rfl (by rintro (_|p) h; rfl; cases p <;> first | rfl | exact (h rfl).elim)
  have b := Block.copy_exec maskSource (.inr .completion : Port) (by nofun)
    (m:=active) (s:=bank mask signed (RetainedSignedMainFramesCm.input xs))
    qualified rfl rfl (by rintro (_|p) h; rfl; cases p <;> first | rfl | exact (h rfl).elim)
  have c := filterLink.drawRun (RetainedSignedMainFramesCm.exec xs)
    (m:=bank mask signed (RetainedSignedMainFramesCm.input xs))
    (s:=bank mask signed (RetainedSignedMainFramesCm.output xs))
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h <;> first | rfl | cases h)
  simpa only [block, copyRows, copyMask, filter, fee, List.length_reverse, List.nil_append] using (a.seq b).draw.seq c

theorem aligned (rows : List T) (mask : List Bool) (size : rows.length=mask.length) :
    inputRows (rows.zip mask) = rows ∧ decisions (rows.zip mask) = bits mask ∧
      (retained (rows.zip mask)).length = mask.count true := by
  induction rows generalizing mask with
  | nil =>
    have empty : mask=[] := List.length_eq_zero_iff.mp size.symm
    subst mask
    exact ⟨rfl,rfl,rfl⟩
  | cons row rs ih =>
    cases mask with
    | nil => simp at size
    | cons keep tail =>
      obtain ⟨as, bs, cs⟩ := ih tail (Nat.succ.inj size)
      simp only [inputRows] at as
      simp only [decisions, bits, List.map_map] at bs
      simp only [RetainedSignedMainFramesCm.retained, List.length_map] at cs
      cases keep <;> simp [inputRows, decisions, bits, List.map_map,
        RetainedSignedMainFramesCm.retained, as, bs, cs]

theorem mounted {N : ℕ} (mask : Store Mask Cell) (signed : Store Signed Cell)
    (rows : List (InitialMainSignedLedgerCm.ReachedRow N)) (clean : List Bool) (field lo hi : ℕ)
    (same : rows.length=clean.length)
    (ledger : signed CappedPrivateDescendantBatchCm.descendantPort =
      (batch (InitialMainSignedLedgerCm.ReachedRow.output field lo hi) rows).reverse)
    (qualified : mask WideQualifiedMaskCm.maskPort = bits clean) :
    let original := rows.map (InitialMainSignedLedgerCm.ReachedRow.output field lo hi)
    let entries := original.zip clean
    let done := bank mask signed (RetainedSignedMainFramesCm.output entries)
    block.Exec (bank mask signed (CompletedPrivatePrefixCm.bank [] [] [] 0)) done [] (fee entries) ∧
      done outputPort = (framed (retained entries)).reverse ∧ done countPort = Compact.bin (clean.count true) := by
  intro original entries done
  obtain ⟨frames, maskCells, length⟩ := aligned original clean (by simpa [original] using same)
  have archive : signed CappedPrivateDescendantBatchCm.descendantPort = (framed (inputRows entries)).reverse := by
    rw [frames, ledger]
    simp [framed, original, batch, List.flatMap_map]
  exact ⟨exec mask signed entries archive (by rw [maskCells, qualified]),rfl,congrArg Compact.bin length⟩

end QualifiedRetainedMainCm

#print axioms QualifiedRetainedMainCm.mounted
