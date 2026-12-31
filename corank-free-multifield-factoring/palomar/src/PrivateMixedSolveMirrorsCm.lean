/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedSparsePortCm
public import Batteries.Tactic.OpenPrivate
import all PrivateMixedSparsePortCm

public section

/-! The sparse entry receives the measured count and opaque frame tape
from the actual retained producer. The solver's read aliases stay live. -/
noncomputable section
namespace PrivateMixedSolveMirrorsCm

open BitTape
open PrivateMixedSparsePortCm (Port Producer bank framePort)
open DescendantExpandedSparseCm (Sparse)
open PrivateMixedLedgersCm (countPort)
open private counts frames countEntry frameEntry from PrivateMixedSparsePortCm

set_option maxRecDepth 33000
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 85000

local instance : DecidableEq Port := Classical.decEq _
local instance : DecidableEq DescendantExpandedSparseCm.Count := Classical.decEq _
local instance : DecidableEq DescendantExpandedSparseCm.Frames := Classical.decEq _

private def countCopy := Block.copy (.inl countPort : Port) (.inr countEntry) (by nofun)
private def frameCopy := Block.copy (.inl framePort : Port) (.inr frameEntry) (by nofun)

def block := countCopy.seq frameCopy

@[expose] def pending (prod : Store Producer Cell) (sparse : Store Sparse Cell) (quota ready : List Cell) :
    Store Port Cell :=
  bank prod (DescendantExpandedSparseCm.bank (fun _=>[]) (fun _=>[]) sparse quota ready [])

@[expose] def price (prod : Store Producer Cell) := 3*(prod countPort).length+4+1+(3*(prod framePort).length+4)

theorem mounted (prod : Store Producer Cell) (sparse : Store Sparse Cell) (quota ready : List Cell) :
    block.Exec (pending prod sparse quota ready) (PrivateMixedSparsePortCm.state prod sparse quota ready)
      (price prod) := by
  let mountedCount := bank prod (DescendantExpandedSparseCm.bank (counts prod) (fun _=>[]) sparse quota ready [])
  have a := Block.copy_exec (.inl countPort : Port) (.inr countEntry) (by nofun)
    (m:=pending prod sparse quota ready) (s:=mountedCount) (a:=prod countPort)
    rfl rfl (by simp [mountedCount, bank, DescendantExpandedSparseCm.bank, counts, countEntry]) (by
      rintro (_|(p|q)) off
      · rfl
      · have ne : p≠SuccessfulDescendantMaskCm.cleanCount := fun e=>off (by subst p; rfl)
        simp [mountedCount,pending,bank,DescendantExpandedSparseCm.bank,counts,ne]
      · rcases q with _|(_|(b|u))
        · rfl
        · rfl
        · cases b <;> rfl
        · cases u; rfl)
  have b := Block.copy_exec (.inl framePort : Port) (.inr frameEntry) (by nofun)
    (m:=mountedCount) (s:=PrivateMixedSparsePortCm.state prod sparse quota ready) (a:=prod framePort)
    rfl rfl (by simp [PrivateMixedSparsePortCm.state,bank,DescendantExpandedSparseCm.bank,frames,frameEntry]) (by
      rintro (_|(_|(p|q))) off
      · rfl
      · rfl
      · have ne : p≠DescendantExpandedSparseCm.frameSource := fun e=>off (by subst p; rfl)
        simp [mountedCount,PrivateMixedSparsePortCm.state,bank,DescendantExpandedSparseCm.bank,frames,ne]
      · rcases q with _|(b|u)
        · rfl
        · cases b <;> rfl
        · cases u; rfl)
  exact a.seq b

end PrivateMixedSolveMirrorsCm

#print axioms PrivateMixedSolveMirrorsCm.mounted
