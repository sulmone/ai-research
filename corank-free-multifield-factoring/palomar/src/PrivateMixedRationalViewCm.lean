/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedSignedRationalArchiveCm
public import PrivateMixedSparsePortCm

public section

/-! Read the sealed signed tape preserved by the live sparse solver.
Keep the original answer for the rational and field selectors. -/
noncomputable section
namespace PrivateMixedRationalViewCm

open BitTape
open PostPeelSignedArchiveCm (SignedRow stream)
open ReachedSignedViewArchiveCm (archiveAt dataAt)

set_option maxRecDepth 33500
set_option maxHeartbeats 5500000

abbrev Live := PrivateMixedSparsePortCm.Port
abbrev Archive := ReachedSignedViewArchiveCm.Tape
abbrev Tape := Live ⊕ Archive
local instance : DecidableEq Live := Classical.decEq _

@[expose] def bank (live : Store Live Cell) (archive : Store Archive Cell) : Store Tape Cell := Sum.elim live archive

private def link : Link Archive Tape where
  toSlot | .inr false => some (.inl PrivateMixedSparsePortCm.recoveryPort) | i => some (.inr i)
  fromSlot
    | .inl i => if i = PrivateMixedSparsePortCm.recoveryPort then some archiveAt else none
    | .inr (.inr false) => none
    | .inr i => some i
  forward := by
    rintro (_|b) i h
    · cases h; rfl
    · cases b
      · cases h; simp [archiveAt]
      · cases h; rfl
  backward := by
    rintro (i|(_|b)) j h
    · by_cases same : i = PrivateMixedSparsePortCm.recoveryPort
      · change (if i = PrivateMixedSparsePortCm.recoveryPort then some archiveAt else none) = some j at h
        rw [ite_eq_left same] at h
        have eq := Option.some.inj h
        subst j
        exact congrArg (fun p => some (Sum.inl p)) same.symm
      · simp [same] at h
    · cases h; rfl
    · cases b <;> cases h; rfl

def block := link.subcall ReachedSignedRationalArchiveCm.block
@[expose] def pickerAt : Tape := .inr dataAt
@[expose] def answerAt : Tape := .inl PrivateMixedSparsePortCm.answerPort
@[expose] def statusAt : Tape := .inl PrivateMixedSparsePortCm.statusPort

private def localState (data : List Cell) :=
  ReachedSignedViewArchiveCm.bank
    (ReachedSignedViewRowCm.start ReachedSignedRationalArchiveCm.privateKey [] []) [] data

def start (live : Store Live Cell) := bank live (localState [])

def prepared (live : Store Live Cell) (rs : List SignedRow) :=
  bank live (localState (ReachedSignedRationalArchiveCm.payload rs))

theorem reached (live : Store Live Cell) (rs : List SignedRow)
    (sealed : live PrivateMixedSparsePortCm.recoveryPort = (stream rs).reverse) :
    block.Exec (start live) (prepared live rs) (ReachedSignedRationalArchiveCm.total rs) := by
  apply link.subrun (ReachedSignedRationalArchiveCm.reached rs)
  · rintro (_|b)
    · rfl
    · cases b; exact sealed.symm; rfl
  · rintro (_|b)
    · rfl
    · cases b; exact sealed.symm; rfl
  · rintro (_|(_|b)) h
    · rfl
    · cases h
    · cases b; rfl; cases h

end PrivateMixedRationalViewCm

#print axioms PrivateMixedRationalViewCm.reached
