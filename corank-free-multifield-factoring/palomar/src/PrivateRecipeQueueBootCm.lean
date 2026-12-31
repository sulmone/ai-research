/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedPrivateRecoveryQueueCm
import all PrivateMixedSignedHandoffCm
import all FieldConfigReplayCm

public section

/-! Initialize the loader's read-only mirrors once from the live solver
and the signed archive before the first native recipe is read. -/
noncomputable section
namespace PrivateRecipeQueueBootCm

open BitTape
open ExpandedRadixRecoveryCm (injection)
open PrivateMixedRecoveryQueueCm (Tape)
open PrivateMixedSignedHandoffCm (Loader Sparse)
open PrivateRecipeResetPortsCm (Context loaderAt)
open PrivateRecipeResetCm (carry Stable localArchive)
open PostPeelSignedArchiveCm (SignedRow)
open SelectedSignedFieldPacketCm (Recipe)

set_option maxRecDepth 37000
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 100000

abbrev Mirror := Option Sparse

local instance : DecidableEq Loader := Classical.decEq _

private def live : Mirror→Tape
  | none=>PrivateMixedRecoveryQueueCm.archiveAt
  | some p=>.inl (.inl (.inr (.inr (.inr (.inl p)))))

private def echo : Mirror→Loader
  | none=>localArchive
  | some p=>.inr (.inl p)

private def port : FieldConfigReplayCm.Tape Mirror→Tape
  | .inl p=>live p
  | .inr p=>loaderAt (echo p)

private def link := injection port (by
  rintro ((_|_)|(_|_)) ((_|_)|(_|_)) h <;> cases h <;> rfl)

private def slots : List Mirror := Finset.univ.toList

@[expose] def blank (tail : List Cell) : Store Loader Cell :=
  fun p=>if p=ReachedSignedFieldLoadCm.packetAt then tail else []

@[expose] def installed (c : Context) (tail : List Cell) : Store Loader Cell
  | .inl (.inr false)=>c.archive
  | .inr (.inl p)=>c.sparse p
  | p=>blank tail p

theorem installed_stable (c : Context) (tail : List Cell) : Stable c (installed c tail) := ⟨rfl,fun _=>rfl⟩

private def resident (c : Context) : Store Mirror Cell
  | none=>c.archive
  | some p=>c.sparse p

def price (c : Context) := FieldConfigReplayCm.price (resident c) slots
def load := link.subcall (FieldConfigReplayCm.block slots)

theorem loaded (c : Context) (jobs tail : List Cell)
    (signed : c.prod PrivateMixedLedgersCm.signedPort=c.archive) :
    load.Exec (carry c (blank tail) jobs) (carry c (installed c tail) jobs) (price c) := by
  have copied := FieldConfigReplayCm.exec (resident c) (fun _=>[]) slots
    (Finset.nodup_toList _) (fun _ _=>rfl)
  have complete : FieldConfigReplayCm.result (resident c) (fun _=>[]) slots=resident c := by
    funext p
    simp [FieldConfigReplayCm.result,slots]
  rw [complete] at copied
  exact link.subrun copied
    (by
      rintro (p|p)
      · cases p
        · exact signed.symm
        · rfl
      · change [] = blank tail (echo p)
        have off : echo p≠ReachedSignedFieldLoadCm.packetAt := by cases p <;> nofun
        simp [blank,off])
    (by
      rintro (p|p)
      · cases p
        · exact signed.symm
        · rfl
      · cases p <;> rfl)
    (by
      rintro ((_|((v|b)|(p|f)))|u) h
      · rfl
      · rfl
      · cases b
        · have active := link.forward (.inr none) (loaderAt localArchive) rfl
          change link.fromSlot (loaderAt localArchive)=none at h
          rw [active] at h
          cases h
        · rfl
      · have active := link.forward (.inr (some p)) (loaderAt (.inr (.inl p))) rfl
        change link.fromSlot (loaderAt (.inr (.inl p)))=none at h
        rw [active] at h
        cases h
      · rfl
      · cases u; rfl)

def block := load.seq ReachedPrivateRecoveryQueueCm.block

theorem reached {N : ℕ} (c : Context) (rs : List (Recipe N)) (rows : List SignedRow)
    (A w : ℕ) (reply : Pick.Answer) (tail : List Cell)
    (signed : c.prod PrivateMixedLedgersCm.signedPort=(PostPeelSignedArchiveCm.stream rows).reverse)
    (sealed : c.archive=(PostPeelSignedArchiveCm.stream rows).reverse)
    (answer : PrivateMixedSparsePortCm.state c.prod c.sparse [] [.bit true] PrivateMixedSparsePortCm.answerPort =
      Validate.binary w reply)
    (status : PrivateMixedSparsePortCm.state c.prod c.sparse [] [.bit true] PrivateMixedSparsePortCm.statusPort =
      [.bit reply.isSome]) :
    ∃ (done : Store Loader Cell) (paid : ℕ),
      block.Exec (carry c (blank tail) (ReachedPrivateRecoveryQueueCm.jobs rs)) (carry c done []) paid ∧
      carry c done [] PrivateMixedRecoveryQueueCm.packetsAt =
        MultiFieldFoldCm.stream (PrivateMixedRecoveryQueueCm.packets rs rows reply)++tail ∧
      carry c done [] PrivateMixedRecoveryQueueCm.archiveAt =
        (PostPeelSignedArchiveCm.stream rows).reverse := by
  have tailTape : installed c tail ReachedSignedFieldLoadCm.packetAt=tail := by
    change (if ReachedSignedFieldLoadCm.packetAt=ReachedSignedFieldLoadCm.packetAt then tail else [])=tail
    simp
  obtain ⟨done,paid,ran,packet,archive,_⟩ := ReachedPrivateRecoveryQueueCm.reached c rs rows A w reply
    (installed c tail) tail (installed_stable c tail) tailTape signed sealed answer status
  exact ⟨done,_,(loaded c _ tail (signed.trans sealed.symm)).seq ran,packet,archive⟩

end PrivateRecipeQueueBootCm

#print axioms PrivateRecipeQueueBootCm.reached
