/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateRecipeResetStepsCm
import all PrivateRecipeResetPortsCm
import all SignedFieldWordRouteCm
import all LedgerSelectedRowsCm

public section

/-! Execute the loader callback on the native recipe head. The same
signed archive, validated reply and accumulated packet tail remain live. -/
noncomputable section
namespace PrivateRecipeResetCm

open BitTape BitXCode BitTape.Order
open TreeIO (tape)
open PrivateMixedSignedHandoffCm (Loader)
open PrivateMixedRecoveryQueueCm (Tape bank)
open PrivateRecipeResetPortsCm (Context Scratch store readPort cfgAt viewFlag keepInitial)
open PrivateRecipeResetStepsCm
open ReachedResidentRecipeWireCm (Request wire)

set_option maxRecDepth 37000
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 100000

@[expose] def localArchive : Loader := .inl ReachedSignedViewArchiveCm.archiveAt

structure Stable (c : Context) (s : Store Loader Cell) : Prop where
  archive : s localArchive=c.archive
  sparse : ∀ i, s (.inr (.inl i))=c.sparse i

@[expose] def carry (c : Context) (s : Store Loader Cell) (jobs : List Cell) : Store Tape Cell :=
  bank (PrivateMixedSignedHandoffCm.bank c.prod c.sparse s) jobs

@[expose] def onlyJobs (jobs : List Cell) : Store ResidentRecipeReadCm.Tape Cell
  | .inl .src=>jobs
  | _=>[]

private def cold (jobs packets : List Cell) : Scratch := {descriptor:=onlyJobs jobs,packets}

@[expose] def capacityFor {I : Type} [Fintype I] (keep : I→Bool) (s : Store I Cell) :=
  Finset.univ.sup (fun p=>if keep p then 0 else (s p).length)

private theorem capacity_ge {I : Type} [Fintype I] (keep : I→Bool) (s : Store I Cell)
    (p : I) (off : keep p=false) : (s p).length≤capacityFor keep s := by
  have a := Finset.le_sup (f:=fun i=>if keep i then 0 else (s i).length) (Finset.mem_univ p)
  simpa [capacityFor,off] using a

@[expose] def capacity (s : Store Tape Cell) := capacityFor keepInitial s

private def clear := Sweep.program keepInitial
private def armRule (_ : View Tape Cell) : Tape → Cmd Cell
  | .inl (.inr (.inl (.inl (.inl .second)))) => .push (.bit true)
  | .inl (.inr (.inr (.inr (.inr (.inr (.inr .packet)))))) => .push .mark
  | _=>.stay
private def arm := Order.Control.one armRule

def block := ((((((((clear.seq read).seq replay).seq makeStem).seq decodeKey).seq turnKey).seq
  copyUnit).seq copyLow).seq cleanup).seq arm

private theorem swept (c : Context) (before : Store Loader Cell) (h : Stable c before)
    (jobs : List Cell) :
    Sweep.retain keepInitial (carry c before jobs)=
      store c (cold jobs (before ReachedSignedFieldLoadCm.packetAt)) := by
  funext p
  rcases p with (live|((v|b)|(sp|f)))|u
  · rfl
  · rcases v with p|e
    · cases p <;> rfl
    · cases e <;> rfl
  · cases b
    · exact h.archive
    · rfl
  · exact h.sparse sp
  · rcases f with (p|u)|((w|(i|u))|(a|e))
    · cases p with
      | none => rfl
      | some p => cases p <;> rfl
    · cases u; rfl
    · rcases w with ((p|u)|((vo|(i|extra))|copies))
      · cases p <;> rfl
      · cases u; rfl
      · rcases vo with ((p|z)|out)
        · cases p <;> rfl
        · cases z <;> rfl
        · cases out <;> rfl
      · rfl
      · cases extra <;> rfl
      · cases copies <;> rfl
    · rfl
    · cases u; rfl
    · cases a <;> rfl
    · cases e <;> rfl
  · cases u; rfl

private theorem cleared (c : Context) (before : Store Loader Cell) (h : Stable c before)
    (jobs : List Cell) :
    clear.Exec (carry c before jobs) (store c (cold jobs (before ReachedSignedFieldLoadCm.packetAt)))
      (capacity (carry c before jobs)+1) := by
  have e := Sweep.exec keepInitial (carry c before jobs) (capacity (carry c before jobs)) (by
    intro i off
    exact capacity_ge keepInitial (carry c before jobs) i off)
  rw [swept c before h jobs] at e
  exact e

private theorem armed (c : Context) (s : Scratch) :
    arm.Exec (store c s) (store c {s with flag:=.bit true::s.flag,packets:=.mark::s.packets}) 1 := by
  apply Order.Control.exec
  rintro ((live|((v|b)|(sp|f)))|u)
  · rfl
  · rcases v with p|e
    · cases p <;> rfl
    · cases e <;> rfl
  · cases b <;> rfl
  · rfl
  · rcases f with _|(_|(a|e))
    · rfl
    · rfl
    · rfl
    · cases e <;> rfl
  · cases u; rfl

private theorem reset_descriptor (d : Store ResidentRecipeReadCm.Tape Cell) (tail : List Cell)
    (head : d (.inl .src)=tail) : Sweep.retain keepJobs d=onlyJobs tail := by
  funext p
  rcases p with p|p
  · cases p <;> first | rfl | exact head
  · rfl

private def readyScratch {N : ℕ} (q : SelectedSignedFieldPacketCm.Recipe N)
    (rows : List PostPeelSignedArchiveCm.SignedRow) (reply : Pick.Answer) (rest tail : List Cell) : Scratch where
  descriptor := onlyJobs rest
  cfg := q.config
  field := tape (num q.field)
  flag := [.bit true]
  stem := (SignedFieldPacketWriterCm.stem (q.packet rows reply)).reverse
  unit := Stream.word (q.packet rows reply).initial
  low := Stream.word q.modulus
  packets := .mark::tail

private theorem matched {N : ℕ} (c : Context) (q : SelectedSignedFieldPacketCm.Recipe N)
    (rows : List PostPeelSignedArchiveCm.SignedRow) (w : ℕ) (reply : Pick.Answer) (rest tail : List Cell)
    (sealed : c.archive=(PostPeelSignedArchiveCm.stream rows).reverse) :
    store c (readyScratch q rows reply rest tail) =
      carry c (ReachedSignedFieldLoadCm.initial c.sparse q rows w reply tail) rest := by
  funext p
  rcases p with (live|((v|b)|(sp|f)))|u
  · rfl
  · rcases v with p|e
    · cases p <;> rfl
    · cases e <;> rfl
  · cases b
    · exact sealed
    · rfl
  · rfl
  · rcases f with (p|u)|(w|a)
    · cases p with
      | none => rfl
      | some p =>
        cases p <;> simp [store, carry, bank, ReachedSignedFieldLoadCm.initial, ReachedSignedFieldLoadCm.blank,
          ReachedSignedFieldLoadCm.pickerData, SelectedSignedSparseReplyCm.parked, SelectedSignedSparseReplyCm.answer,
          SelectedSignedSparseReplyCm.status, SelectedSignedFieldPacketCm.start, SelectedSignedFieldPacketCm.bank,
          ReachedSignedFieldLoadCm.bank,SelectedSignedSparseReplyCm.bank,PrivateMixedSignedHandoffCm.bank,
          SelectedRationalRootsCm.bank,readyScratch] <;> rfl
    · cases u; rfl
    · rcases w with ((p|u)|((vo|(i|e))|copies))|(i|u)
      · cases p <;> rfl
      · cases u; rfl
      · rcases vo with ((p|z)|out)
        · cases p <;> rfl
        · cases z <;> rfl
        · cases out <;> rfl
      · rfl
      · cases e <;> rfl
      · cases copies <;> rfl
      · rfl
      · cases u; rfl
    · rcases a with p|extra
      · cases p <;> rfl
      · cases extra <;> rfl
  · cases u; rfl

theorem loaded {N : ℕ} (c : Context) (before : Store Loader Cell) (stable : Stable c before)
    (q : SelectedSignedFieldPacketCm.Recipe N) (rows : List PostPeelSignedArchiveCm.SignedRow)
    (w : ℕ) (reply : Pick.Answer) (rest tail : List Cell)
    (sealed : c.archive=(PostPeelSignedArchiveCm.stream rows).reverse)
    (packets : before ReachedSignedFieldLoadCm.packetAt=tail) :
    ∃ paid, block.Exec (carry c before (wire ⟨N,q⟩++rest))
      (carry c (ReachedSignedFieldLoadCm.initial c.sparse q rows w reply tail) rest) paid := by
  let request : Request := ⟨N,q⟩
  let s := cold (wire request++rest) tail
  let d := ResidentRecipeReadCm.ready request rest []
  let readState := {s with descriptor:=d}
  let cfg := {readState with cfg:=q.config}
  let stem := {cfg with stem:=(SignedFieldPacketWriterCm.stem (q.packet rows reply)).reverse}
  let key := {stem with descriptor:=noKey d,reverseId:=(tape (num q.field)).reverse}
  let turned := {key with reverseId:=[],field:=tape (num q.field)}
  let unit := {turned with unit:=q.config 3}
  let low := {unit with low:=q.config 2}
  have a := cleared c before stable (wire request++rest)
  rw [packets] at a
  have blankDescriptor : s.descriptor=ResidentRecipeReadCm.start request rest [] := by
    funext i
    rcases i with i|_
    · cases i <;> rfl
    · rfl
  have b := read_exec c s request rest blankDescriptor
  have c' := replay_exec c readState request rest rfl (fun _=>rfl)
  have d' := stem_exec c cfg request rest rows reply rfl ⟨rfl,rfl⟩
  have e := key_exec c stem request rest rfl rfl
  have f := key_turned c key q.field rfl rfl
  have g := unit_exec c turned rfl
  have h := low_exec c unit rfl
  have clean := cleaned c low (capacityFor keepJobs low.descriptor)
    (capacity_ge keepJobs low.descriptor)
  have unread : low.descriptor (.inl .src)=rest := by
    change noKey d (.inl .src)=rest
    rw [noKey,ite_eq_right (show (Sum.inl PreHit.Main.Loader.Reg.src : ResidentRecipeReadCm.Tape) ≠ .inl .key by nofun)]
    rfl
  rw [reset_descriptor low.descriptor rest unread] at clean
  have finish := armed c {low with descriptor:=onlyJobs rest}
  change arm.Exec (store c {low with descriptor:=onlyJobs rest})
    (store c (readyScratch q rows reply rest tail)) 1 at finish
  rw [matched c q rows w reply rest tail sealed] at finish
  exact ⟨_,((((((((a.seq b).seq c').seq d').seq e).seq f).seq g).seq h).seq clean).seq finish⟩

end PrivateRecipeResetCm

#print axioms PrivateRecipeResetCm.loaded
