/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateRecipeResetPortsCm
public import ResidentRecipeKeyCm
public import ResidentRecipeStemCm

public section

/-! Measured field reset steps. Only the descriptor reader advances
the job tape. Every step preserves the live solver and archive. -/
noncomputable section
namespace PrivateRecipeResetStepsCm

open BitTape BitXCode BitTape.Order
open TreeIO (tape)
open BitTape.PreHit.Main.Loader (Reg)
open PrivateMixedRecoveryQueueCm (Tape)
open PrivateRecipeResetPortsCm
open ReachedResidentRecipeWireCm (Request wire)
open ExpandedRadixRecoveryCm (injection)

set_option maxRecDepth 37000
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 100000

local instance : DecidableEq Tape := Classical.decEq _
local instance : DecidableEq ResidentRecipeReadCm.Tape := Classical.decEq _

private theorem absent {I : Type} (l : Link I Tape) (p : Tape) (h : l.fromSlot p=none)
    (i : I) : l.toSlot i≠some p := fun yes=>by rw [l.forward i p yes] at h; cases h

private theorem changed_reverse (c : Context) (s : Scratch) (next : List Cell)
    (p : Tape) (h : p≠reverseId) :
    store c s p=store c {s with reverseId:=next} p := by
  rcases p with (live|((v|b)|stage))|u
  · rfl
  · cases v with
    | inl _ => rfl
    | inr e => cases e <;> first | rfl | exact (h rfl).elim
  · cases b <;> rfl
  · rfl
  · cases u; rfl

private theorem changed_field (c : Context) (s : Scratch) (next : List Cell)
    (p : Tape) (h : p≠fieldId) :
    store c s p=store c {s with field:=next} p := by
  rcases p with (live|((v|b)|stage))|u
  · rfl
  · cases v with
    | inl _ => rfl
    | inr e => cases e <;> first | rfl | exact (h rfl).elim
  · cases b <;> rfl
  · rfl
  · cases u; rfl

private theorem changed_unit (c : Context) (s : Scratch) (next : List Cell)
    (p : Tape) (h : p≠unitAt) :
    store c s p=store c {s with unit:=next} p := by
  rcases p with (live|((view|b)|(_|(_|(_|(add|r))))))|u
  · rfl
  · rfl
  · cases b <;> rfl
  · rfl
  · rfl
  · rfl
  · cases add <;> first | rfl | exact (h rfl).elim
  · cases r <;> rfl
  · cases u; rfl

private theorem changed_low (c : Context) (s : Scratch) (next : List Cell)
    (p : Tape) (h : p≠lowAt) :
    store c s p=store c {s with low:=next} p := by
  rcases p with (live|((view|b)|(_|(_|(_|(add|r))))))|u
  · rfl
  · rfl
  · cases b <;> rfl
  · rfl
  · rfl
  · rfl
  · cases add <;> first | rfl | exact (h rfl).elim
  · cases r <;> rfl
  · cases u; rfl

@[expose] def read := readLink.subcall ResidentRecipeReadCm.block
@[expose] def readCost (q : Request) := (wire q).length+4+1+Field.initPrice q.r.modulus q.r.ownLeading

theorem read_exec (c : Context) (s : Scratch) (q : Request) (rest : List Cell)
    (input : s.descriptor=ResidentRecipeReadCm.start q rest []) :
    read.Exec (store c s) (store c {s with descriptor:=ResidentRecipeReadCm.ready q rest []}) (readCost q) := by
  have mounted := ResidentRecipeReadCm.mounted q rest []
  rw [←input] at mounted
  exact readLink.subrun mounted
    (fun i=>(read_store c s i).symm)
    (fun i=>(read_store c {s with descriptor:=ResidentRecipeReadCm.ready q rest []} i).symm)
    (by
      intro p h
      apply descriptor_changes
      intro i same
      exact (absent readLink p h i (congrArg some same.symm)).elim)

@[expose] def replay := replayLink.subcall (FieldConfigReplayCm.block (List.finRange 32))
@[expose] def replayCost (s : Scratch) := FieldConfigReplayCm.price (fun i=>ResidentRecipeReadCm.configSource i s.descriptor)
  (List.finRange 32)

theorem replay_exec (c : Context) (s : Scratch) (q : Request) (rest : List Cell)
    (ready : s.descriptor=ResidentRecipeReadCm.ready q rest [])
    (blank : ∀ i, s.cfg i=[]) :
    replay.Exec (store c s) (store c {s with cfg:=q.r.config}) (replayCost s) := by
  let live := fun i=>ResidentRecipeReadCm.configSource i s.descriptor
  have cp := FieldConfigReplayCm.exec live s.cfg (List.finRange 32) (List.nodup_finRange 32) (fun i _=>blank i)
  have completed : FieldConfigReplayCm.result live s.cfg (List.finRange 32)=q.r.config := by
    funext i
    simp [FieldConfigReplayCm.result,live,ready,ResidentRecipeReadCm.configuration,ResidentRecipeReadCm.cfg]
  rw [completed] at cp
  exact replayLink.subrun cp
    (by rintro (i|i); exact (read_store c s _).symm; exact (cfg_store c s i).symm)
    (by
      rintro (i|i)
      · exact (read_store c {s with cfg:=q.r.config} _).symm
      · exact (cfg_store c {s with cfg:=q.r.config} i).symm)
    (by
      intro p h
      apply cfg_changes
      intro i same
      exact (absent replayLink p h (.inr i) (congrArg some same.symm)).elim)

@[expose] def makeStem := stemLink.subcall ResidentRecipeStemCm.block

theorem stem_exec (c : Context) (s : Scratch) (q : Request) (rest : List Cell)
    (rows : List PostPeelSignedArchiveCm.SignedRow) (reply : Pick.Answer)
    (ready : s.descriptor=ResidentRecipeReadCm.ready q rest []) (empty : s.stemTemp=[] ∧ s.stem=[]) :
    makeStem.Exec (store c s)
      (store c {s with stem:=(SignedFieldPacketWriterCm.stem (q.r.packet rows reply)).reverse})
      (ResidentRecipeStemCm.price s.descriptor) := by
  have built := ResidentRecipeStemCm.reached s.descriptor
  have same : ResidentRecipeStemCm.cells s.descriptor=(SignedFieldPacketWriterCm.stem (q.r.packet rows reply)).reverse :=
    ready.symm ▸ ResidentRecipeStemCm.exact q rest [] rows reply
  rw [same] at built
  apply stemLink.subrun built
  · rintro (i|b)
    · exact (read_store c s i).symm
    · cases b
      · exact empty.1.symm
      · exact empty.2.symm
  · rintro (i|b)
    · exact (read_store c {s with stem:=(SignedFieldPacketWriterCm.stem (q.r.packet rows reply)).reverse} i).symm
    · cases b
      · exact empty.1.symm
      · rfl
  · intro p h
    apply cfg_stem_changes
    intro samePort
    exact absent stemLink p h (.inr true) (congrArg some samePort.symm)

@[expose] def keyAt := readPort (.inl .key)
private def keyPort : Bool→Tape | false=>keyAt | true=>reverseId
private def keyLink := injection keyPort (by rintro (_|_) (_|_) h <;> cases h <;> rfl)

def decodeKey := keyLink.subcall ResidentRecipeKeyCm.reverse
@[expose] def noKey (s : Store ResidentRecipeReadCm.Tape Cell) : Store ResidentRecipeReadCm.Tape Cell :=
  fun i=>if i=.inl .key then [] else s i

theorem key_exec (c : Context) (s : Scratch) (q : Request) (rest : List Cell)
    (ready : s.descriptor=ResidentRecipeReadCm.ready q rest []) (blank : s.reverseId=[]) :
    decodeKey.Exec (store c s)
      (store c {s with descriptor:=noKey s.descriptor,reverseId:=(tape (num q.r.field)).reverse})
      (ResidentRecipeKeyCm.work (BitXHeap.encode q.r.field.size q.r.field)) := by
  let inter : Scratch := {s with descriptor:=noKey s.descriptor}
  have actual : s.descriptor (.inl .key)=bits (Pick.Content.nat.put q.r.field) := by rw [ready]; rfl
  exact keyLink.subrun (ResidentRecipeKeyCm.read q.r.field [] []) (by
    intro i
    cases i
    · change bits (Pick.Content.nat.put q.r.field)++[] = s.descriptor (.inl .key)
      simpa only [List.append_nil] using actual.symm
    · exact blank.symm) (by
      intro i
      cases i
      · change []=noKey s.descriptor (.inl .key)
        simp [noKey]
      · exact List.append_nil _) (by
      intro p h
      have neqKey : p≠keyAt := fun eq=>absent keyLink p h false (congrArg some eq.symm)
      have neqReverse : p≠reverseId := fun eq=>absent keyLink p h true (congrArg some eq.symm)
      have a : store c s p=store c inter p := by
        apply descriptor_changes
        intro i e
        have off : i≠.inl .key := by
          intro k
          subst i
          exact neqKey e
        simp [noKey,off]
      exact a.trans (changed_reverse c inter _ p neqReverse))

private def fieldPort : Bool→Tape | false=>reverseId | true=>fieldId
private def fieldLink := injection fieldPort (by rintro (_|_) (_|_) h <;> cases h <;> rfl)
def turnKey := fieldLink.subcall PrivateRowChronologyCm.flush

theorem key_turned (c : Context) (s : Scratch) (k : ℕ)
    (rev : s.reverseId=(tape (num k)).reverse) (empty : s.field=[]) :
    turnKey.Exec (store c s) (store c {s with reverseId:=[],field:=tape (num k)}) ((tape (num k)).length+1) := by
  have ran := PrivateRowChronologyCm.flush_exec (tape (num k)) []
  rw [List.append_nil] at ran
  exact fieldLink.subrun ran (by intro i; cases i; exact rev.symm; exact empty.symm)
    (by intro i; cases i <;> rfl) (by
      intro p h
      have notRev : p≠reverseId := fun e=>absent fieldLink p h false (congrArg some e.symm)
      have notField : p≠fieldId := fun e=>absent fieldLink p h true (congrArg some e.symm)
      exact (changed_reverse c s [] p notRev).trans (changed_field c {s with reverseId:=[]} _ p notField))

@[expose] def copyUnit := Block.copy (cfgAt 3) unitAt (by nofun)
@[expose] def copyLow := Block.copy (cfgAt 2) lowAt (by nofun)

theorem unit_exec (c : Context) (s : Scratch) (blank : s.unit=[]) :
    copyUnit.Exec (store c s) (store c {s with unit:=s.cfg 3}) (3*(s.cfg 3).length+4) :=
  Block.copy_exec (cfgAt 3) unitAt (by nofun) rfl blank rfl (changed_unit c s _)

theorem low_exec (c : Context) (s : Scratch) (blank : s.low=[]) :
    copyLow.Exec (store c s) (store c {s with low:=s.cfg 2}) (3*(s.cfg 2).length+4) :=
  Block.copy_exec (cfgAt 2) lowAt (by nofun) rfl blank rfl (changed_low c s _)

@[expose] def keepJobs : ResidentRecipeReadCm.Tape→Bool
  | .inl .src=>true
  | _=>false
@[expose] def cleanup := readLink.subcall (Sweep.program keepJobs)

theorem cleaned (c : Context) (s : Scratch) (cap : ℕ)
    (size : ∀ i, keepJobs i=false → (s.descriptor i).length≤cap) :
    cleanup.Exec (store c s) (store c {s with descriptor:=Sweep.retain keepJobs s.descriptor}) (cap+1) := by
  exact readLink.subrun (Sweep.exec keepJobs s.descriptor cap size)
    (fun i=>(read_store c s i).symm)
    (fun i=>(read_store c {s with descriptor:=Sweep.retain keepJobs s.descriptor} i).symm)
    (by
      intro p h
      apply descriptor_changes
      intro i same
      exact (absent readLink p h i (congrArg some same.symm)).elim)

end PrivateRecipeResetStepsCm

#print axioms PrivateRecipeResetStepsCm.replay_exec

#print axioms PrivateRecipeResetStepsCm.key_turned
