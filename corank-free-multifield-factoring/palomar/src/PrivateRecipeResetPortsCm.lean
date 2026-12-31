/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedRecoveryQueueCm
public import ResidentRecipeReadCm
import all SignedFieldWordRouteCm
import all PrivateRadixCompletionCm
import all QualifiedRetainedMainCm
import all PostPeelSignedArchiveCm
import all CappedPrivateFirstBandCm
import all PairedSubstitutionPeelCm

@[expose] public section

/-! The native recipe reader uses the view and field scratch already
on the recovery queue. Its source is the live unread job tape. -/
noncomputable section
namespace PrivateRecipeResetPortsCm

open BitTape BitTape.Order
open PrivateMixedSignedHandoffCm (Producer Sparse Loader)
open PrivateMixedRecoveryQueueCm (Tape jobsAt packetsAt)
open BitTape.PreHit.Main.Loader (Reg)

set_option maxRecDepth 36500
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 100000

local instance : DecidableEq Tape := Classical.decEq _

def loaderAt (p : Loader) : Tape := .inl (.inr p)
def viewAt (p : ReachedSignedViewRowCm.Tape) : Tape := loaderAt (.inl (.inl p))
def fieldAt (p : SelectedSignedFieldPacketCm.Tape) : Tape := loaderAt (.inr (.inr p))
def wordAt (p : SignedFieldWordStreamCm.Tape) : Tape := fieldAt (.inr (.inl p))
def writerAt (p : SignedFieldPacketWriterCm.Tape) : Tape := fieldAt (.inr (.inr p))
def cfgAt (i : Lift.Slot) : Tape := wordAt (.inr (.inl i))
def scratchCfg (i : Lift.Slot) : Tape := wordAt (.inl (.inr (.inl (.inr (.inl i)))))

def fieldId : Tape := viewAt (.inr .field)
def reverseId : Tape := viewAt (.inr .reverse)
def viewFlag : Tape := viewAt (.inl .second)
def stemTemp : Tape := fieldAt (.inl (.inl (some .rows)))
def stemAt : Tape := writerAt (.inr .stem)
def unitAt : Tape := writerAt (.inl .x)
def lowAt : Tape := writerAt (.inl .out)

def readPort : ResidentRecipeReadCm.Tape→Tape
  | .inl .src => jobsAt
  | .inl .key => viewAt (.inr .tmp)
  | .inl .rows => viewAt (.inr .unread)
  | .inl .modulus => viewAt (.inr .pending)
  | .inl .arg => viewAt (.inr .views)
  | .inl .low => viewAt (.inl .x)
  | .inl .lead => viewAt (.inl .arg)
  | .inl .points => viewAt (.inl .first)
  | .inr i => scratchCfg i

theorem readPort_inj : Function.Injective readPort := by
  rintro (a|a) (b|b) h
  · cases a <;> cases b <;> cases h <;> rfl
  · cases a <;> cases h
  · cases b <;> cases h
  · cases h; rfl

def readLink := ExpandedRadixRecoveryCm.injection readPort readPort_inj

def replayPort : FieldConfigReplayCm.Tape Lift.Slot→Tape
  | .inl i=>readPort (ResidentRecipeReadCm.configPort i)
  | .inr i=>cfgAt i

theorem replayPort_inj : Function.Injective replayPort := by
  rintro (a|a) (b|b) h
  · have same := readPort_inj h
    have sameSlot : a=b := by
      unfold ResidentRecipeReadCm.configPort at same
      split_ifs at same <;> first | contradiction | (cases same; simp_all)
    exact congrArg Sum.inl sameSlot
  · change readPort (ResidentRecipeReadCm.configPort a)=cfgAt b at h
    generalize ResidentRecipeReadCm.configPort a=p at h
    cases p with
    | inl r => cases r <;> cases h
    | inr r => cases h
  · change cfgAt a=readPort (ResidentRecipeReadCm.configPort b) at h
    generalize ResidentRecipeReadCm.configPort b=p at h
    cases p with
    | inl r => cases r <;> cases h
    | inr r => cases h
  · cases h; rfl

def replayLink := ExpandedRadixRecoveryCm.injection replayPort replayPort_inj

def stemPort : ResidentRecipeReadCm.Tape ⊕ Bool→Tape
  | .inl i=>readPort i
  | .inr false=>stemTemp
  | .inr true=>stemAt

theorem stemPort_inj : Function.Injective stemPort := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (readPort_inj h)
  · cases a with
    | inl a => cases a <;> cases b <;> cases h
    | inr a => cases b <;> cases h
  · cases b with
    | inl b => cases a <;> cases b <;> cases h
    | inr b => cases a <;> cases h
  · cases a <;> cases b <;> cases h <;> rfl

def stemLink := ExpandedRadixRecoveryCm.injection stemPort stemPort_inj

structure Context where
  prod : Store Producer Cell
  sparse : Store Sparse Cell
  archive : List Cell

structure Scratch where
  descriptor : Store ResidentRecipeReadCm.Tape Cell
  cfg : Lift.Mem := fun _=>[]
  reverseId : List Cell := []
  field : List Cell := []
  flag : List Cell := []
  stemTemp : List Cell := []
  stem : List Cell := []
  unit : List Cell := []
  low : List Cell := []
  packets : List Cell := []

def store (c : Context) (s : Scratch) : Store Tape Cell :=
  let r := fun i=>s.descriptor (.inl i)
  let views := ReachedSignedViewArchiveCm.bank
    (ReachedSignedViewRowCm.bank (Pair.setup (r .low) (r .lead) (r .points) s.flag)
      s.field (r .rows) (r .key) s.reverseId (r .modulus) (r .arg))
    c.archive []
  let work := SignedAtomWordPairCm.bank (fun _=>[])
    (SignedOccurrenceFieldMountCm.bank (fun _=>[])
      (SignedFieldWordRouteCm.bank (fun i=>s.descriptor (.inr i)) [] [] []))
    (SignedWordPairRepeatCm.bank [] [] [] [] 0)
  let words := SignedFieldWordStreamCm.bank work s.cfg []
  let select := SelectedRationalRootsCm.bank
    (fun | some .rows=>s.stemTemp | _=>[]) (fun _=>[])
  let writer := SignedFieldPacketWriterCm.bank (Add.bank s.unit [] s.low) [] [] [] s.stem s.packets
  let stage := SelectedSignedSparseReplyCm.bank c.sparse (SelectedSignedFieldPacketCm.bank select words writer)
  PrivateMixedRecoveryQueueCm.bank
    (PrivateMixedSignedHandoffCm.bank c.prod c.sparse (ReachedSignedFieldLoadCm.bank views stage)) (r .src)

theorem read_store (c : Context) (s : Scratch) (i : ResidentRecipeReadCm.Tape) :
    store c s (readPort i)=s.descriptor i := by
  rcases i with _|_
  · rename_i p
    cases p <;> rfl
  · rfl

theorem cfg_store (c : Context) (s : Scratch) (i : Lift.Slot) :
    store c s (cfgAt i)=s.cfg i := by rfl

theorem descriptor_changes (c : Context) (s : Scratch) (next : Store ResidentRecipeReadCm.Tape Cell)
    (p : Tape) (h : ∀ i, p=readPort i → s.descriptor i=next i) :
    store c s p=store c {s with descriptor:=next} p := by
  rcases p with (live|((v|b)|(sp|f)))|u
  · rfl
  · rcases v with pr|ex
    · cases pr
      · exact h (.inl .low) rfl
      · exact h (.inl .lead) rfl
      · exact h (.inl .points) rfl
      · rfl
    · cases ex
      · rfl
      · exact h (.inl .rows) rfl
      · exact h (.inl .key) rfl
      · rfl
      · exact h (.inl .modulus) rfl
      · exact h (.inl .arg) rfl
  · cases b <;> rfl
  · rfl
  · rcases f with _|((w|(i|u))|_)
    · rfl
    · rcases w with _|((_|(i|_))|_)
      · rfl
      · rfl
      · exact h (.inr i) rfl
      · rename_i e
        cases e <;> rfl
      · rfl
    · rfl
    · cases u; rfl
    · rfl
  · cases u
    exact h (.inl .src) rfl

theorem cfg_changes (c : Context) (s : Scratch) (next : Lift.Mem)
    (p : Tape) (h : ∀ i, p=cfgAt i → s.cfg i=next i) :
    store c s p=store c {s with cfg:=next} p := by
  rcases p with (live|((_|b)|(_|(_|((_|(i|u))|_)))))|u
  · rfl
  · rfl
  · cases b <;> rfl
  · rfl
  · rfl
  · rfl
  · exact h i rfl
  · cases u; rfl
  · rfl
  · cases u; rfl

theorem cfg_stem_changes (c : Context) (s : Scratch) (next : List Cell)
    (p : Tape) (h : p≠stemAt) : store c s p=store c {s with stem:=next} p := by
  rcases p with (live|((_|b)|(_|(_|(_|(_|e))))))|u
  · rfl
  · rfl
  · cases b <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · cases e <;> first | rfl | exact (h rfl).elim
  · cases u; rfl

def keepInitial : Tape→Bool
  | .inr _ => true
  | .inl (.inl _) => true
  | .inl (.inr (.inl (.inr false))) => true
  | .inl (.inr (.inr (.inl _))) => true
  | .inl (.inr (.inr (.inr (.inr (.inr (.inr .packet)))))) => true
  | _ => false

def keepFinal (p : Tape) : Bool :=
  keepInitial p || (decide (∃ i, cfgAt i=p) || decide (p=fieldId ∨ p=stemAt ∨ p=unitAt ∨ p=lowAt))

end PrivateRecipeResetPortsCm

#print axioms PrivateRecipeResetPortsCm.read_store
