/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddRuleWordsCm
public import ReachedNarrowPairRuleFramesCm
public import BitYReconstructArchiveLists
public import Batteries.Tactic.OpenPrivate
import all BitYReconstructArchiveLists
public import PairedBandSubstitutionCm
import all PairedBandSubstitutionCm
public import PhysicalSignedPeelingCm
import all PhysicalSignedPeelingCm

public section

/-! Encode one source and its exact matched archive list as one signed
rule. The next ordinal advances by the number of archives emitted. -/
noncomputable section
namespace ReachedNarrowMultiRuleFramesCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (width)
open BandArchiveRationalParityCm (Archive)
open BitTape.Private.Log (wordTree)
open SignedPeelingSubstitutionCm (Entry)
open PhysicalSignedPeelingCm (StampedAtom atomTree)
open OrderedPhysicalPeelCm (Rule)
open Wave3GCRTArchiveCorrection (atom)
open InitialMainSignedRowCm (wordFee)
open BitYReconstructEncounter (arith pairCode pair_run)
open BitYPrivate (listTree)
open BitYFeasible (Fast Small)
open private stampWord stamp_word from PairedBandSubstitutionCm
open private config from PhysicalSignedPeelingCm

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8300000
set_option synthInstance.maxSize 149000

structure Multi where
  source : Archive
  bulk : List Archive

@[expose] def Multi.archives (r : Multi) := r.source::r.bulk

@[expose] def Multi.certificate (r : Multi) : PrivateCompletionMaskCm.Certificate :=
  (r.source.parent,listTree Archive.tree r.archives)

@[expose] def Multi.raw (r : Multi) := PrivateCompletionDictionaryCm.record r.certificate

@[expose] def Multi.rule (r : Multi) (i : ℕ) : Rule StampedAtom :=
  NarrowOddRuleWordsCm.rule i r.source r.bulk

private def wordsBody : T :=
  let xs := T.arg.fst
  let i := T.arg.snd
  let later := T.app .self (xs.snd.mk (T.app succCode i))
  T.branch xs (.literal .nil) (stampWord xs.fst i later)

@[expose] def wordsFee : ℕ→List Archive→ℕ
  | _,[] => 8
  | i,a::rest => wordsFee (i+1) rest + wordFee a.field 1 [atom a] + 15*i.size + 115

private theorem words_run (xs : List Archive) (i : ℕ) (cap : T) :
    Within wordsBody (TreeIO.frame wordsBody (.pair (listTree Archive.tree xs) (num i)) cap)
      (PhysicalSignedPeelingCm.wordTree atomTree (NarrowOddRuleWordsCm.words i xs)) (wordsFee i xs) := by
  induction xs generalizing i with
  | nil =>
    have x : Within T.arg (TreeIO.frame wordsBody (.pair .nil (num i)) cap)
        (.pair .nil (num i)) 2 := .arg
    exact (x.left.no Within.literal).mono (by simp [wordsFee])
  | cons a xs ih =>
    let e := TreeIO.frame wordsBody (.pair (listTree Archive.tree (a::xs)) (num i)) cap
    have x : Within T.arg e (.pair (.pair a.tree (listTree Archive.tree xs)) (num i)) 2 := .arg
    have next := BitYPre.succ_apply x.right
    have later := Within.app Within.self (x.left.right.mk next) (ih (i+1))
    have addHead := stamp_word x.left.left x.right later
    have h := x.left.yes (a := .literal .nil) addHead
    have h' : Within wordsBody e
        (PhysicalSignedPeelingCm.wordTree atomTree
          (InitialMainSignedRowCm.terms a.field i 1 (atom a) ++
            NarrowOddRuleWordsCm.words (i+1) xs))
        (wordsFee (i+1) xs + wordFee a.field 1 [atom a] + 15*i.size + 115) := by
      simpa only [wordsBody] using h.mono (by omega)
    simpa only [NarrowOddRuleWordsCm.words,wordsFee] using h'

private def ruleCode : T :=
  let raw := T.arg.fst
  let key := pairCode (.literal (num 1)) raw.fst
  let word := T.app (T.lam wordsBody) (raw.snd.mk T.arg.snd)
  key.mk word

private def nextCode : T :=
  let count := BitYReconstructArchive.lengthCode T.arg.fst.snd
  T.app (T.app addCode T.arg.snd) count

@[expose] def ruleFee (i : ℕ) (r : Multi) := wordsFee i r.archives + arith r.source.parent.size + 100

@[expose] def nextFee (i : ℕ) (r : Multi) :=
  BitYReconstructArchive.unitCost r.archives.length.size*(r.archives.length+1)+
    15*i.size+64*r.archives.length.size+45

private theorem counted (i : ℕ) (r : Multi) (cap : T) :
    Within ruleCode (.pair (.pair r.raw (num i)) cap)
      (OrderedPhysicalPeelCm.ruleTree atomTree (r.rule i)) (ruleFee i r) := by
  let e := T.pair (.pair r.raw (num i)) cap
  have x : Within T.arg e (.pair r.raw (num i)) 2 := .arg
  have archive : Within T.arg.fst.snd e (listTree Archive.tree r.archives) 4 := x.left.right
  have q : Within T.arg.fst.fst e (num r.source.parent) 4 := x.left.left
  have key := pair_run (W:=r.source.parent.size) (Within.literal (y:=num 1)) q
    ((by decide : (1:ℕ).size ≤ 2).trans (by omega)) (by omega)
  have term := Within.app Within.lam (archive.mk x.right) (words_run r.archives i e)
  have out := key.mk term
  unfold ruleCode OrderedPhysicalPeelCm.ruleTree config Multi.rule NarrowOddRuleWordsCm.rule
  simpa only [LiteralPublicRational.code,RetainedColumnCodes.rational,Multi.archives] using
    out.mono (by unfold ruleFee; omega)

private theorem list_repr (xs : List Archive) :
    RL (fun (a : Archive) t=>t=a.tree) xs (listTree Archive.tree xs) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => exact ⟨a.tree,listTree Archive.tree rest,rfl,rfl,ih⟩

private theorem counted_next (i : ℕ) (r : Multi) (cap : T) :
    Within nextCode (.pair (.pair r.raw (num i)) cap) (num (i+r.archives.length)) (nextFee i r) := by
  let e := T.pair (.pair r.raw (num i)) cap
  have x : Within T.arg e (.pair r.raw (num i)) 2 := .arg
  have archive : Within T.arg.fst.snd e (listTree Archive.tree r.archives) 4 := x.left.right
  have count := BitYReconstructArchive.length_run (list_repr r.archives) archive
  exact (BitYPre.add_apply x.right count).mono (by unfold nextFee; omega)

structure Item where
  pos : ℕ
  multi : Multi

@[expose] def Item.raw (j : Item) := j.multi.raw
@[expose] def Item.ctx (j : Item) := num j.pos
@[expose] def Item.next (j : Item) := num (j.pos+j.multi.archives.length)
@[expose] def Item.tree (j : Item) := OrderedPhysicalPeelCm.ruleTree atomTree (j.multi.rule j.pos)
@[expose] def Item.out (j : Item) := segment j.tree
@[expose] def Item.room (j : Item) :=
  width j.raw+width j.ctx+width j.next+width j.tree+ruleFee j.pos j.multi+nextFee j.pos j.multi+3

private theorem packer : Emits Item.raw Item.ctx Item.room Item.out Item.next := by
  let input := fun j : Item=>T.pair j.raw j.ctx
  have tree : Fast input Item.room Item.tree :=
    ⟨ruleCode,_, Small.scale.mono (fun j=>by unfold Item.room; omega),fun j cap=>counted j.pos j.multi cap⟩
  have next : Fast input Item.room Item.next :=
    ⟨nextCode,_, Small.scale.mono (fun j=>by unfold Item.room; omega),fun j cap=>counted_next j.pos j.multi cap⟩
  exact (Survey.segment_fast tree (Small.scale.mono (fun j=>by unfold Item.room; omega))).pair next

@[expose] def certificates (xs : List Multi) := PrivateCompletionDictionaryCm.frames (xs.map Multi.certificate)

@[expose] def rules : ℕ→List Multi→List (Rule StampedAtom)
  | _,[]=>[]
  | i,r::rest=>r.rule i :: rules (i+r.archives.length) rest

@[expose] def Fits (M : ℕ) : ℕ→List Multi→Prop
  | _,[]=>True
  | i,r::rest=>(Item.mk i r).room ≤ M ∧ Fits M (i+r.archives.length) rest

def block := Walk.block packer.code
def price (M n : ℕ) := Walk.price packer.code (packer.fee M) n
@[expose] def count (xs : List Multi) := (xs.map fun r=>r.archives.length).sum

theorem format {M i : ℕ} (xs : List Multi) (fits : Fits M i xs) :
    block.Exec (Walk.place (certificates xs) (num i) [])
      (Walk.place (OrderedPhysicalPeelCm.frames atomTree (rules i xs)) (num (i+count xs)) [])
      (price M xs.length) := by
  apply Walk.Rounds.exec
  induction xs generalizing i with
  | nil => simpa [certificates,PrivateCompletionDictionaryCm.frames,batch,rules,count,
      OrderedPhysicalPeelCm.frames] using Walk.Rounds.stop (num i)
  | cons r rest ih =>
    let j : Item := ⟨i,r⟩
    have room : j.room ≤ M := fits.1
    have out : j.out.length ≤ M := by
      simp only [Item.out,Packing.segment,List.length_append,TreeIO.tape_len,List.length_singleton]
      unfold Item.room at room
      omega
    have a := packer.step j room (by unfold Item.room at room; omega)
      (by unfold Item.room at room; omega) (by unfold Item.room at room; omega) out
    have b := ih (i:=i+r.archives.length) fits.2
    simpa only [certificates,PrivateCompletionDictionaryCm.frames,PrivateCompletionDictionaryCm.records,
      batch,List.map_cons,List.flatMap_cons,List.length_cons,List.sum_cons,rules,OrderedPhysicalPeelCm.frames,j,
      Item.raw,Multi.raw,Item.ctx,Item.next,Item.out,Item.tree,count,Nat.add_assoc]
      using Walk.Rounds.step a b

end ReachedNarrowMultiRuleFramesCm

#print axioms ReachedNarrowMultiRuleFramesCm.format
