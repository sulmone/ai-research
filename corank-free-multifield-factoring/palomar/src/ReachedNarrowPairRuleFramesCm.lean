/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTArchiveRulesCm
public import Batteries.Tactic.OpenPrivate
public import PairedBandSubstitutionCm
import all PairedBandSubstitutionCm
public import PhysicalSignedPeelingCm
import all PhysicalSignedPeelingCm

public section

/-! Format the actual paired archive certificates with the original
native rule encoder and consecutive signed atom ordinals. -/
noncomputable section
namespace ReachedNarrowPairRuleFramesCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (width)
open BandArchiveRationalParityCm (Archive)
open SignedPeelingSubstitutionCm (Entry value)
open PhysicalSignedPeelingCm (StampedAtom atomTree wordTree)
open OrderedPhysicalPeelCm (Rule)
open ReachedNarrowCRTArchiveRulesCm (rule)
open Wave3GCRTArchiveCorrection (atom)
open InitialMainSignedRowCm (wordFee)
open BitYReconstructEncounter (arith pair_run)
open BitYFeasible (Fast Small)
open private ruleCode stamp_word from PairedBandSubstitutionCm
open private config from PhysicalSignedPeelingCm

set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option synthInstance.maxSize 125000

structure Pair where
  source : Archive
  bulk : Archive

@[expose] def Pair.record (p : Pair) : PrivateCompletionMaskCm.Certificate :=
  (p.source.parent,.pair p.source.tree p.bulk.tree)

@[expose] def Pair.raw (p : Pair) := PrivateCompletionDictionaryCm.record p.record

@[expose] def Pair.rule (p : Pair) (i : ℕ) := ReachedNarrowCRTArchiveRulesCm.rule i p.source p.bulk

@[expose] def fee (i : ℕ) (p : Pair) :=
  wordFee p.source.field 1 [atom p.source]+wordFee p.bulk.field 1 [atom p.bulk]+
    arith p.source.parent.size+15*i.size+210

private theorem counted (i : ℕ) (p : Pair) (cap : T) :
    Within ruleCode (.pair (.pair p.raw (num i)) cap)
      (OrderedPhysicalPeelCm.ruleTree atomTree (p.rule i)) (fee i p) := by
  let env := T.pair (.pair p.raw (num i)) cap
  have x : Within .arg env (.pair p.raw (num i)) 2 := Within.arg
  have a : Within T.arg.fst.snd.fst env p.source.tree 5 := x.left.right.left
  have b : Within T.arg.fst.snd.snd env p.bulk.tree 5 := x.left.right.right
  have q : Within T.arg.fst.fst env (num p.source.parent) 4 := x.left.left
  have idx : Within T.arg.snd env (num i) 3 := x.right
  have key := pair_run (W:=p.source.parent.size) (Within.literal (y:=num 1)) q
    ((by decide : (1:ℕ).size≤2).trans (by omega)) (by omega)
  have bulk := stamp_word b (BitYPre.succ_apply idx)
    (Within.literal (y:=wordTree atomTree []))
  have source := stamp_word a idx bulk
  have step := key.mk source
  have cost : 4*1+4*4+arith p.source.parent.size+
      (5*5+3+(5*5+(3+15*i.size+6)+1+wordFee p.bulk.field 1 [atom p.bulk]+50)+
        wordFee p.source.field 1 [atom p.source]+50)+1 ≤ fee i p := by
    unfold fee
    omega
  unfold ruleCode OrderedPhysicalPeelCm.ruleTree config Pair.rule ReachedNarrowCRTArchiveRulesCm.rule
  simpa only [List.append_nil,LiteralPublicRational.code,RetainedColumnCodes.rational,
    wordTree,BitYPrivate.listTree,List.foldr_nil] using step.mono cost

structure Item where
  pos : ℕ
  pair : Pair

@[expose] def Item.raw (j : Item) := j.pair.raw
@[expose] def Item.ctx (j : Item) := num j.pos
@[expose] def Item.next (j : Item) := num (j.pos+2)
@[expose] def Item.tree (j : Item) := OrderedPhysicalPeelCm.ruleTree atomTree (j.pair.rule j.pos)
@[expose] def Item.out (j : Item) := segment j.tree
@[expose] def Item.room (j : Item) :=
  width j.raw+width j.ctx+width j.next+width j.tree+fee j.pos j.pair+15*j.pos.size+170

private theorem packer : Emits Item.raw Item.ctx Item.room Item.out Item.next := by
  let a := fun s : Item=>T.pair s.raw s.ctx
  have tree : Fast a Item.room Item.tree :=
    ⟨ruleCode,_, Small.scale.mono (fun j=>by unfold Item.room; omega),fun j z=>counted j.pos j.pair z⟩
  have next : Fast a Item.room Item.next := by
    refine ⟨T.app (T.app addCode T.arg.snd) (.literal (num 2)),
      fun j=>3+1+15*j.pos.size+64*(2:ℕ).size+24,?_,?_⟩
    · apply Small.scale.mono
      intro j
      unfold Item.room
      have h : (2:ℕ).size=2 := by decide
      rw [h]
      omega
    · intro j z
      have idx : Within T.arg.snd (.pair (a j) z) (num j.pos) 3 := Within.arg.right
      exact BitYPre.add_apply idx Within.literal
  exact (Survey.segment_fast tree (Small.scale.mono (fun j=>by unfold Item.room; omega))).pair next

@[expose] def certificates (xs : List Pair) := PrivateCompletionDictionaryCm.frames (xs.map Pair.record)

@[expose] def rules (i : ℕ) : List Pair→List (Rule StampedAtom)
  | []=>[]
  | p::ps=>p.rule i :: rules (i+2) ps

@[expose] def Fits (M i : ℕ) : List Pair→Prop
  | []=>True
  | p::ps=>(Item.mk i p).room≤M ∧ Fits M (i+2) ps

def block := Walk.block packer.code
def price (M n : ℕ) := Walk.price packer.code (packer.fee M) n

theorem format {M i : ℕ} (xs : List Pair) (fits : Fits M i xs) :
    block.Exec (Walk.place (certificates xs) (num i) [])
      (Walk.place (OrderedPhysicalPeelCm.frames atomTree (rules i xs)) (num (i+2*xs.length)) [])
      (price M xs.length) := by
  apply Walk.Rounds.exec
  induction xs generalizing i with
  | nil => simpa [certificates,PrivateCompletionDictionaryCm.frames,batch,rules,
      OrderedPhysicalPeelCm.frames] using Walk.Rounds.stop (num i)
  | cons p ps ih =>
    let x : Item := ⟨i,p⟩
    have room : x.room≤M := fits.1
    have out : x.out.length≤M := by
      simp only [Item.out,Packing.segment,List.length_append,TreeIO.tape_len,List.length_singleton]
      unfold Item.room at room
      omega
    have a := packer.step x room (by unfold Item.room at room; omega)
      (by unfold Item.room at room; omega) (by unfold Item.room at room; omega) out
    have b := ih (i:=i+2) fits.2
    simpa only [certificates,PrivateCompletionDictionaryCm.frames,PrivateCompletionDictionaryCm.records,
      batch,List.map_cons,List.flatMap_cons,List.length_cons,rules,OrderedPhysicalPeelCm.frames,x,
      Item.raw,Pair.raw,Item.ctx,Item.next,Item.out,Item.tree,Nat.mul_add,Nat.mul_one,Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using Walk.Rounds.step a b

theorem paid {N k : ℕ} [NeZero N] (F : NativeMixedLedger.Family N k) (i : ℕ) (xs : List Pair)
    (check : ∀ p∈xs,∀ pos,value (ReachedNarrowCRTLiveSquareCm.read F) (p.rule pos).2=F.keyValue (p.rule pos).1) :
    ∀ t∈rules i xs,value (ReachedNarrowCRTLiveSquareCm.read F) t.2=F.keyValue t.1 := by
  induction xs generalizing i with
  | nil => intro t h; cases h
  | cons p ps ih =>
    intro t h
    rcases List.mem_cons.mp h with here|later
    · subst t
      exact check p List.mem_cons_self i
    · exact ih (i+2) (fun r h=>check r (List.mem_cons_of_mem _ h)) t later

end ReachedNarrowPairRuleFramesCm

#print axioms ReachedNarrowPairRuleFramesCm.format
#print axioms ReachedNarrowPairRuleFramesCm.paid
