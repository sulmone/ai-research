/- SPDX-License-Identifier: Apache-2.0 -/
module

public import InitialMainSignedRowCm
public import PairedTargetReceiptCm
public import PairedPeelingWordCm
public import OrderedPhysicalPeelCm
public import BitTapePackSurvey
public import Batteries.Tactic.OpenPrivate
import all BitTapePackSurvey
import all InitialMainSignedRowCm
import all PhysicalSignedPeelingCm
import all OrderedPhysicalPeelCm

@[expose] public section

/-! Compile each reached ordinary/bulk pair to one signed substitution
frame. Each archive retains its own field and both raw factor reports. -/
noncomputable section
namespace PairedBandSubstitutionCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (frame width)
open BandArchiveRationalParityCm (Archive)
open FifthSignedSourceWord (RationalKey)
open SignedPeelingSubstitutionCm (Entry value)
open PhysicalSignedPeelingCm (StampedAtom atomTree wordTree)
open Wave3GCRTArchiveCorrection (atom)
open InitialMainSignedRowCm (terms words wordCfg wordFee)
open BitYReconstructEncounter (arith pairCode pair_run)
open private wordBody word_run from InitialMainSignedRowCm
open private config from PhysicalSignedPeelingCm

set_option maxRecDepth 27000
set_option maxHeartbeats 2100000

structure PairReceipt where
  source : Archive
  bulk : Archive
  reached : PairedTargetReceiptCm.ReachedPair source.parent (.pair source.tree bulk.tree)

def PairReceipt.record (p : PairReceipt) : PrivateCompletionMaskCm.Certificate :=
  (p.source.parent, .pair p.source.tree p.bulk.tree)

def PairReceipt.tag (p : PairReceipt) : PairedTargetReceiptCm.Tag :=
  ⟨p.record.1, p.record.2, p.reached⟩

theorem represented (tag : PairedTargetReceiptCm.Tag) :
    ∃ p : PairReceipt, p.tag = tag := by
  obtain ⟨q, w, reached⟩ := tag
  cases reached with
  | hit s window source bulk unread prime shell sameSource matched actual =>
    exact ⟨⟨source.archive, bulk.archive,
      .hit s window source bulk unread prime shell sameSource matched actual⟩, rfl⟩

def rule (i : ℕ) (p : PairReceipt) : OrderedPhysicalPeelCm.Rule StampedAtom :=
  (.prime p.source.parent, terms p.source.field i 1 (atom p.source) ++
    terms p.bulk.field (i+1) 1 (atom p.bulk))

private def rawAtom (a : T) :=
  let header := a.fst
  (header.snd.snd.snd.fst).mk (header.snd.fst.mk (a.snd.fst.mk (a.snd.snd.mk (.literal .nil))))

private theorem raw_atom {x e : T} {a : Archive} {n : ℕ} (h : Within x e a.tree n) :
    Within (rawAtom x) e (Private.Log.atomTree (atom a)) (4*n+24) := by
  have parent : Within x.fst.snd.snd.snd.fst e (num a.parent) (n+5) := h.left.right.right.right.left
  have point : Within x.fst.snd.fst e (Private.Log.pointTree a.point) (n+3) := h.left.right.left
  have rat : Within x.snd.fst e (Private.Log.factorsTree a.rational.factors) (n+2) := by
    rw [← Private.Capture.Slot.log_factors]
    exact h.right.left
  have alg : Within x.snd.snd e (Private.Log.factorsTree a.algebraic.factors) (n+2) := by
    rw [← Private.Capture.Slot.log_factors]
    exact h.right.right
  have out := parent.mk (point.mk (rat.mk (alg.mk (Within.literal (y:=.nil)))))
  exact out.mono (by omega)

private def stampWord (a i tail : T) :=
  let cfg := a.fst.fst.mk (i.mk (.literal (num 1)))
  let word := (rawAtom a).mk (.literal .nil)
  T.app ((T.literal wordBody).mk cfg) (word.mk tail)

private theorem stamp_word {x y z e : T} {a : Archive} {i n m l : ℕ}
    {tail : List (Entry StampedAtom)}
    (h : Within x e a.tree n) (k : Within y e (num i) m) (t : Within z e (wordTree atomTree tail) l) :
    Within (stampWord x y z) e (wordTree atomTree (terms a.field i 1 (atom a) ++ tail))
      (5*n+m+l+wordFee a.field 1 [atom a]+50) := by
  have cfg : Within (x.fst.fst.mk (y.mk (.literal (num 1)))) e (wordCfg a.field i 1)
      (n+m+5) := (h.left.left.mk (k.mk Within.literal)).mono (by omega)
  have list : Within ((rawAtom x).mk (.literal .nil)) e (Private.Log.wordTree [atom a]) (4*n+26) :=
    (raw_atom h).mk Within.literal
  have result := Within.app (Within.literal.mk cfg) (list.mk t) (word_run a.field i 1 [atom a] tail)
  simpa only [stampWord, words, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
    result.mono (by omega : _ ≤ 5*n+m+l+wordFee a.field 1 [atom a]+50)

def input (i : ℕ) (p : PairReceipt) := T.pair (PrivateCompletionDictionaryCm.record p.record) (num i)

def ruleFee (i : ℕ) (p : PairReceipt) :=
  wordFee p.source.field 1 [atom p.source] + wordFee p.bulk.field 1 [atom p.bulk] +
    arith p.source.parent.size + 15*i.size + 210

private def ruleCode : T :=
  let q := T.arg.fst.fst
  let i := T.arg.snd
  let a := T.arg.fst.snd.fst
  let b := T.arg.fst.snd.snd
  let next := T.app succCode i
  let word := stampWord a i (stampWord b next (.literal .nil))
  (pairCode (.literal (num 1)) q).mk word

private theorem rule_code (i : ℕ) (p : PairReceipt) (cap : T) :
    Within ruleCode (T.pair (input i p) cap) (OrderedPhysicalPeelCm.ruleTree atomTree (rule i p))
      (ruleFee i p) := by
  let e := T.pair (input i p) cap
  have x : Within .arg e (input i p) 2 := .arg
  have a : Within T.arg.fst.snd.fst e p.source.tree 5 := x.left.right.left
  have b : Within T.arg.fst.snd.snd e p.bulk.tree 5 := x.left.right.right
  have q : Within T.arg.fst.fst e (num p.source.parent) 4 := x.left.left
  have idx : Within T.arg.snd e (num i) 3 := x.right
  have key := pair_run (W:=p.source.parent.size) (Within.literal (y:=num 1)) q
    ((by decide : (1:ℕ).size ≤ 2).trans (by omega)) (by omega)
  have bulk := stamp_word b (BitYPre.succ_apply idx)
    (Within.literal (y:=wordTree atomTree []))
  have source := stamp_word a idx bulk
  have step := key.mk source
  have bound : 4*1+4*4+arith p.source.parent.size +
      (5*5+3+(5*5+(3+15*i.size+6)+1+wordFee p.bulk.field 1 [atom p.bulk]+50) +
       wordFee p.source.field 1 [atom p.source]+50)+1 ≤ ruleFee i p := by
    unfold ruleFee
    omega
  unfold ruleCode OrderedPhysicalPeelCm.ruleTree config rule
  simpa only [List.append_nil, LiteralPublicRational.code, RetainedColumnCodes.rational,
    wordTree, BitYPrivate.listTree, List.foldr_nil] using step.mono bound

structure Item where
  pos : ℕ
  paired : PairReceipt

def Item.raw (x : Item) := PrivateCompletionDictionaryCm.record x.paired.record
def Item.ctx (x : Item) := num x.pos
def Item.next (x : Item) := num (x.pos+2)
def Item.tree (x : Item) := OrderedPhysicalPeelCm.ruleTree atomTree (rule x.pos x.paired)
def Item.emit (x : Item) := segment x.tree
def Item.room (x : Item) :=
  width x.raw + width x.ctx + width x.next + width x.tree + ruleFee x.pos x.paired +
    15*x.pos.size + 170

open BitYFeasible (Fast Small) in
theorem packer : Emits Item.raw Item.ctx Item.room Item.emit Item.next := by
  let e := fun x : Item => T.pair x.raw x.ctx
  have tree : Fast e Item.room Item.tree :=
    ⟨ruleCode, _, Small.scale.mono (fun x => by unfold Item.room; omega),
      fun x z => rule_code x.pos x.paired z⟩
  have grows : Fast e Item.room Item.next := by
    refine ⟨T.app (T.app addCode T.arg.snd) (.literal (num 2)),
      fun x => 3+1+15*x.pos.size+64*(2:ℕ).size+24, ?_, ?_⟩
    · apply Small.scale.mono
      intro x
      unfold Item.room
      have h : (2:ℕ).size = 2 := by decide
      rw [h]
      omega
    · intro x z
      have idx : Within T.arg.snd (.pair (e x) z) (num x.pos) 3 := Within.arg.right
      exact BitYPre.add_apply idx Within.literal
  exact (Survey.segment_fast tree (Small.scale.mono fun x => by unfold Item.room; omega)).pair grows

def certificates (xs : List PairReceipt) := PrivateCompletionDictionaryCm.frames (xs.map PairReceipt.record)

def rules (i : ℕ) : List PairReceipt → List (OrderedPhysicalPeelCm.Rule StampedAtom)
  | [] => []
  | x::xs => rule i x :: rules (i+2) xs

def Fits (M i : ℕ) : List PairReceipt → Prop
  | [] => True
  | x::xs => (Item.mk i x).room ≤ M ∧ Fits M (i+2) xs

def block := Walk.block packer.code

theorem format {M i : ℕ} (xs : List PairReceipt) (fits : Fits M i xs) :
    block.Exec (Walk.place (certificates xs) (num i) [])
      (Walk.place (OrderedPhysicalPeelCm.frames atomTree (rules i xs)) (num (i+2*xs.length)) [])
      (Walk.price packer.code (packer.fee M) xs.length) := by
  apply Walk.Rounds.exec
  induction xs generalizing i with
  | nil => simpa [certificates, PrivateCompletionDictionaryCm.frames, batch, rules,
      OrderedPhysicalPeelCm.frames] using Walk.Rounds.stop (num i)
  | cons x xs ih =>
    obtain ⟨one, tail⟩ := fits
    let a : Item := ⟨i,x⟩
    have size : a.room ≤ M := one
    unfold Item.room at size
    have raw : width a.raw ≤ M := by omega
    have ctx : width a.ctx ≤ M := by omega
    have next : width a.next ≤ M := by omega
    have emit : a.emit.length ≤ M := by
      change (Packing.segment a.tree).length ≤ M
      simp only [Packing.segment, List.length_append, TreeIO.tape_len, List.length_singleton]
      omega
    have step := packer.step a one raw ctx next emit
    have rest := ih tail
    have all := Walk.Rounds.step step rest
    simp only [certificates, PrivateCompletionDictionaryCm.frames, rules, OrderedPhysicalPeelCm.frames,
      List.map_cons, batch, List.flatMap_cons, List.length_cons] at all ⊢
    rw [show i+2*(xs.length+1) = (i+2)+2*xs.length by omega]
    exact all

end PairedBandSubstitutionCm

#print axioms PairedBandSubstitutionCm.format

