/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowAllHitChronologyCm
public import BandArchiveRationalParityCm
public import BitYTrie
import all BitYTrie

public section

/-! Consume the reached hit stream in original ticket order. The
source-local trie specifies required odd primes. Clearing each
accepted key keeps only its first payload, and counts it once. -/
noncomputable section
namespace NarrowOddHitSelectCm

open BitTape BitXCode BitYCost BitYFeasible BitTape.Packing
open BitTape.Packing.Walk (cells)
open BandArchiveRationalParityCm (Archive)
open TreeIO (width)
open BitYPre (succ_apply)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 36500
set_option maxHeartbeats 8600000
set_option synthInstance.maxSize 171000

structure Context where
  need : T
  count : ℕ

def Context.tree (s : Context) := T.pair s.need (num s.count)

def required (s : Context) (p : ℕ) : Prop := BitYTrie.read s.need p≠.nil

def after (s : Context) (a : Archive) : Context :=
  if required s a.parent then ⟨BitYTrie.write s.need a.parent .nil,s.count+1⟩ else s

def selected (s : Context) (a : Archive) : List Cell :=
  if required s a.parent then segment a.tree else []

structure Visit where
  source : Archive
  before : Context

def Visit.input (v : Visit) := T.pair v.source.tree v.before.tree
def Visit.room (v : Visit) := width v.source.tree+width v.before.tree+width (after v.before v.source).tree+1

private theorem payload :
    Fast Visit.input Visit.room (fun v=>cells (segment v.source.tree)) := by
  have tree : Fast Visit.input Visit.room (fun v=>v.source.tree) := Fast.input.left
  have small : Small Visit.room (fun v=>width v.source.tree) :=
    Small.scale.mono (fun v=>by unfold Visit.room; omega)
  exact Survey.segment_fast tree small

private def number : T := T.arg.fst.fst.snd.snd.snd.fst
private def state : T := T.arg.snd
private def need : T := state.fst
private def test : T := .app (.lam BitYTrie.readBody) (need.mk number)
private def clear : T := .app (.lam BitYTrie.writeBody) (need.mk (number.mk (.literal .nil)))
private def next : T := clear.mk (T.app succCode state.snd)

private def ignored : T := ((T.literal .nil).mk state).mk (.literal (.bit false))
private def keep : T := ((BitYSeed.body payload).mk next).mk (.literal (.bit false))
private def body : T := .branch test ignored keep

def program : T := .pair body .nil

def visits (v : Visit) :=
  (v.room+2)^BitYSeed.exp payload+80*v.source.parent.size+15*v.before.count.size+200

theorem counted (v : Visit) :
    Call program v.input (.pair (.pair (cells (selected v.before v.source))
      (after v.before v.source).tree) (.bit false)) (visits v) := by
  apply Call.body
  let ρ := TreeIO.frame body v.input .nil
  have x : Within .arg ρ v.input 2 := .arg
  have p : Within number ρ (num v.source.parent) 8 := x.left.left.right.right.right.left
  have s : Within state ρ v.before.tree 3 := x.right
  have d : Within need ρ v.before.need 4 := s.left
  have find : Within test ρ (BitYTrie.read v.before.need v.source.parent) (22*v.source.parent.size+24) := by
    obtain ⟨_,_,args⟩ := d.mk p
    exact ⟨_,by omega,BitYTrie.read_app args⟩
  cases missing : BitYTrie.read v.before.need v.source.parent with
  | nil=>
    rw [missing] at find
    have skip := ((Within.literal (y:=T.nil)).mk s).mk (Within.literal (y:=T.bit false))
    have off : ¬required v.before v.source.parent := by simp [required,missing]
    simp only [selected,after,ite_eq_right off]
    exact (find.no (b:=keep) skip).mono (by unfold visits; omega)
  | pair a b=>
    rw [missing] at find
    have put : Within clear ρ (BitYTrie.write v.before.need v.source.parent .nil) (41*v.source.parent.size+32) := by
      obtain ⟨_,_,args⟩ := d.mk (p.mk (Within.literal (y:=T.nil)))
      exact ⟨_,by omega,BitYTrie.write_app args⟩
    have count := succ_apply s.right
    have emitted := BitYSeed.priced payload v (.pair body .nil)
    have on : required v.before v.source.parent := by simp [required,missing]
    simp only [selected,after,ite_eq_left on]
    have wrote : Within keep ρ (.pair (.pair (cells (segment v.source.tree))
        (.pair (BitYTrie.write v.before.need v.source.parent .nil) (num (v.before.count+1)))) (.bit false)) _ :=
      (emitted.mk (put.mk count)).mk Within.literal
    exact (find.yes (a:=ignored) wrote).mono (by unfold visits; omega)

def keepList : Context → List Archive → List Archive
  | _,[]=>[]
  | s,a::rest=>if required s a.parent then a::keepList (after s a) rest else keepList (after s a) rest

def final : Context → List Archive → Context
  | s,[]=>s
  | s,a::rest=>final (after s a) rest

def Fits (M : ℕ) : Context → List Archive → Prop
  | _,[]=>True
  | s,a::rest=>
    let v := Visit.mk a s
    visits v≤M ∧ width a.tree≤M ∧ width s.tree≤M ∧ width (after s a).tree≤M ∧
      (selected s a).length≤M ∧ Fits M (after s a) rest

def stream (xs : List Archive) := batch Archive.tree xs
def block := Walk.block program
def price (M n : ℕ) := Walk.price program M n

theorem run (a : Context) (hits : List Archive) (M : ℕ) (fits : Fits M a hits) :
    block.Exec (Walk.place (stream hits) a.tree [])
      (Walk.place (stream (keepList a hits)) (final a hits).tree []) (price M hits.length) := by
  apply Walk.Rounds.exec
  induction hits generalizing a with
  | nil=>exact .stop _
  | cons h tail ih=>
    obtain ⟨bill,raw,old,next,out,later⟩ := fits
    have c : Walk.Step program M h.tree a.tree (selected a h) (after a h).tree :=
      ⟨_,counted ⟨h,a⟩,bill,raw,old,next,out⟩
    have rounds := Walk.Rounds.step c (ih (after a h) later)
    by_cases live : required a h.parent
    · simpa only [stream,batch,List.length_cons,List.flatMap_cons,keepList,final,selected,ite_eq_left live]
        using rounds
    · simpa only [stream,batch,List.length_cons,List.flatMap_cons,keepList,final,selected,ite_eq_right live,List.nil_append]
        using rounds

theorem count (s : Context) (hits : List Archive) :
    (final s hits).count=s.count+(keepList s hits).length := by
  induction hits generalizing s with
  | nil=>simp [final,keepList]
  | cons a rest ih=>
    rw [final,ih]
    by_cases h : required s a.parent
    · simp only [after,keepList,ite_eq_left h,List.length_cons]
      omega
    · simp only [after,keepList,ite_eq_right h]

theorem updated (s : Context) (a : Archive) (p : ℕ) :
    required (after s a) p ↔ required s p ∧ p≠a.parent := by
  by_cases chosen : required s a.parent
  · rw [after,ite_eq_left chosen]
    unfold required
    rw [BitYTrie.read_write]
    by_cases h : p=a.parent <;> simp [h]
  · rw [after,ite_eq_right chosen]
    refine ⟨fun on=>⟨on,?_⟩,And.left⟩
    intro eq
    exact chosen (eq ▸ on)

theorem remaining (s : Context) (hits : List Archive) (p : ℕ) :
    required (final s hits) p ↔ required s p ∧ p∉hits.map Archive.parent := by
  induction hits generalizing s with
  | nil=>simp [final]
  | cons a rest ih=>
    rw [final,ih,updated]
    simp only [List.map_cons,List.mem_cons,not_or]
    tauto

theorem keeps {p : ℕ} (s : Context) (hits : List Archive) :
    p∈(keepList s hits).map Archive.parent ↔ required s p ∧ p∈hits.map Archive.parent := by
  induction hits generalizing s with
  | nil=>simp [keepList]
  | cons a rest ih=>
    by_cases chosen : required s a.parent
    · rw [keepList,ite_eq_left chosen,List.map_cons,List.mem_cons,ih,updated,List.map_cons,List.mem_cons]
      constructor
      · rintro (rfl|⟨⟨needed,_⟩,later⟩)
        · exact ⟨chosen,Or.inl rfl⟩
        · exact ⟨needed,Or.inr later⟩
      · rintro ⟨needed,rfl|later⟩
        · exact Or.inl rfl
        · by_cases same : p=a.parent
          · exact Or.inl same
          · exact Or.inr ⟨⟨needed,same⟩,later⟩
    · rw [keepList,ite_eq_right chosen,after,ite_eq_right chosen,ih,List.map_cons,List.mem_cons]
      constructor
      · exact fun h=>⟨h.1,Or.inr h.2⟩
      · rintro ⟨needed,rfl|later⟩
        · exact (chosen needed).elim
        · exact ⟨needed,later⟩

theorem unique (s : Context) (hits : List Archive) :
    ((keepList s hits).map Archive.parent).Nodup := by
  induction hits generalizing s with
  | nil=>simp [keepList]
  | cons a rest ih=>
    by_cases chosen : required s a.parent
    · rw [keepList,ite_eq_left chosen,List.map_cons,List.nodup_cons]
      refine ⟨?_,ih _⟩
      intro twice
      have need := (keeps (after s a) rest).mp twice
      exact ((updated s a a.parent).mp need.1).2 rfl
    · rw [keepList,ite_eq_right chosen]
      exact ih _

theorem complete (s : Context) (hits : List Archive) (need : Finset ℕ)
    (same : ∀ p,required s p↔p∈need) (available : ∀ p∈need,p∈hits.map Archive.parent) :
    ((keepList s hits).map Archive.parent).toFinset=need ∧
      (final s hits).count=s.count+need.card := by
  have actual : ((keepList s hits).map Archive.parent).toFinset=need := by
    ext p
    rw [List.mem_toFinset,keeps,same]
    exact ⟨And.left,fun member=>⟨member,available p member⟩⟩
  have measured := congrArg Finset.card actual
  rw [List.toFinset_card_of_nodup (unique s hits),List.length_map] at measured
  exact ⟨actual,(count s hits).trans (congrArg (s.count+·) measured)⟩

end NarrowOddHitSelectCm

#print axioms NarrowOddHitSelectCm.counted
#print axioms NarrowOddHitSelectCm.run
#print axioms NarrowOddHitSelectCm.remaining

#print axioms NarrowOddHitSelectCm.complete
