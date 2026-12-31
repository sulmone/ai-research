/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowSourceRepliesCm
public import BitTapePackFast
import all BitTapePackFast

public section

/-! Read one target's matched source replies in order. Keep its first
complete pair and preserve the original source and bulk trees. -/
noncomputable section
namespace NarrowTargetChoiceCm

open BitTape BitXCode BitYCost BitTape.Packing
open NarrowSourceRepliesCm (Item)
open Walk (Step Rounds)
open scoped Classical

set_option maxRecDepth 28000
set_option maxHeartbeats 4100000

@[expose] def choose (old : T) (x : Item) : T :=
  match old with
  | .nil => x.reply
  | .pair a b => .pair a b

private theorem chosen_pair (old : T) (x : Item) (h : old≠.nil) : choose old x=old := by
  cases old with
  | nil => exact (h rfl).elim
  | pair a b => rfl
@[expose] def first (xs : List Item) (old : T) : T := xs.foldl choose old

private def out (x : T) := ((T.literal .nil).mk x).mk (.literal (.bit false))
private def body : T := .branch T.arg.snd (out T.arg.fst) (out T.arg.snd)
def program : T := .pair body .nil
def block := Walk.block program

private theorem counted (x : Item) (old : T) :
    Call program (.pair x.reply old) (.pair (.pair .nil (choose old x)) (.bit false)) 15 := by
  apply Call.body
  cases old with
  | nil =>
    let ρ := TreeIO.frame body (.pair x.reply .nil) .nil
    have arg : Within .arg ρ (.pair x.reply .nil) 2 := Within.arg
    have ok : Within body ρ (.pair (.pair .nil x.reply) (.bit false)) _ :=
      arg.right.no ((Within.literal.mk arg.left).mk Within.literal)
    exact ok.mono (by decide)
  | pair a b =>
    let ρ := TreeIO.frame body (.pair x.reply (.pair a b)) .nil
    have arg : Within .arg ρ (.pair x.reply (.pair a b)) 2 := Within.arg
    have ok : Within body ρ (.pair (.pair .nil (.pair a b)) (.bit false)) _ :=
      arg.right.yes ((Within.literal.mk arg.right).mk Within.literal)
    exact ok.mono (by decide)

theorem member (xs : List Item) (old : T) :
    first xs old=old ∨ ∃ x∈xs, first xs old=x.reply := by
  induction xs generalizing old with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rcases ih (choose old x) with same|⟨z,seen,eq⟩
    · by_cases empty : old=.nil
      · exact Or.inr ⟨x,List.mem_cons_self,by simpa [first,empty,choose] using same⟩
      · exact Or.inl (by simpa [first,chosen_pair old x empty] using same)
    · exact Or.inr ⟨z,List.mem_cons_of_mem _ seen,eq⟩

theorem keeps (xs : List Item) {old : T} (live : old≠.nil) : first xs old=old := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change first xs (choose old x)=old
    rwa [chosen_pair old x live]

theorem misses (xs : List Item) :
    first xs .nil=.nil ↔ ∀ x∈xs,x.reply=.nil := by
  induction xs with
  | nil => simp [first]
  | cons x xs ih =>
    change first xs (choose .nil x)=.nil ↔ _
    rw [choose]
    by_cases ex : x.reply=.nil
    · rw [ex,ih]
      simp [ex]
    · rw [keeps xs ex]
      exact iff_of_false ex (fun bad=>ex (bad x List.mem_cons_self))

theorem reached (xs : List Item) (M : ℕ) (room : 15≤M)
    (fit : ∀ x∈xs,TreeIO.width x.reply≤M) :
    block.Exec (Walk.place (batch Item.reply xs) .nil [])
      (Walk.place [] (first xs .nil) []) (Walk.price program M xs.length) := by
  have run (old : T) (size : TreeIO.width old≤M) :
      Rounds program M (batch Item.reply xs) old [] (first xs old) xs.length := by
    induction xs generalizing old with
    | nil => exact Rounds.stop _
    | cons x xs ih =>
      have width : TreeIO.width (choose old x)≤M := by
        cases old
        · exact fit x List.mem_cons_self
        · exact size
      have head : Step program M x.reply old [] (choose old x) :=
        ⟨15,counted x old,room,fit x List.mem_cons_self,size,width,Nat.zero_le _⟩
      exact Rounds.step head (ih (fun x h=>fit x (List.mem_cons_of_mem _ h)) _ width)
  exact (run .nil (show TreeIO.width .nil≤M by change 1≤M; omega)).exec

end NarrowTargetChoiceCm

#print axioms NarrowTargetChoiceCm.reached
#print axioms NarrowTargetChoiceCm.misses
