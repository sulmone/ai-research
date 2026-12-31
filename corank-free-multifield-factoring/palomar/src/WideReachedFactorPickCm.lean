/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedMainExportCm
public import MainFactorPickCm

public section

/-! Read the first proper divisor from the actual wide reply archive.
The returned tree is the input of the existing canonical Compact
proper-factor return. -/
noncomputable section
namespace WideReachedFactorPickCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (width)
open MainFactorPickCm (Proper saved)
open WideReachedQueueArchiveCm (Item)
open WideReachedQueueBookCm (foundFactor)

set_option maxRecDepth 24500
set_option maxHeartbeats 5100000

@[expose] def pick {N : ℕ} (x : Item N) : Option (Proper N) :=
  match x.reply with
  | .factor d h => some ⟨d,h⟩
  | _ => none

@[expose] def first {N : ℕ} (xs : List (Item N)) := xs.findSome? pick

private def outcome := T.arg.fst.fst.snd
private def tag := outcome.fst
private def found := (T.literal (.tag 2)).mk (outcome.snd.mk (.literal .nil))
private def fresh := T.branch tag (.literal .nil) (.branch tag.snd (.literal .nil) found)
private def body :=
  ((T.literal .nil).mk (.branch T.arg.snd fresh T.arg.snd)).mk (.literal (.bit false))

def program := T.pair body .nil
def block := Walk.finish.seq (Walk.block program)

private theorem first_frame {N : ℕ} (x : Item N) :
    Within fresh (TreeIO.frame body (.pair x.raw .nil) .nil) (saved (pick x)) 30 := by
  let env := TreeIO.frame body (.pair x.raw .nil) .nil
  have b : Within .arg env (.pair x.raw .nil) 2 := .arg
  have seen : Within outcome env (BitTape.Private.Source.outTree x.reply) 5 := b.left.left.right
  cases h : x.reply with
  | failed =>
    have t : Within tag env (.tag 0) 6 := by
      rw [h] at seen
      exact seen.left
    have run := t.no (b:=.branch tag.snd (.literal .nil) found) (Within.literal (y:=T.nil))
    simpa only [fresh,pick,h,saved,Option.elim] using run.mono (by decide : _≤30)
  | row rs =>
    have t : Within tag env (.tag 1) 6 := by
      rw [h] at seen
      exact seen.left
    have run := t.yes (a:=.literal .nil) (t.snd.no (b:=found) (Within.literal (y:=T.nil)))
    simpa only [fresh,pick,h,saved,Option.elim] using run.mono (by decide : _≤30)
  | factor d proper =>
    have t : Within tag env (.tag 2) 6 := by
      rw [h] at seen
      exact seen.left
    have n : Within outcome.snd env (num d) 6 := by
      rw [h] at seen
      exact seen.right
    have v := (Within.literal (y:=T.tag 2)).mk (n.mk (Within.literal (y:=T.nil)))
    have run := t.yes (a:=.literal .nil) (t.snd.yes (a:=.literal .nil) v)
    simpa only [fresh,found,pick,h,saved,Option.elim,BitTape.Private.Capture.Slot.discovered,BitTape.Private.Capture.Slot.closed] using run.mono (by decide : _≤30)

private theorem step {N : ℕ} (x : Item N) (old : Option (Proper N)) :
    Call program (.pair x.raw (saved old)) (.pair (.pair .nil (saved (old.or (pick x)))) (.bit false)) 45 := by
  apply Call.body
  cases old with
  | none =>
    have next := Within.arg.right.no (first_frame x) (b:=T.arg.snd)
    exact ((Within.literal.mk next).mk Within.literal).mono (by decide)
  | some d =>
    have b : Within .arg (TreeIO.frame body (.pair x.raw (saved (some d))) .nil)
        (.pair x.raw (saved (some d))) 2 := .arg
    have next := b.right.yes (a:=fresh) b.right
    exact ((Within.literal.mk next).mk Within.literal).mono (by decide)

@[expose] def Fits {N : ℕ} (xs : List (Item N)) (B : ℕ) :=
  45≤B ∧ ∀ x∈xs,width x.raw≤B ∧ width (saved (pick x))≤B

private theorem rounds {N : ℕ} (xs : List (Item N)) (old : Option (Proper N)) (B : ℕ)
    (fit : Fits xs B) (oldFit : width (saved old)≤B) :
    Walk.Rounds program B (batch Item.raw xs) (saved old) [] (saved (old.or (first xs))) xs.length := by
  induction xs generalizing old with
  | nil => cases old <;> exact Walk.Rounds.stop _
  | cons x xs ih =>
    have hit := fit.2 x List.mem_cons_self
    have nextFit : width (saved (old.or (pick x)))≤B := by cases old <;> first | exact oldFit | exact hit.2
    have next := ih (old.or (pick x)) ⟨fit.1,fun y hy=>fit.2 y (List.mem_cons_of_mem _ hy)⟩ nextFit
    have active : Walk.Step program B x.raw (saved old) [] (saved (old.or (pick x))) := by
      exact ⟨45,step x old,fit.1,hit.1,oldFit,nextFit,Nat.zero_le _⟩
    have joined := Walk.Rounds.step active next
    have assoc : (old.or (pick x)).or (first xs) = old.or (first (x::xs)) := by
      cases old with
      | none => cases h : pick x <;> simp [first, List.findSome?, h]
      | some d => rfl
    simpa only [assoc,batch,List.flatMap_cons,List.length_cons,List.nil_append] using joined

theorem scanned {N : ℕ} (xs : List (Item N)) (B : ℕ) (fit : Fits xs B) :
    block.Exec (Walk.place [] .nil (batch Item.raw xs).reverse)
      (Walk.place [] (saved (first xs)) []) ((batch Item.raw xs).length+1+1+Walk.price program B xs.length) := by
  have empty : width (saved (none : Option (Proper N)))≤B := (by decide : width (.nil : T)≤45).trans fit.1
  have flipped := Walk.finish_run (batch Item.raw xs) T.nil
  have inspected := (rounds xs none B fit empty).exec
  exact flipped.seq inspected

theorem found_iff {N : ℕ} (xs : List (Item N)) :
    (first xs).isSome=true ↔ foundFactor (xs.map Item.reply) := by
  induction xs with
  | nil => simp [first,foundFactor]
  | cons x xs ih =>
    unfold first at ih ⊢
    cases h : x.reply with
    | failed => simpa [List.findSome?,pick,h,foundFactor,List.mem_cons,or_and_right,exists_or] using ih
    | row w => simpa [List.findSome?,pick,h,foundFactor,List.mem_cons,or_and_right,exists_or] using ih
    | factor d proper =>
      simp only [List.findSome?,pick,h,Option.isSome_some,true_iff]
      exact ⟨_,List.mem_map_of_mem List.mem_cons_self,d,proper,h⟩

end WideReachedFactorPickCm

#print axioms WideReachedFactorPickCm.scanned
#print axioms WideReachedFactorPickCm.found_iff
