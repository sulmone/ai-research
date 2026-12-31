/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BulkMatchedCollectAllCm
public import BitTapePackSurvey
public import BitTapePackFast
import all BitTapePackSurvey
import all BitTapePackFast

public section

/-! Restore original hit order from the preserve-all collector.
Reverse the frame order while preserving the bits of each archive. -/
noncomputable section
namespace NarrowAllHitChronologyCm

open BitTape BitXCode BitTape.Packing
open TreeIO (width tape word)
open BitYFeasible (Fast Small)
open BulkMatchedCollectAllCm (collected)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 7300000

@[expose] def room (x : T) := width x+1

private theorem packer : Emits id (fun _ : T=>T.nil) room (fun x=>(Packing.segment x).reverse) (fun _=>.nil) := by
  let env (x : T) := T.pair x .nil
  have raw : Fast env room id := Fast.input.left
  have size : Small room width := Small.scale.mono (fun x=>Nat.le_add_right _ _)
  have frame := Survey.segment_fast raw size
  have dataSize : Small room (fun x=>(Packing.segment x).length) := by
    refine Small.scale.mono (fun x=>?_ )
    simp only [room,Packing.segment,List.length_append,List.length_singleton,TreeIO.tape_len]
    exact le_rfl
  have rev := rev_append (a:=fun x : T=>Packing.segment x) (b:=fun _=>[]) dataSize frame (Fast.const .nil)
  have normalized : Fast env room (fun s=>Walk.cells ((Packing.segment s).reverse)) := by
    simpa only [List.append_nil] using rev
  exact normalized.pair (Fast.const .nil)

def block := (Walk.once packer.code).loop .src

def price (M n : ℕ) := n*(Walk.unit packer.code (packer.fee M)+2)+1

private theorem reverse_chunks {A : Type} (f : A→List Cell) (xs : List A) :
    (xs.flatMap (List.reverse∘f)).reverse=xs.reverse.flatMap f := by
  induction xs with
  | nil=>rfl
  | cons a rest ih=>
    rw [List.flatMap_cons,List.reverse_append,ih,List.reverse_cons,List.flatMap_append]
    simp only [Function.comp_apply,List.reverse_reverse,List.flatMap_cons,List.flatMap_nil,List.append_nil]

private theorem rounds (xs : List T) (M : ℕ) (large : 1≤M) (fits : ∀ x∈xs,room x≤M) :
    Walk.Rounds packer.code (packer.fee M) (batch id xs) .nil
      (xs.flatMap (List.reverse∘Packing.segment)) .nil xs.length := by
  induction xs with
  | nil=>exact .stop _
  | cons x rest ih=>
    refine .step (packer.step x (fits x List.mem_cons_self) ?_ ?_ ?_ ?_) ?_
    · exact (Nat.le_add_right (width x) 1).trans (fits x List.mem_cons_self)
    · exact large
    · exact large
    · simp only [List.length_reverse,Packing.segment,List.length_append,TreeIO.tape_len,List.length_singleton]
      exact fits x List.mem_cons_self
    · exact ih (fun y h=>fits y (List.mem_cons_of_mem _ h))

theorem run (xs : List T) (M : ℕ) (fits : ∀ x∈xs,room x≤M) (large : 1≤M) :
    block.Exec (Walk.place (batch id xs.reverse) .nil []) (Walk.place [] .nil (batch id xs))
      (price M xs.length) := by
  have one := (rounds xs.reverse M large (fun x h=>fits x (List.mem_reverse.mp h))).loop []
  rw [reverse_chunks,List.reverse_reverse,List.append_nil,List.length_reverse] at one
  exact one

private theorem collected_frames (hits : List BitTape.Row) (xs : List T)
    (same : hits.map Prod.snd=xs.map word) (prior : List Cell) :
    collected prior hits=batch id xs.reverse++prior := by
  induction hits generalizing xs prior with
  | nil=>
    have len := congrArg List.length same
    simp only [List.map_nil,List.length_nil,List.length_map] at len
    rw [List.length_eq_zero_iff.mp len.symm]
    rfl
  | cons h tail ih=>
    cases xs with
    | nil=>simp at same
    | cons a rest=>
      have parts := List.cons.inj same
      have raw : bits h.2++[.last]=Packing.segment a := congrArg (fun b=>bits b++[.last]) parts.1
      have sealed : bits h.2++(.last::prior)=Packing.segment a++prior := by
        rw [←raw,List.append_assoc,List.singleton_append]
      change collected (bits h.2++(.last::prior)) tail=_
      rw [ih rest parts.2,sealed,List.reverse_cons]
      simp only [batch,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,id_eq,List.append_nil,List.append_assoc]

theorem allHits (hits : List BitTape.Row) (xs : List T)
    (actual : hits.map Prod.snd=xs.map word) (M : ℕ) (fits : ∀ x∈xs,room x≤M) (large : 1≤M) :
    block.Exec (Walk.place (collected [] hits) .nil []) (Walk.place [] .nil (batch id xs))
      (price M xs.length) := by
  rw [collected_frames hits xs actual [],List.append_nil]
  exact run xs M fits large

end NarrowAllHitChronologyCm

#print axioms NarrowAllHitChronologyCm.allHits
