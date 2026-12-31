/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BulkMatchedSelectCm
public import Batteries.Tactic.OpenPrivate
import all BulkMatchedSelectCm

public section

/-! Keep every dictionary reply in a reached source fence as a delimited
archive on the same physical pass. -/
noncomputable section
namespace BulkMatchedCollectAllCm

open BitTape
open BulkMatchedSelectCm (Tape bank hitAt chosenAt compare indicator)
open private compared harvest payloadLink from BulkMatchedSelectCm
open BulkMatchedSelectCm (repliesAt scratchAt)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6900000

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def collected (prior : List Cell) (hits : List Row) : List Cell :=
  hits.foldl (fun out r=>bits r.2++(.last::out)) prior

private def stamp : Block Tape :=
  Order.Control.one (fun (_ : View Tape Cell) p=>match p with
    | .inr true => .push .last
    | _ => .stay)

private def clear := Block.clear hitAt
private def lap := (((stamp.seq (harvest true)).seq clear).seq compare)

def block := compare.seq (lap.loop hitAt)
@[expose] def charge (w b n : ℕ) := n*(5*w+2*b+32)+1
@[expose] def fee (w b n : ℕ) := 3*w+8+1+charge w b n

private theorem collectOne (w : ℕ) (r : Row) (rest fence prior : List Cell) :
    (stamp.seq (harvest true)).Exec (bank fence (BitTape.ready w r++rest) [.mark] prior [])
      (bank fence rest [.mark] (bits r.2++(.last::prior)) [])
      (1+1+BulkMatchedPayloadCm.fee true w r.2) := by
  let source := BitTape.ready w r++rest
  let start := bank fence source [.mark] prior []
  let marked := bank fence source [.mark] (.last::prior) []
  have wrote : stamp.Exec start marked 1 := by
    apply Order.Control.exec
    rintro (p|b)
    · cases p <;> rfl
    · cases b <;> rfl
  have got := BulkMatchedPayloadCm.reached true w r.1 r.2 rest (.last::prior)
  have mounted : (harvest true).Exec marked
      (bank fence rest [.mark] (bits r.2++(.last::prior)) []) (BulkMatchedPayloadCm.fee true w r.2) := by
    apply payloadLink.subrun got
    · intro i
      cases i <;> rfl
    · intro i
      cases i <;> rfl
    · rintro (i|b) h
      · cases i <;> first | rfl | (
          change payloadLink.fromSlot repliesAt=none at h
          rw [payloadLink.forward .source repliesAt rfl] at h
          cases h)
      · cases b
        · change payloadLink.fromSlot scratchAt=none at h
          rw [payloadLink.forward .scratch scratchAt rfl] at h
          cases h
        · change payloadLink.fromSlot chosenAt=none at h
          rw [payloadLink.forward .output chosenAt rfl] at h
          cases h
  exact wrote.seq mounted

private theorem collect (w b limit : ℕ) (a : List Bool) (suffix prior : List Cell) (hits rest : List Row)
    (fence : limit<2^w) (fit : ∀ r∈hits++rest,r.1<2^w ∧ r.2.length≤b)
    (inside : ∀ r∈hits,r.1<limit) (outside : ∀ r∈rest,limit≤r.1) :
    (lap.loop hitAt).Exec
      (bank (BitTape.ready w (limit,a)++suffix) (BitTape.output w (hits++rest)) (indicator hits) prior [])
      (bank (BitTape.ready w (limit,a)++suffix) (BitTape.output w rest) [] (collected prior hits) [])
      (charge w b hits.length) := by
  induction hits generalizing prior with
  | nil =>
    simp only [indicator,charge,List.nil_append,List.length_nil,zero_mul,zero_add,collected,List.foldl_nil]
    exact Block.exit lap (i:=hitAt) rfl
  | cons head tail ih =>
    let fenceWord := BitTape.ready w (limit,a)++suffix
    let remaining := BitTape.output w (tail++rest)
    let stored := bits head.2++(.last::prior)
    have took := collectOne w head remaining fenceWord prior
    have blank := Block.clear_exec hitAt
      (m:=bank fenceWord remaining [.mark] stored []) (s:=bank fenceWord remaining [] stored [])
      (a:=[.mark]) rfl rfl (by
        rintro (i|p) off
        · cases i <;> first | rfl | exact (off rfl).elim
        · cases p <;> rfl)
    have fitTail (r) (hr : r∈tail++rest) := fit r (List.mem_cons_of_mem _ hr)
    have insideTail (r) (hr : r∈tail) := inside r (List.mem_cons_of_mem _ hr)
    have next := compared w limit a suffix stored tail rest fence (fun _ hr=>(fitTail _ hr).1)
      insideTail outside
    have openHit : (bank fenceWord (BitTape.output w ((head::tail)++rest))
        (indicator (head::tail)) prior []) hitAt≠[] :=
      by simp [indicator,bank,hitAt,Merge.setup,Merge.bank]
    have took' : (stamp.seq (harvest true)).Exec
        (bank fenceWord (BitTape.output w ((head::tail)++rest)) (indicator (head::tail)) prior [])
        (bank fenceWord remaining [.mark] stored []) (1+1+BulkMatchedPayloadCm.fee true w head.2) := by
      simpa only [BitTape.output,BitTape.block,List.cons_append,List.flatMap_cons,BitTape.ready,indicator,
        List.cons_ne_nil,ite_false,stored,remaining] using took
    have blank' : (Block.clear hitAt).Exec (bank fenceWord remaining [.mark] stored [])
        (bank fenceWord remaining [] stored []) 3 := blank
    have turn : lap.Exec (bank fenceWord (BitTape.output w ((head::tail)++rest))
        (indicator (head::tail)) prior []) (bank fenceWord remaining (indicator tail) stored [])
        ((1+1+BulkMatchedPayloadCm.fee true w head.2)+1+3+1+(3*w+8)) :=
      (took'.seq blank').seq next
    have later := ih stored fitTail insideTail
    have full := turn.iter openHit later
    have length := (fit head List.mem_cons_self).2
    have selectedEq : collected prior (head::tail)=collected stored tail := by
      unfold collected stored
      rfl
    rw [selectedEq]
    refine full.mono ?_
    unfold charge BulkMatchedPayloadCm.fee
    simp only [ite_true,List.length_cons,Nat.add_mul]
    omega

theorem reached (w b limit : ℕ) (a : List Bool) (suffix prior : List Cell) (hits rest : List Row)
    (fence : limit<2^w) (fit : ∀ r∈hits++rest,r.1<2^w ∧ r.2.length≤b)
    (inside : ∀ r∈hits,r.1<limit) (outside : ∀ r∈rest,limit≤r.1) :
    block.Exec (bank (BitTape.ready w (limit,a)++suffix) (BitTape.output w (hits++rest)) [] prior [])
      (bank (BitTape.ready w (limit,a)++suffix) (BitTape.output w rest) [] (collected prior hits) [])
      (fee w b hits.length) :=
  (compared w limit a suffix prior hits rest fence (fun r hr=>(fit r hr).1) inside outside).seq
    (collect w b limit a suffix prior hits rest fence fit inside outside)

end BulkMatchedCollectAllCm

#print axioms BulkMatchedCollectAllCm.reached
