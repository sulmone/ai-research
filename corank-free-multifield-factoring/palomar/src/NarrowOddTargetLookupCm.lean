/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddTargetRowsCm
public import NarrowBandTargetDenseCm
public import Batteries.Tactic.OpenPrivate
import all NarrowBandTargetLookupCm
import all BulkMarkedRadixCm

@[expose] public section

/-! Stable lookup for complete multiarchive certificates. A target
with no complete source receives the existing framed absent marker. -/
noncomputable section
namespace NarrowOddTargetLookupCm

open BitTape BitTape.Packing
open SparseSequentialJoin (lookup attach Ordered)
open PrivateCompletionMaskCm (Certificate)
open PrivateCompletionDictionaryCm (record)
open NarrowOddTargetRowsCm (rows numbered)

set_option maxRecDepth 35000
set_option maxHeartbeats 5400000

def table (w : ℕ) (cs : List (Option Certificate)) := radix w (rows cs)

def first (q : ℕ) (cs : List (Option Certificate)) : Option Certificate :=
  (cs.filterMap id).find? (fun c=>c.1==q)

open private lookup_filter from NarrowBandTargetLookupCm in
theorem stable (w q : ℕ) (cs : List (Option Certificate)) :
    lookup q (table w cs) = (first q cs).map (fun c=>TreeIO.word (record c)) := by
  unfold table rows first
  rw [lookup_filter,radix_filter,←lookup_filter]
  induction cs with
  | nil => rfl
  | cons h tail ih =>
    cases h with
    | none =>
      simp only [List.filterMap_cons, id_eq, numbered, Option.map_none]
      exact ih
    | some c =>
      by_cases key : c.1=q
      · simp [numbered,lookup,key]
      · simp [numbered,lookup,key,Ne.symm key,ih]

def replies (w : ℕ) (cs : List (Option Certificate)) (targets : List ℕ) :=
  attach targets.zipIdx (table w cs)

def slots (cs : List (Option Certificate)) (targets : List ℕ) :=
  targets.map (fun q=>(first q cs).map record)

theorem ticketStream (w : ℕ) (cs : List (Option Certificate)) (targets : List ℕ) :
    NarrowBandTargetDenseCm.sparse 0 (slots cs targets)=replies w cs targets := by
  have same (i : ℕ) (ts : List ℕ) :
      NarrowBandTargetDenseCm.sparse i (slots cs ts) =
        (ts.zipIdx i).filterMap (fun t=>(first t.1 cs).map (fun c=>(t.2,TreeIO.word (record c)))) := by
    induction ts generalizing i with
    | nil => rfl
    | cons t ts ih =>
      simp only [slots,List.map_cons,NarrowBandTargetDenseCm.sparse,List.zipIdx_cons,List.filterMap_cons]
      rw [←ih]
      cases first t cs <;> rfl
  rw [same]
  unfold replies attach
  apply List.filterMap_congr
  intro t _
  rw [stable,Option.map_map]
  rfl

abbrev Tape := BulkMarkedRadixCm.Tape
def block := BulkMarkedRadixCm.block
def resultAt : Tape := .inl .result

def start (w : ℕ) (rs : List (Option Certificate)) (targets : List ℕ) : Store Tape Cell :=
  BulkMarkedRadixCm.bank (Lookup.store (Lookup.requests w targets.zipIdx) (BitTape.input w (rows rs)) []) [] []

def done (w : ℕ) (rs : List (Option Certificate)) (targets : List ℕ) : Store Tape Cell :=
  BulkMarkedRadixCm.bank (Lookup.store [] (BitTape.output w (table w rs))
    (BitTape.output w (replies w rs targets))) [] []

def price (w b : ℕ) (rs : List (Option Certificate)) (targets : List ℕ) :=
  w*(3*(BitTape.input w (rows rs)).length+3)+1+1+Lookup.price w b targets.length (rows rs).length

open private sort read from BulkMarkedRadixCm in
theorem reached (w b : ℕ) (rs : List (Option Certificate)) (targets : List ℕ)
    (queryFit : ∀ p∈targets,p<2^w) (count : targets.length≤2^w)
    (entryFit : ∀ r∈rows rs,r.1<2^w ∧ r.2.length ≤ b) :
    block.Exec (start w rs targets) (done w rs targets) (price w b rs targets) := by
  let req := Lookup.requests w targets.zipIdx
  let mid := BulkMarkedRadixCm.bank (Lookup.store req (BitTape.output w (table w rs)) []) [] []
  have tableFit : Lookup.TableFit w b (table w rs) :=
    fun r m=>entryFit r ((radix_perm w (rows rs)).subset m)
  have ordered : Ordered (table w rs) := radix_pairwise (fun r m=>(entryFit r m).1)
  have sortRun := sort.invoke StableRadix.stopped (StableRadix.runs_sharp w (rows rs))
    (m:=start w rs targets) (s:=mid)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (i|b) h
      · cases i <;> try rfl
        have impossible := h.symm.trans (sort.forward .src (.inl .values) rfl)
        cases impossible
      · cases b <;> rfl)
  have report := Lookup.runs_keys queryFit count tableFit ordered
  have lookupRun := read.invoke Lookup.stopped report (m:=mid) (s:=done w rs targets)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) h
      · have impossible := h.symm.trans (read.forward i (.inl i) rfl)
        cases impossible
      · rfl)
  simpa only [block,BulkMarkedRadixCm.block,price,table,length_radix] using sortRun.seq lookupRun

end NarrowOddTargetLookupCm

#print axioms NarrowOddTargetLookupCm.reached
#print axioms NarrowOddTargetLookupCm.ticketStream
