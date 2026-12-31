/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBandTargetRowsCm
public import Batteries.Tactic.OpenPrivate
import all BulkMarkedRadixCm
import all NarrowBandTargetRowsCm

@[expose] public section

/-! Stable radix keeps the first reached pair for each requested
rational parent. The native lookup preserves original target tickets. -/
noncomputable section
namespace NarrowBandTargetLookupCm

open BitTape
open NarrowSourceRepliesCm (Item)
open NarrowBandTargetRowsCm (record rows)
open SparseSequentialJoin (lookup attach Ordered)
open ExpandedRadixRecoveryCm (injection)
open BandArchiveRationalParityCm (Archive)

set_option maxRecDepth 35000
set_option maxHeartbeats 4500000

def table (w : ℕ) (items : List Item) := radix w (rows items)
def first (p : ℕ) (items : List Item) : Option Item :=
  items.find? (fun s=>s.source.archive.parent == p && s.bulk.isSome)

private theorem lookup_filter {V : Type} (k : ℕ) (xs : List (ℕ×V)) :
    lookup k xs=((xs.filter (fun x=>x.1 == k)).head?).map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    obtain ⟨j,v⟩ := x
    by_cases same : j=k
    · subst j
      simp [lookup]
    · simp [lookup,Ne.symm same,same,ih]

theorem stable (w p : ℕ) (rs : List Item) :
    lookup p (table w rs) = (first p rs).map (fun s=>TreeIO.word s.reply) := by
  unfold table rows first
  rw [lookup_filter,radix_filter,←lookup_filter]
  induction rs with
  | nil => rfl
  | cons s tail ih =>
    by_cases same : s.source.archive.parent=p
    · cases h : s.bulk <;> simp [record,h,same,lookup,ih]
    · cases h : s.bulk <;> simp [record,h,same,Ne.symm same,lookup,ih]

def replies (w : ℕ) (rs : List Item) (targets : List ℕ) :=
  attach targets.zipIdx (table w rs)

theorem exact_replies (w : ℕ) (rs : List Item) (targets : List ℕ) :
    replies w rs targets = targets.zipIdx.filterMap (fun t=>
      (first t.1 rs).map (fun s=>(t.2,TreeIO.word s.reply))) := by
  unfold replies attach
  apply List.filterMap_congr
  intro t _
  rw [stable,Option.map_map]
  rfl

private theorem supply_iff (p : ℕ) (rs : List Item) :
    (∃ v,(p,v)∈rows rs) ↔ ∃ s∈rs,s.source.archive.parent=p ∧ s.bulk.isSome=true := by
  constructor
  · rintro ⟨v,mem⟩
    obtain ⟨s,inside,word⟩ := List.mem_filterMap.mp mem
    cases h : s.bulk with
    | none => simp [record,h] at word
    | some b =>
      have number := congrArg Prod.fst (Option.some.inj (by simpa only [record,h,Option.map_some] using word))
      exact ⟨s,inside,number,by simp [h]⟩
  · rintro ⟨s,mem,parent,has⟩
    cases h : s.bulk with
    | none => simp [h] at has
    | some b =>
      refine ⟨TreeIO.word s.reply,List.mem_filterMap.mpr ⟨s,mem,?_⟩⟩
      simp [record,h,parent]

theorem ticket {w : ℕ} {rs : List Item} {targets : List ℕ} {i p : ℕ}
    (request : targets[i]?=some p) :
    (∃ v,(i,v)∈replies w rs targets) ↔ ∃ s∈rs,s.source.archive.parent=p ∧ s.bulk.isSome=true := by
  have own : (p,i) ∈ targets.zipIdx := List.mem_iff_getElem?.mpr ⟨i,by
    simp [List.getElem?_zipIdx,request]⟩
  constructor
  · rintro ⟨v,found⟩
    obtain ⟨q,m,look⟩ := Lookup.reply_iff.mp found
    obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp m
    cases e : targets[j]? with
    | none => simp [List.getElem?_zipIdx,e] at h
    | some t =>
      have both : (t,j)=(q,i) := by simpa [List.getElem?_zipIdx,e] using h
      obtain ⟨tag,index⟩ := Prod.mk.inj both
      subst j
      rw [request] at e
      cases e
      subst q
      exact (supply_iff p rs).mp ⟨v,(radix_perm w (rows rs)).subset (Lookup.lookup_mem look)⟩
  · intro h
    obtain ⟨v,mem⟩ := (supply_iff p rs).mpr h
    obtain ⟨x,found⟩ := BulkMarkedRadixCm.some_of_tag _ p
      ⟨v,(radix_perm w (rows rs)).symm.subset mem⟩
    exact ⟨x,Lookup.reply_iff.mpr ⟨p,own,found⟩⟩

theorem paired {w : ℕ} {rs : List Item} {targets : List ℕ} {i p : ℕ} {v : List Bool}
    (request : targets[i]?=some p) (hit : (i,v)∈replies w rs targets)
    (matched : ∀ s∈rs,s.good) :
    ∃ s∈rs, ∃ b : Archive, s.source.archive.parent=p ∧ s.bulk=some b ∧
      first p rs=some s ∧ PairedBandShellCm.Match s.source b ∧
      v=TreeIO.word (PairedBandShellCm.pairReply s.source.archive.tree b.tree .nil) := by
  rw [exact_replies] at hit
  obtain ⟨⟨q,j⟩,issued,h⟩ := List.mem_filterMap.mp hit
  obtain ⟨s,found,same⟩ := Option.map_eq_some_iff.mp h
  have eq : j=i := (Prod.mk.inj same).1
  subst j
  obtain ⟨k,atK⟩ := List.mem_iff_getElem?.mp issued
  cases e : targets[k]? with
  | none => simp [List.getElem?_zipIdx,e] at atK
  | some t =>
    have both : (t,k)=(q,i) := by simpa [List.getElem?_zipIdx,e] using atK
    obtain ⟨tag,index⟩ := Prod.mk.inj both
    subst k
    rw [request] at e
    cases e
    subst q
    have mem : s∈rs := List.mem_of_find?_eq_some found
    have good := List.find?_some found
    have keys : s.source.archive.parent=p := by
      exact beq_iff_eq.mp (((Bool.and_eq_true _ _).mp) good).1
    cases bulk : s.bulk with
    | none => simp [bulk] at good
    | some b =>
      have m := matched s mem b (by simp [bulk])
      refine ⟨s,mem,b,keys,bulk,found,m,?_⟩
      have exactWord := (Prod.mk.inj same).2.symm
      simpa only [Item.reply,bulk,Option.map_some,NarrowSourceRepliesPairCm.reply] using exactWord

abbrev Tape := BulkMarkedRadixCm.Tape
def block := BulkMarkedRadixCm.block
def resultAt : Tape := .inl .result

def start (w : ℕ) (rs : List Item) (targets : List ℕ) : Store Tape Cell :=
  BulkMarkedRadixCm.bank (Lookup.store (Lookup.requests w targets.zipIdx) (BitTape.input w (rows rs)) []) [] []

def done (w : ℕ) (rs : List Item) (targets : List ℕ) : Store Tape Cell :=
  BulkMarkedRadixCm.bank (Lookup.store [] (BitTape.output w (table w rs))
    (BitTape.output w (replies w rs targets))) [] []

def price (w b : ℕ) (rs : List Item) (targets : List ℕ) :=
  w*(3*(BitTape.input w (rows rs)).length+3)+1+1+Lookup.price w b targets.length (rows rs).length

open private sort read from BulkMarkedRadixCm in
theorem reached (w b : ℕ) (rs : List Item) (targets : List ℕ)
    (queryFit : ∀ p∈targets,p<2^w) (count : targets.length≤2^w)
    (entryFit : ∀ r∈rows rs,r.1<2^w ∧ r.2.length≤b) :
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

end NarrowBandTargetLookupCm

#print axioms NarrowBandTargetLookupCm.exact_replies
#print axioms NarrowBandTargetLookupCm.ticket
#print axioms NarrowBandTargetLookupCm.paired
#print axioms NarrowBandTargetLookupCm.reached
