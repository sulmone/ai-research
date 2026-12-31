/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BulkMarkedDictionaryCm
public import BitTapeLookupTickets
public import ExpandedRadixRecoveryCm
import all BitTapeLookupTickets

public section

/-! Batch all field, prime and slope joins for a band on sequential
tapes. Each reply keeps the original source label ticket. -/
noncomputable section
namespace BulkMarkedRadixCm

open BitTape BitXCode
open BandShellRequestsCm (Label)
open BandArchiveRationalParityCm (Archive)
open BulkMarkedDictionaryCm (key key_injective)
open SparseSequentialJoin (lookup attach Ordered)
open ExpandedRadixRecoveryCm (injection)

set_option maxRecDepth 31000
set_option maxHeartbeats 4700000

structure Entry where
  tag : Label
  witness : Archive
  mode : witness.bulk=true
  field : witness.field=tag.field
  parent : witness.parent=tag.prime
  slope : witness.slope=tag.slope

@[expose] def Entry.record (e : Entry) : Row := (key e.tag, TreeIO.word e.witness.tree)

@[expose] def rows (es : List Entry) := es.map Entry.record
@[expose] def table (w : ℕ) (es : List Entry) := radix w (rows es)
@[expose] def keys (ls : List Label) := ls.map key

theorem some_of_tag {V : Type} (rs : List (ℕ×V)) (k : ℕ)
    (h : ∃ v, (k,v)∈rs) : ∃ v, lookup k rs = some v := by
  induction rs with
  | nil => obtain ⟨_,m⟩ := h; cases m
  | cons r rs ih =>
    obtain ⟨v,m⟩ := h
    obtain ⟨i,u⟩ := r
    by_cases same : k=i
    · subst i
      exact ⟨u,by simp [lookup]⟩
    · have later : (k,v)∈rs := (List.mem_cons.mp m).resolve_left
        (fun e=>same (congrArg Prod.fst e))
      simpa [lookup,same] using ih ⟨v,later⟩

theorem found {w : ℕ} {es : List Entry} {tag : Label} {payload : List Bool}
    (v : lookup (key tag) (table w es) = some payload) :
    ∃ e ∈ es, tag=e.tag ∧ payload=TreeIO.word e.witness.tree := by
  have mem := (radix_perm w (rows es)).subset (Lookup.lookup_mem v)
  obtain ⟨e,member,same⟩ := List.mem_map.mp mem
  exact ⟨e,member,key_injective (congrArg Prod.fst same).symm,(congrArg Prod.snd same).symm⟩

theorem exists_reply {w : ℕ} {es : List Entry} {ls : List Label} {i : ℕ} {tag : Label}
    (request : ls[i]? = some tag) (supply : ∃ e ∈ es, e.tag=tag) :
    ∃ e ∈ es, e.tag=tag ∧
      (i,TreeIO.word e.witness.tree) ∈ attach (keys ls).zipIdx (table w es) := by
  obtain ⟨e,available,same⟩ := supply
  have inTable : (key tag, TreeIO.word e.witness.tree) ∈ table w es := by
    apply (radix_perm w (rows es)).symm.subset
    exact List.mem_map.mpr ⟨e,available,by simp [Entry.record,same]⟩
  obtain ⟨payload,got⟩ := some_of_tag _ _ ⟨_,inTable⟩
  obtain ⟨chosen,present,mark,data⟩ := found got
  have issued : (keys ls)[i]? = some (key tag) := by simp [keys,request]
  have ticket : (key tag,i) ∈ (keys ls).zipIdx := by
    apply List.mem_iff_getElem?.mpr
    refine ⟨i,?_⟩
    simp [List.getElem?_zipIdx,issued]
  exact ⟨chosen,present,mark.symm,Lookup.reply_iff.mpr ⟨_,ticket,by simpa [data] using got⟩⟩

abbrev Tape := Lookup.Stack ⊕ Bool

@[expose] def bank (base : Store Lookup.Stack Cell) (zero one : List Cell) : Store Tape Cell :=
  Sum.elim base (fun i => if i then one else zero)

private def sortPort : StableRadix.Stack → Tape
  | .src => .inl .values
  | .zero => .inr false
  | .one => .inr true

private def sort := injection sortPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)
private def read := injection (J:=Tape) Sum.inl (fun _ _ h => Sum.inl.inj h)

def block := (sort.call StableRadix.rule .start .done StableRadix.stopped).seq
  (read.call Lookup.rule Lookup.start Lookup.done Lookup.stopped)

@[expose] def start (w : ℕ) (es : List Entry) (ls : List Label) : Store Tape Cell :=
  bank (Lookup.store (Lookup.requests w (keys ls).zipIdx) (BitTape.input w (rows es)) []) [] []

@[expose] def done (w : ℕ) (es : List Entry) (ls : List Label) : Store Tape Cell :=
  bank (Lookup.store [] (BitTape.output w (table w es))
    (BitTape.output w (attach (keys ls).zipIdx (table w es)))) [] []

@[expose] def price (w b : ℕ) (es : List Entry) (ls : List Label) :=
  w*(3*(BitTape.input w (rows es)).length+3)+1+1+Lookup.price w b ls.length es.length

theorem reached (w b : ℕ) (es : List Entry) (ls : List Label)
    (queryFit : ∀ l∈ls, key l<2^w) (count : ls.length≤2^w)
    (entryFit : ∀ e∈es, key e.tag<2^w ∧ (TreeIO.word e.witness.tree).length≤b) :
    block.Exec (start w es ls) (done w es ls) (price w b es ls) := by
  let req := Lookup.requests w (keys ls).zipIdx
  let mid := bank (Lookup.store req (BitTape.output w (table w es)) []) [] []
  have fit (r : Row) (seen : r∈rows es) : r.1<2^w ∧ r.2.length≤b := by
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp seen
    exact entryFit e m
  have tableFit : Lookup.TableFit w b (table w es) :=
    fun r m => fit r ((radix_perm w (rows es)).subset m)
  have ordered : Ordered (table w es) := radix_pairwise (fun r m=> (fit r m).1)
  have sortRun := sort.invoke StableRadix.stopped (StableRadix.runs_sharp w (rows es))
    (m:=start w es ls) (s:=mid)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (i | b) h
      · cases i <;> try rfl
        have impossible := h.symm.trans (sort.forward .src (.inl .values) rfl)
        cases impossible
      · cases b <;> rfl)
  have keyFit : ∀ k∈keys ls, k<2^w := by
    intro k mem
    obtain ⟨l,h,rfl⟩ := List.mem_map.mp mem
    exact queryFit l h
  have found := Lookup.runs_keys keyFit (by simpa [keys] using count) tableFit ordered
  have readRun := read.invoke Lookup.stopped found (m:=mid) (s:=done w es ls)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) h
      · have impossible := h.symm.trans (read.forward i (.inl i) rfl)
        cases impossible
      · rfl)
  simpa only [block,price,keys,table,rows,length_radix,List.length_map] using sortRun.seq readRun

end BulkMarkedRadixCm

#print axioms BulkMarkedRadixCm.exists_reply
#print axioms BulkMarkedRadixCm.reached
