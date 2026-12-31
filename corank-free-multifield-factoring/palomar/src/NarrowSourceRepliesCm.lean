/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowSourceRepliesFencesCm
public import NarrowSourceRepliesPairCm
public import BulkMarkedRadixCm

public section

/-! Regroup the reached radix replies by consecutive label tickets.
Each source contributes one reply, with a checked match for any hit. -/
noncomputable section
namespace NarrowSourceRepliesCm

open BitTape BitXCode BitTape.Packing
open BandShellRequestsCm (Request Label labels)
open BandArchiveRationalParityCm (Archive)
open SparseSequentialJoin (attach)
open BulkMarkedRadixCm (Entry table keys)
open ExpandedRadixRecoveryCm (injection)
open NarrowSourceRepliesFencesCm (lastTicket span fence fences)

set_option maxRecDepth 35000
set_option maxHeartbeats 5400000
set_option synthInstance.maxSize 100000

abbrev Tape := NarrowSourceRepliesPairCm.Tape

private def select := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def lap := (select.subcall BulkMatchedSelectCm.block).seq NarrowSourceRepliesPairCm.block
def block := lap.loop NarrowSourceRepliesPairCm.fencesAt

@[expose] def localReplies (w : ℕ) (es : List Entry) (start : ℕ) (r : Request) :=
  attach ((keys (labels r)).zipIdx start) (table w es)

@[expose] def replies (w : ℕ) (es : List Entry) (start : ℕ) (rs : List Request) :=
  attach ((keys (rs.flatMap labels)).zipIdx start) (table w es)

theorem replies_cons (w : ℕ) (es : List Entry) (i : ℕ) (r : Request) (rs : List Request) :
    replies w es i (r::rs)=localReplies w es i r++replies w es (lastTicket i r) rs := by
  simp [replies,localReplies,lastTicket,keys,attach,List.flatMap_cons,List.zipIdx_append]

theorem ticket_window {ls : List Label} {w start : ℕ} {es : List Entry} {p : Row}
    (found : p∈attach ((keys ls).zipIdx start) (table w es)) :
    start≤p.1 ∧ p.1<start+ls.length := by
  obtain ⟨key,mem,_⟩ := Lookup.reply_iff.mp found
  simpa [keys] using (Lookup.zip_ticket_bounds mem).2

theorem reply_entry {w i : ℕ} {es : List Entry} {r : Request} {p : Row}
    (found : p∈localReplies w es i r) :
    ∃ e∈es, e.tag∈labels r ∧ p.2=TreeIO.word e.witness.tree ∧ PairedBandShellCm.Match r e.witness := by
  obtain ⟨k,mem,v⟩ := Lookup.reply_iff.mp found
  have keyMember := (Lookup.zip_ticket_bounds mem).1
  obtain ⟨l,hit,code⟩ := List.mem_map.mp keyMember
  have looked : SparseSequentialJoin.lookup (BulkMarkedDictionaryCm.key l) (table w es)=some p.2 :=
    code.symm ▸ v
  obtain ⟨e,haveEntry,same,exactPayload⟩ := BulkMarkedRadixCm.found looked
  rw [same] at hit
  exact ⟨e,haveEntry,hit,exactPayload,⟨e.mode,e.tag,hit,e.field,e.parent,e.slope⟩⟩

private theorem replies_entry {w start : ℕ} {rs : List Request} {es : List Entry} {p : Row}
    (found : p∈replies w es start rs) :
    ∃ e∈es,p.2=TreeIO.word e.witness.tree := by
  obtain ⟨k,mem,v⟩ := Lookup.reply_iff.mp found
  have keyMember := (Lookup.zip_ticket_bounds mem).1
  obtain ⟨l,_,code⟩ := List.mem_map.mp keyMember
  have looked : SparseSequentialJoin.lookup (BulkMarkedDictionaryCm.key l) (table w es)=some p.2 :=
    code.symm ▸ v
  obtain ⟨e,haveEntry,_,payload⟩ := BulkMarkedRadixCm.found looked
  exact ⟨e,haveEntry,payload⟩

private theorem nonemptyWord (x : T) : TreeIO.word x≠[] := by cases x <;> simp [TreeIO.word]

structure Item where
  source : Request
  bulk : Option Archive
  tickets : ℕ

@[expose] def Item.reply (s : Item) := NarrowSourceRepliesPairCm.reply s.source.archive.tree (s.bulk.map Archive.tree)
@[expose] def Item.good (s : Item) : Prop := ∀ b ∈ s.bulk.toList, PairedBandShellCm.Match s.source b
@[expose] def Item.fee (w b : ℕ) (s : Item) :=
  BulkMatchedSelectCm.fee w b s.tickets+1+NarrowSourceRepliesPairCm.fee w s.source.archive.tree (s.bulk.map Archive.tree)

@[expose] def exactHits (w : ℕ) (es : List Entry) : ℕ → List Item → Prop
  | _,[]=>True
  | i,item::rest=>
    item.tickets=(localReplies w es i item.source).length ∧
      BulkMatchedSelectCm.selected [] (localReplies w es i item.source)=(item.bulk.elim [] (fun a=>TreeIO.tape a.tree)) ∧
      (item.bulk=none ↔ localReplies w es i item.source=[]) ∧
      exactHits w es (lastTicket i item.source) rest

@[expose] def fee (w b : ℕ) (items : List Item) := (items.map (Item.fee w b)).sum+2*items.length+1

@[expose] def archive (items : List Item) := batch Item.reply items

theorem selected_match (w start : ℕ) (es : List Entry) (r : Request) :
    ∃ bulk : Option Archive,
      BulkMatchedSelectCm.selected [] (localReplies w es start r)=(bulk.elim [] (fun a=>TreeIO.tape a.tree)) ∧
      (∀ a∈bulk.toList, PairedBandShellCm.Match r a) ∧
      (bulk=none ↔ localReplies w es start r=[]) := by
  cases found : localReplies w es start r with
  | nil => exact ⟨none,rfl,by simp,by simp⟩
  | cons p ps =>
    have member : p∈localReplies w es start r := by rw [found]; exact List.mem_cons_self
    obtain ⟨e,_,_,body,paired⟩ := reply_entry member
    refine ⟨some e.witness,?_,?_,by simp⟩
    · simp [BulkMatchedSelectCm.selected,body,TreeIO.tape]
    · intro a seen
      have same := (List.mem_singleton.mp seen)
      subst a
      exact paired

private theorem one (w b start : ℕ) (es : List Entry) (r : Request) (rest : List Request)
    (out : List Cell) (total : start+span (r::rest)<2^w)
    (dataFit : ∀ e∈es,(TreeIO.word e.witness.tree).length≤b) :
    ∃ item : Item, item.source=r ∧ item.good ∧ item.tickets=(localReplies w es start r).length ∧
      BulkMatchedSelectCm.selected [] (localReplies w es start r)=(item.bulk.elim [] (fun a=>TreeIO.tape a.tree)) ∧
      (item.bulk=none ↔ localReplies w es start r=[]) ∧
      lap.Exec (NarrowSourceRepliesPairCm.bank (BitTape.output w (fences w start (r::rest)))
        (BitTape.output w (replies w es start (r::rest))) [] [] [] [] [] out)
        (NarrowSourceRepliesPairCm.bank (BitTape.output w (fences w (lastTicket start r) rest))
          (BitTape.output w (replies w es (lastTicket start r) rest)) [] [] [] [] []
          ((segment item.reply).reverse++out)) (item.fee w b) := by
  let stop := lastTicket start r
  let yes := localReplies w es start r
  let remaining := replies w es stop rest
  let a := r.archive.tree
  let after := BitTape.output w (fences w stop rest)
  let before := BitTape.ready w (stop,TreeIO.word a)++after
  let tail := BitTape.output w remaining
  let all := BitTape.output w (yes++remaining)
  obtain ⟨bulk,selected,good,empty⟩ := selected_match w start es r
  let item : Item := ⟨r,bulk,yes.length⟩
  have boundary : stop+span rest<2^w := by
    simpa only [stop,lastTicket,span,List.map_cons,List.sum_cons,Nat.add_assoc] using total
  have fit (x : Row) (h : x∈yes++remaining) : x.1<2^w ∧ x.2.length≤b := by
    have hit : x∈replies w es start (r::rest) := by rwa [replies_cons]
    have range := ticket_window hit
    have count : ((r::rest).flatMap labels).length=span (r::rest) := by
      exact List.length_flatMap
    rw [count] at range
    obtain ⟨e,mem,field⟩ := replies_entry hit
    exact ⟨range.2.trans total,field ▸ dataFit e mem⟩
  have inRow (x : Row) (h : x∈yes) : x.1<stop ∧ x.2≠[] := by
    have range := ticket_window h
    obtain ⟨e,_,_,body,_⟩ := reply_entry h
    exact ⟨range.2,body ▸ nonemptyWord _⟩
  have outside (x : Row) (h : x∈remaining) : stop≤x.1 :=
    (ticket_window h).1
  let chosen := bulk.elim [] (fun a=>TreeIO.tape a.tree)
  let state (edges values saved : List Cell) := NarrowSourceRepliesPairCm.bank edges values [] saved [] [] [] out
  have split := BulkMatchedSelectCm.reached w b stop (TreeIO.word a) after [] yes remaining
    ((Nat.le_add_right _ _).trans_lt boundary) fit inRow outside
  rw [selected] at split
  have picked := select.subrun split (m:=state before all []) (s:=state before tail chosen)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|q) off
      · rw [select.forward i (.inl i) rfl] at off
        cases off
      · rcases q with p|u
        · cases p <;> rfl
        · cases u; rfl)
  have treeNonempty (x : T) (h : x∈(bulk.map Archive.tree).toList) : x≠.nil := by
    cases bulk with
    | none => simp at h
    | some a =>
      have same : x=a.tree := by simpa using h
      rw [same]
      nofun
  have paired := NarrowSourceRepliesPairCm.reached w stop a (bulk.map Archive.tree) after tail out treeNonempty
  have native : ((bulk.map Archive.tree).elim [] TreeIO.tape)=chosen := by cases bulk <;> rfl
  rw [native] at paired
  have stored := picked.seq paired
  refine ⟨item,rfl,good,rfl,selected,empty,?_⟩
  simpa only [lap,fee,Item.fee,Item.reply,item,stop,a,before,after,tail,all,yes,remaining,state,fences,
    BitTape.output,BitTape.block,BitTape.ready,fence,List.flatMap_cons,replies_cons,chosen] using stored

theorem reached (w b : ℕ) (es : List Entry) (rs : List Request) (start : ℕ)
    (total : start+span rs<2^w) (dataFit : ∀ e∈es,(TreeIO.word e.witness.tree).length≤b)
    (prior : List Cell) :
    ∃ items : List Item, items.map Item.source=rs ∧ (∀ s∈items,s.good) ∧ exactHits w es start items ∧
      block.Exec (NarrowSourceRepliesPairCm.bank (BitTape.output w (fences w start rs))
        (BitTape.output w (replies w es start rs)) [] [] [] [] [] prior)
        (NarrowSourceRepliesPairCm.bank [] [] [] [] [] [] [] ((archive items).reverse++prior))
        (fee w b items) := by
  induction rs generalizing start prior with
  | nil =>
    refine ⟨[],rfl,?_,trivial,?_⟩
    · intro item h
      cases h
    · exact Block.exit lap (i:=NarrowSourceRepliesPairCm.fencesAt)
        (m:=NarrowSourceRepliesPairCm.bank [] [] [] [] [] [] [] prior) rfl
  | cons r rs ih =>
    have bound : lastTicket start r+span rs<2^w := by
      simpa only [lastTicket,span,List.map_cons,List.sum_cons,Nat.add_assoc] using total
    obtain ⟨a,src,good,count,payload,empty,step⟩ := one w b start es r rs prior total dataFit
    obtain ⟨out,origins,checked,hits,tail⟩ := ih (start:=lastTicket start r) (prior:=(segment a.reply).reverse++prior) bound
    have occupied : (NarrowSourceRepliesPairCm.bank (BitTape.output w (fences w start (r::rs)))
        (BitTape.output w (replies w es start (r::rs))) [] [] [] [] [] prior)
        NarrowSourceRepliesPairCm.fencesAt ≠ [] := by
      change BitTape.output w (fences w start (r::rs))≠[]
      simp [fences,BitTape.output,BitTape.block,BitTape.stage,BitTape.pack,digits,bits]
    refine ⟨a::out,by simp [src,origins],?_,?_,?_⟩
    · intro s h
      rcases List.mem_cons.mp h with rfl|mem
      · exact good
      · exact checked s mem
    · simpa only [exactHits,src] using And.intro count (And.intro payload (And.intro empty hits))
    · have merged := step.iter occupied tail
      simpa only [block,archive,batch,fee,List.flatMap_cons,List.reverse_append,List.append_assoc,List.map_cons,
        List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using merged

theorem matched_band (w b : ℕ) (es : List Entry) (rs : List Request)
    (total : span rs<2^w) (dataFit : ∀ e∈es,(TreeIO.word e.witness.tree).length≤b)
    (prior : List Cell) :
    ∃ items : List Item, items.map Item.source=rs ∧ (∀ s∈items,s.good) ∧ exactHits w es 0 items ∧
      block.Exec (NarrowSourceRepliesPairCm.bank (BitTape.output w (fences w 0 rs))
        ((BulkMarkedRadixCm.done w es (rs.flatMap labels)) (.inl .result)) [] [] [] [] [] prior)
        (NarrowSourceRepliesPairCm.bank [] [] [] [] [] [] [] ((archive items).reverse++prior))
        (fee w b items) :=
  reached w b es rs 0 (by simpa only [Nat.zero_add] using total) dataFit prior

theorem hasReply {w start : ℕ} {es : List Entry} {r : Request}
    (covered : ∃ l∈labels r, ∃ e∈es,e.tag=l) : localReplies w es start r≠[] := by
  obtain ⟨l,needed,e,supplied,belongs⟩ := covered
  have inTable : (BulkMarkedDictionaryCm.key l,TreeIO.word e.witness.tree)∈table w es := by
    apply (radix_perm w (BulkMarkedRadixCm.rows es)).symm.subset
    exact List.mem_map.mpr ⟨e,supplied,by simp [Entry.record,belongs]⟩
  obtain ⟨payload,found⟩ := BulkMarkedRadixCm.some_of_tag _ _ ⟨_,inTable⟩
  have keyMember : BulkMarkedDictionaryCm.key l∈keys (labels r) := List.mem_map_of_mem needed
  obtain ⟨ticket,position⟩ := List.mem_iff_getElem?.mp keyMember
  have issued : (BulkMarkedDictionaryCm.key l,start+ticket)∈(keys (labels r)).zipIdx start := by
    apply List.mem_iff_getElem?.mpr
    exact ⟨ticket,by simp [List.getElem?_zipIdx,position]⟩
  have response : (start+ticket,payload)∈localReplies w es start r := Lookup.reply_iff.mpr ⟨_,issued,found⟩
  intro empty
  rw [empty] at response
  cases response

theorem all_hit {w start : ℕ} {es : List Entry} {items : List Item}
    (proof : exactHits w es start items)
    (coverage : ∀ item∈items,∃ l∈labels item.source,∃ e∈es,e.tag=l) :
    ∀ item∈items,item.bulk.isSome=true := by
  induction items generalizing start with
  | nil => intro item h; cases h
  | cons a tail ih =>
    intro item h
    rcases List.mem_cons.mp h with same|mem
    · subst item
      have found := hasReply (w:=w) (start:=start) (coverage a List.mem_cons_self)
      cases e : a.bulk with
      | none => exact (found (proof.2.2.1.mp e)).elim
      | some b => rfl
    · exact ih (start:=lastTicket start a.source) proof.2.2.2 (fun b h=>coverage b (List.mem_cons_of_mem _ h)) _ mem

end NarrowSourceRepliesCm

#print axioms NarrowSourceRepliesCm.matched_band
