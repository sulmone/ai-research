/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddLiveCommitCm
public import NarrowOddSourceFencesCm
public import NarrowSourceRepliesCm
public import Batteries.Tactic.OpenPrivate
public import PrivateRowChronologyCm
import all PrivateRowChronologyCm
import all NarrowOddHitSelectCm
import all NarrowOddCertificateCommitCm

public section

/-! Consume the exact next reached source fence and every matching
lookup reply before that fence. Emit the resulting complete certificate
or the absent marker, preserving the unread fence and reply suffixes. -/
noncomputable section
namespace NarrowOddSourceLapCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape word width)
open BandShellRequestsCm (Request)
open BandArchiveRationalParityCm (Archive)
open NarrowOddLiveCommitCm (chosen found wanted start ScanFits)
open ExpandedRadixRecoveryCm (injection)
open private transfer transferExec finish from PrivateRowChronologyCm

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8500000

abbrev Bulk := BulkMatchedSelectCm.Tape
abbrev Tape := Bulk⊕(Walk.Port⊕(Walk.Port⊕Unit))

@[expose] def bank (bulk : Store Bulk Cell) (order pick : Store Walk.Port Cell) (journal : List Cell) :
    Store Tape Cell := Sum.elim bulk (Sum.elim order (Sum.elim pick (fun _=>journal)))

@[expose] def fenceAt : Tape := .inl BulkMatchedSelectCm.fenceAt
@[expose] def repliesAt : Tape := .inl BulkMatchedSelectCm.repliesAt
@[expose] def journalAt : Tape := .inr (.inr (.inr ()))

private def bulkLink := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def sourcePort : BulkMatchedPayloadCm.Tape → Tape
  | .source => fenceAt
  | .scratch => .inl BulkMatchedSelectCm.scratchAt
  | .output => .inr (.inr (.inl .ctx))
private def sourceLink := injection sourcePort (by
  intro i j h
  cases i <;> cases j <;> cases h <;> rfl)

private def orderPort : Walk.Port→Tape
  | .src => .inl BulkMatchedSelectCm.chosenAt
  | .out => .inr (.inr (.inl .src))
  | p => .inr (.inl p)
private def orderLink := injection orderPort (by
  intro i j h
  cases i <;> cases j <;> cases h <;> rfl)

private def pickLink := injection (fun p : Walk.Port=>(.inr (.inr (.inl p)):Tape))
  (fun _ _ h=>Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))

private def sealPort : Bool→Tape
  | false => .inr (.inr (.inl .ctx))
  | true => journalAt
private def sealLink := injection sealPort (by
  intro i j h
  cases i <;> cases j <;> cases h <;> rfl)

private theorem off {I : Type} (l : Link I Tape) (p : Tape) (h : l.fromSlot p=none)
    (i : I) (same : l.toSlot i=some p) : False := by
  rw [l.forward i p same] at h
  cases h

def lap := ((((bulkLink.subcall BulkMatchedCollectAllCm.block).seq
  (sourceLink.subcall (BulkMatchedPayloadCm.block true))).seq
  (orderLink.subcall NarrowAllHitChronologyCm.block)).seq
  (pickLink.subcall NarrowOddLiveCommitCm.block)).seq
  (sealLink.subcall (transfer (some .last)))

def block := lap.loop fenceAt

@[expose] def output (s : Request) (hits : List Archive) :=
  NarrowOddCertificateCommitCm.selectedTree s.archive (chosen s hits) (wanted s) (found s hits)

@[expose] def state (fences replies journal : List Cell) :=
  bank (BulkMatchedSelectCm.bank fences replies [] [] []) (Walk.place [] .nil [])
    (Walk.bank [] [] [] [] []) journal

@[expose] def price (w b M W S B : ℕ) (s : Request) (hits : List Archive) :=
  BulkMatchedCollectAllCm.fee w b hits.length+1+
    BulkMatchedPayloadCm.fee true w (word (BandShellRequestsCm.input s))+1+
    NarrowAllHitChronologyCm.price M hits.length+1+NarrowOddLiveCommitCm.price s hits W S B+
    1+(width (output s hits)+1)

theorem reached (w b limit M W S B : ℕ) (s : Request)
    (tickets unread : List Row) (hits : List Archive) (suffix journal : List Cell)
    (exactHits : tickets.map Prod.snd=hits.map (word ∘ Archive.tree))
    (fence : limit<2^w) (fit : ∀ r∈tickets++unread,r.1<2^w ∧ r.2.length≤b)
    (inside : ∀ r∈tickets,r.1<limit) (outside : ∀ r∈unread,limit≤r.1)
    (chronology : ∀ a∈hits,NarrowAllHitChronologyCm.room a.tree≤M) (nonzero : 1≤M)
    (fitPrime : ∀ e∈NarrowOddSourceNeedCm.terms s,e.1.size≤W)
    (fitScan : ScanFits S s.archive (wanted s) (start s) hits)
    (fitCommit : NarrowOddCertificateCommitCm.CollectFits B s.archive (wanted s) (found s hits) [] (chosen s hits)) :
    lap.Exec
      (state (BitTape.ready w (limit,word (BandShellRequestsCm.input s))++suffix)
        (BitTape.output w (tickets++unread)) journal)
      (state suffix (BitTape.output w unread) ((segment (output s hits)).reverse++journal))
      (price w b M W S B s hits) := by
  let req := BandShellRequestsCm.input s
  let fs := BitTape.ready w (limit,word req)++suffix
  let ws := BitTape.output w unread
  let saved := BulkMatchedCollectAllCm.collected [] tickets
  let stand := Walk.place [] .nil []
  let staged (f replies bulk : List Cell) (reader : Store Walk.Port Cell) (log : List Cell) :=
    bank (BulkMatchedSelectCm.bank f replies [] bulk []) stand reader log
  let before : Store Walk.Port Cell := Walk.bank [] [] [] [] []
  let source := Walk.place [] req []
  let ready := Walk.place (NarrowOddHitSelectCm.stream hits) req []
  let complete := Walk.place [] (output s hits) []
  have take := bulkLink.subrun
    (BulkMatchedCollectAllCm.reached w b limit (word req) suffix [] tickets unread fence fit inside outside)
    (m:=state fs (BitTape.output w (tickets++unread)) journal) (s :=staged fs ws saved before journal)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) h
      · exact (off bulkLink _ h i rfl).elim
      · rfl)
  have pull := sourceLink.subrun (BulkMatchedPayloadCm.reached true w limit (word req) suffix [])
    (m :=staged fs ws saved before journal) (s :=staged suffix ws saved source journal)
    (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> first | rfl | exact List.append_nil _)
    (by
      rintro ((i|i)|(i|(i|u))) h
      · cases i <;> first | rfl | exact (off sourceLink _ h .source rfl).elim
      · cases i <;> rfl
      · cases i <;> rfl
      · cases i <;> first | rfl | exact (off sourceLink _ h .output rfl).elim
      · cases u; rfl)
  have exactWord : tickets.map Prod.snd=(hits.map Archive.tree).map word := by
    simpa only [List.map_map] using exactHits
  have widthFit : ∀ a∈hits.map Archive.tree,NarrowAllHitChronologyCm.room a≤M := by
    intro x mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    exact chronology a ha
  have sorted := NarrowAllHitChronologyCm.allHits tickets (hits.map Archive.tree) exactWord M widthFit nonzero
  have display : batch id (hits.map Archive.tree)=NarrowOddHitSelectCm.stream hits := by
    simp only [NarrowOddHitSelectCm.stream,batch,List.flatMap_map,id_eq]
  have size := congrArg List.length exactHits
  simp only [List.length_map] at size
  rw [display,List.length_map] at sorted
  have timeOrder := orderLink.subrun sorted (m :=staged suffix ws saved source journal)
    (s :=staged suffix ws [] ready journal) (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((i|i)|(i|(i|u))) h
      · cases i <;> rfl
      · cases i <;> first | rfl | exact (off orderLink _ h .src rfl).elim
      · cases i <;> rfl
      · cases i <;> first | rfl | exact (off orderLink _ h .out rfl).elim
      · cases u; rfl)
  have selected := pickLink.subrun
    (NarrowOddLiveCommitCm.reached s hits W S B fitPrime fitScan fitCommit)
    (m :=staged suffix ws [] ready journal) (s :=staged suffix ws [] complete journal)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(_|(i|_))) h
      · rfl
      · rfl
      · exact (off pickLink _ h i rfl).elim
      · rfl)
  have capture := transferExec (some .last) (tape (output s hits)) journal
  have shape : finish (some .last) ((tape (output s hits)).reverse++journal)=
      (segment (output s hits)).reverse++journal := by
    rw [Packing.segment,List.reverse_append,List.reverse_singleton]
    rfl
  rw [shape,TreeIO.tape_len] at capture
  have sealed := sealLink.subrun capture (m :=staged suffix ws [] complete journal)
    (s:=state suffix ws ((segment (output s hits)).reverse++journal))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (_|(_|(i|u))) h
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (off sealLink _ h false rfl).elim
      · cases u
        exact (off sealLink _ h true rfl).elim)
  simpa only [lap,price,size,Nat.add_assoc] using ((((take.seq pull).seq timeOrder).seq selected).seq sealed)

theorem witnesses {w i : ℕ} {es : List BulkMarkedRadixCm.Entry} {r : Request} :
    ∃ hs : List Archive,
      (NarrowSourceRepliesCm.localReplies w es i r).map Prod.snd=hs.map (word ∘ Archive.tree) ∧
      ∀ a∈hs,PairedBandShellCm.Match r a := by
  let tickets := NarrowSourceRepliesCm.localReplies w es i r
  have build (ps : List Row) (inside : ∀ p∈ps,p∈tickets) :
      ∃ hs : List Archive,ps.map Prod.snd=hs.map (word ∘ Archive.tree) ∧
        ∀ a∈hs,PairedBandShellCm.Match r a := by
    induction ps with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons p ps ih =>
      obtain ⟨e,_,_,wordExact,matched⟩ := NarrowSourceRepliesCm.reply_entry (inside p List.mem_cons_self)
      obtain ⟨hs,out,good⟩ := ih (fun q h=>inside q (List.mem_cons_of_mem _ h))
      refine ⟨e.witness::hs,?_,?_⟩
      · exact congrArg₂ List.cons wordExact out
      · intro a h
        rcases List.mem_cons.mp h with rfl|tail
        · exact matched
        · exact good a tail
  exact build tickets (fun _ h=>h)

end NarrowOddSourceLapCm

#print axioms NarrowOddSourceLapCm.reached
#print axioms NarrowOddSourceLapCm.witnesses
