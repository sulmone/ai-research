/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddSourceLapCm
public import NarrowSourceRepliesCostsCm
public import Batteries.Tactic.OpenPrivate
import all NarrowSourceRepliesCm
import all NarrowOddSourceLapCm
import all BulkMarkedRadixCm

@[expose] public section

/-! Process the actual chronological source fences against the one
ordinary bulk lookup result. Each source serializes one complete reply
or one absent marker. -/
noncomputable section
namespace NarrowOddSourceQueueCm

open BitTape BitTape.Packing
open BitXCode (T)
open TreeIO (word)
open BandArchiveRationalParityCm (Archive)
open BandShellRequestsCm (Request labels)
open NarrowSourceRepliesFencesCm (span lastTicket)
open NarrowSourceRepliesCm (replies localReplies)
open NarrowOddLiveCommitCm (chosen found wanted start ScanFits)
open NarrowOddSourceLapCm (state output)
open private replies_entry from NarrowSourceRepliesCm

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8400000

abbrev Entry := BulkMarkedRadixCm.Entry

structure Fits (s : Request) (hits : List Archive) (M W S B : ℕ) : Prop where
  order : ∀ a∈hits,NarrowAllHitChronologyCm.room a.tree ≤ M
  prime : ∀ e∈NarrowOddSourceNeedCm.terms s,e.1.size ≤ W
  scan : ScanFits S s.archive (wanted s) (start s) hits
  commit : NarrowOddCertificateCommitCm.CollectFits B s.archive (wanted s) (found s hits) [] (chosen s hits)

inductive Trace (w b M W S B : ℕ) (es : List Entry) :
    ℕ → List Request → List (List Archive) → ℕ → Prop
  | stop (i : ℕ) : Trace w b M W S B es i [] [] 1
  | step {i : ℕ} {s : Request} {ss : List Request} {hs : List Archive} {hss : List (List Archive)} {later : ℕ}
      (exactHits : (localReplies w es i s).map Prod.snd=hs.map (word ∘ Archive.tree))
      (fits : Fits s hs M W S B)
      (tail : Trace w b M W S B es (lastTicket i s) ss hss later) :
      Trace w b M W S B es i (s::ss) (hs::hss) (NarrowOddSourceLapCm.price w b M W S B s hs+2+later)

def certs : List Request→List (List Archive)→List T
  | s::ss,hs::hss => output s hs :: certs ss hss
  | _,_ => []

private theorem reply_fit {w b i : ℕ} {es : List Entry} {ss : List Request}
    (total : i+span ss<2^w) (bytes : ∀ e∈es,(word e.witness.tree).length ≤ b) :
    ∀ r∈replies w es i ss,r.1<2^w ∧ r.2.length ≤ b := by
  intro r inside
  have spanEq : (ss.flatMap labels).length=span ss := List.length_flatMap
  have bound := NarrowSourceRepliesCm.ticket_window inside
  rw [spanEq] at bound
  obtain ⟨e,seen,payload⟩ := replies_entry inside
  exact ⟨bound.2.trans total,payload ▸ bytes e seen⟩

theorem reached {w b M W S B i work : ℕ} {es : List Entry} {ss : List Request} {hss : List (List Archive)}
    (trace : Trace w b M W S B es i ss hss work) (journal : List Cell)
    (total : i+span ss<2^w) (bytes : ∀ e∈es,(word e.witness.tree).length ≤ b) (nonzero : 1 ≤ M) :
    NarrowOddSourceLapCm.block.Exec
      (state (BitTape.output w (NarrowOddSourceFencesCm.fences w i ss)) (BitTape.output w (replies w es i ss)) journal)
      (state [] [] ((batch id (certs ss hss)).reverse++journal)) work := by
  induction trace generalizing journal with
  | stop i =>
    simpa [certs,batch,NarrowOddSourceLapCm.block,NarrowOddSourceFencesCm.fences,
      replies,BulkMarkedRadixCm.keys,SparseSequentialJoin.attach,BitTape.output,BitTape.block] using
      Block.exit NarrowOddSourceLapCm.lap (i:=NarrowOddSourceLapCm.fenceAt) (m:=state [] [] journal) rfl
  | @step i s ss hs hss later same fits tail ih =>
    let stop := lastTicket i s
    let unread := replies w es stop ss
    let now := localReplies w es i s
    let next := BitTape.output w (NarrowOddSourceFencesCm.fences w stop ss)
    have nextTotal : stop+span ss<2^w := by
      simpa only [stop,lastTicket,span,List.map_cons,List.sum_cons,Nat.add_assoc] using total
    have one := NarrowOddSourceLapCm.reached w b stop M W S B s now unread hs next journal
      same ((Nat.le_add_right _ _).trans_lt nextTotal)
      (fun p h=>reply_fit total bytes p (by rwa [NarrowSourceRepliesCm.replies_cons]))
      (fun p h=>(NarrowSourceRepliesCm.ticket_window h).2)
      (fun p h=>(NarrowSourceRepliesCm.ticket_window h).1)
      fits.order nonzero fits.prime fits.scan fits.commit
    have following := ih ((segment (output s hs)).reverse++journal) nextTotal
    have openSource : state (BitTape.ready w (stop,word (BandShellRequestsCm.input s))++next)
        (BitTape.output w (now++unread)) journal NarrowOddSourceLapCm.fenceAt≠[] := by
      simp only [state, NarrowOddSourceLapCm.fenceAt, BulkMatchedSelectCm.fenceAt, BulkMatchedSelectCm.bank,
        NarrowOddSourceLapCm.bank, Merge.setup, Sum.elim_inl, BitTape.ready, BitTape.stage, BitTape.pack]
      simp [Merge.bank]
    simpa only [NarrowOddSourceLapCm.block,NarrowOddSourceFencesCm.fences,NarrowOddSourceFencesCm.fence,
      NarrowSourceRepliesCm.replies_cons,certs,batch,List.flatMap_cons,id_eq,BitTape.output,
      BitTape.block,BitTape.ready,List.reverse_append,List.append_assoc,stop,unread,now,next,Nat.add_assoc] using
      one.iter openSource following

theorem traces {w b M W S B : ℕ} {es : List Entry} :
    ∀ (i : ℕ) (ss : List Request),
      (∀ s∈ss,∀ hs : List Archive, (∀ a∈hs,PairedBandShellCm.Match s a) →
        hs.length≤(labels s).length → Fits s hs M W S B) →
      ∃ hss work,Trace w b M W S B es i ss hss work := by
  intro i ss
  induction ss generalizing i with
  | nil => intro _; exact ⟨[],1,.stop i⟩
  | cons s ss ih =>
    intro available
    obtain ⟨hs,exact,matched⟩ := NarrowOddSourceLapCm.witnesses (w:=w) (i:=i) (es:=es) (r:=s)
    have count := congrArg List.length exact
    simp only [List.length_map] at count
    have cap : (localReplies w es i s).length≤(labels s).length := by
      exact NarrowSourceRepliesCostsCm.local_count w es i s
    have f := available s List.mem_cons_self hs matched (count ▸ cap)
    obtain ⟨hss,work,tail⟩ := ih (lastTicket i s) (fun q h=>available q (List.mem_cons_of_mem _ h))
    exact ⟨hs::hss,_,.step exact f tail⟩

end NarrowOddSourceQueueCm

#print axioms NarrowOddSourceQueueCm.reached
#print axioms NarrowOddSourceQueueCm.traces
