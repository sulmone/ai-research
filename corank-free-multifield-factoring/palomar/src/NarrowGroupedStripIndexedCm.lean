/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripCm
public import NarrowGroupedStripRawArchiveCm
public import NarrowFieldPlanWalkCm

public section

/-! Apply the strip and count invariants to the reached indexed
packet stream. The address is read from its accepted row. -/
noncomputable section
namespace NarrowGroupedStripIndexedCm

open BitTape BitXCode BitYCost BitTape.Packing
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)
open BitYSetup (PricedRow)
open AcceptedFieldArchiveCm (accepted)
open CompactSourceTemplateCm (Window)
open NarrowFieldPacketRequestsCm (Job Kind)
open NarrowAddressRequestCm (Address address)
open NarrowAddressRunsCm (Group Valid joined)

set_option maxRecDepth 34000
set_option maxHeartbeats 8300000
set_option synthInstance.maxSize 135000

@[expose] def job (N n : ℕ) (w : Window) (leaf : Accepted n) (node : T) (B j : ℕ)
    (call : PricedRow n (BitYProbeCount.access (n+3)+20) leaf node)
    (fits : ∀ i,(leaf.field i).natAbs.size≤B) : Job :=
  ⟨j,CompactSourceArchivePlanCm.field w N n leaf.Q leaf.r node,leaf.field,B,
    BitYProbeCount.access (n+3)+20,call,fits⟩

@[expose] def reachedRequest (N n : ℕ) (w : Window) (leaf : Accepted n) (node : T) (B j : ℕ)
    (call : PricedRow n (BitYProbeCount.access (n+3)+20) leaf node)
    (fits : ∀ i,(leaf.field i).natAbs.size≤B) (kind : Kind) : NarrowGroupFramesCm.Job N :=
  let x := job N n w leaf node B j call fits
  ⟨x.context,NarrowGroupedStripCm.request x kind⟩

theorem node_address (N n : ℕ) (w : Window) (leaf : Accepted n) (node : T) (B j : ℕ)
    (call : PricedRow n (BitYProbeCount.access (n+3)+20) leaf node)
    (fits : ∀ i,(leaf.field i).natAbs.size≤B) (kind : Kind) :
    address (reachedRequest N n w leaf node B j call fits kind).request=(leaf.Q,leaf.r) :=
  NarrowGroupedStripCm.address_eq _ kind

private theorem index_map {α β : Type} (xs : List α) (m : ℕ) (agree : xs.length=m) (f : α→β) :
    (List.finRange m).map (fun i=> f (xs[i.val]'(agree.symm ▸ i.isLt)))=xs.map f := by
  subst m
  rw [←List.ofFn_eq_map]
  simpa only [List.ofFn_getElem,Function.comp_def] using (List.map_ofFn (f:=fun i : Fin xs.length=>xs[i.val]) (g:=f)).symm

@[expose] def Shares {N : ℕ} (kind : Kind) (head other : NarrowGroupFramesCm.Job N) : Prop :=
  head.request.s=other.request.s ∧
    ∀ i,Trial.got head.request i=Trial.got other.request i ∧
      (BandCandidateCm.splitJobs (NarrowGroupedStripCm.bulk kind) head.request (head.request.job i).v).left=
      (BandCandidateCm.splitJobs (NarrowGroupedStripCm.bulk kind) other.request (other.request.job i).v).left

private theorem member_address {N : ℕ} {old : Option Address} {gs : List (Group N)}
    (valid : Valid old gs) {g : Group N} (mem : g∈gs) {j : NarrowGroupFramesCm.Job N} (there : j∈g.jobs) :
    address j.request=g.addr := by
  induction valid with
  | nil => cases mem
  | @cons old current next diff same rest ih =>
    rcases List.mem_cons.mp mem with h|h
    · subst current
      rcases List.mem_cons.mp there with q|q
      · subst j
        rfl
      · exact same j q
    · exact ih h

theorem packets {N M n m Q r cap count : ℕ} [NeZero N] (P : FieldSlot m→Proposal N n)
    (s : Store FreshSetupEntryCm.Tape Cell) (seed : T) (book : LateUniformProbeFamily.Tuple P)
    (w : Window) (kind : Kind) (B : ℕ) (rawGroups : List (List (Outcome N (Accepted n))))
    (draws : ∀ os∈rawGroups,NarrowGroupedStripRawArchiveCm.RawGroup N M n count os)
    {rows : List T} (rowsMatch : List.Forall₂ (OutcomeR N (Strong n)) rawGroups.flatten.reverse rows)
    (size : rows.length≤cap) (room : (accepted rawGroups.flatten.reverse).length=m+1)
    (raw : s CompactSourcePlanCm.archivePort=FieldArchiveDecodeCm.archive (rows.map (fun y=>T.pair y .nil)))
    (head : s CompactSourcePlanCm.headerPort=TreeIO.tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed))
    (live : s CompactSourcePlanCm.bookPort=TreeIO.tape (Wave3GCompactProbeMount.encoded P (some book)))
    (prime : NativeLiteralPrimeTest.test w.prime=true)
    (unit : ∀ a∈accepted rawGroups.flatten.reverse,a.Q.Coprime w.prime)
    (fits : ∀ a∈accepted rawGroups.flatten.reverse,∀ i,(a.field i).natAbs.size≤B) :
    ∃ (rs : List NarrowFieldPlanWalkCm.Outcome) (js : List Job) (gs : List (Group N)),
      NarrowFieldPlanWalkCm.block.Exec (NarrowFieldPlanWalkCm.start s w (CompactIndexedSourceScanCm.poolOrdinals m))
        (NarrowFieldPlanWalkCm.done s w rs) (NarrowFieldPlanWalkCm.price w rs) ∧
      NarrowFieldPlanWalkCm.stream rs=NarrowFieldPacketRequestsCm.input js ∧
      NarrowFieldPacketRequestsCm.requests kind js=batch NarrowGroupFramesCm.template (joined gs) ∧
      Valid none gs ∧ (∀ g∈gs,∀ j∈g.jobs,Shares kind g.head j) ∧
      gs.length≤rawGroups.length ∧ (joined gs).length≤rawGroups.length*count := by
  obtain ⟨nodes,rs,costed,idx,stream,ran⟩ :=
    NarrowFieldPlanWalkCm.allFields P s seed book w rowsMatch size room raw head live prime unit
  let a (i : Fin (m+1)) := (accepted rawGroups.flatten.reverse)[i.val]'(room.symm ▸ i.isLt)
  let jobAt (i : Fin (m+1)) :=
    job N n w (a i) (nodes i) B (i.val+2) (costed i) (fits (a i) (List.getElem_mem _))
  let requestAt (i : Fin (m+1)) :=
    reachedRequest N n w (a i) (nodes i) B (i.val+2) (costed i) (fits (a i) (List.getElem_mem _)) kind
  let js := (List.finRange (m+1)).map jobAt
  let qs := (List.finRange (m+1)).map requestAt
  obtain ⟨gs,joinedEq,valid⟩ := NarrowAddressRunsCm.exists_valid qs
  have actual : (qs.map (fun j=>address j.request))=NarrowGroupedStripRawArchiveCm.addresses rawGroups.flatten.reverse := by
    unfold qs
    rw [List.map_map]
    change ((List.finRange (m+1)).map (fun i=>address (requestAt i).request))=_
    simp only [requestAt,node_address]
    exact index_map (accepted rawGroups.flatten.reverse) (m+1) room (fun a=>(a.Q,a.r))
  have subseq : ((joined gs).map (fun j=>address j.request)).Sublist
      (NarrowGroupedStripRawArchiveCm.addresses rawGroups.flatten.reverse) := by
    rw [joinedEq,actual]
  obtain ⟨groupCount,fieldCount⟩ := NarrowGroupedStripRawArchiveCm.kept_reverse valid rawGroups draws subseq
  refine ⟨rs,js,gs,ran,?_,?_,valid,?_,groupCount,fieldCount⟩
  · rw [stream]
    simp only [js,jobAt,job,NarrowFieldPacketRequestsCm.input,batch,List.flatMap_map,a,
      NarrowFieldPacketRequestsCm.Job.packet]
  · rw [joinedEq]
    simp only [NarrowFieldPacketRequestsCm.requests,js,qs,batch,List.flatMap_map]
    congr 1
    funext i
    exact congrArg segment (NarrowGroupedStripCm.encoded (jobAt i) kind).symm
  · intro g hg j hj
    have first : g.head∈joined gs := List.mem_flatMap.mpr ⟨g,hg,List.mem_cons_self⟩
    have other : j∈joined gs := List.mem_flatMap.mpr ⟨g,hg,hj⟩
    have equal : address g.head.request=address j.request := (member_address valid hg hj).symm
    rw [joinedEq] at first other
    obtain ⟨i,_,hi⟩ := List.mem_map.mp first
    obtain ⟨k,_,hk⟩ := List.mem_map.mp other
    rw [←hi,←hk] at equal ⊢
    change address (NarrowGroupedStripCm.request (jobAt i) kind)=
      address (NarrowGroupedStripCm.request (jobAt k) kind) at equal
    have win : (jobAt i).field.window=(jobAt k).field.window := rfl
    have strip := NarrowGroupedStripCm.strip (jobAt i) (jobAt k) kind win equal
    refine ⟨strip,fun p=>⟨(NarrowGroupedStripCm.point strip p).2,?_⟩⟩
    exact NarrowGroupedStripCm.rational_request (jobAt i) (jobAt k) kind rfl win equal p

end NarrowGroupedStripIndexedCm

#print axioms NarrowGroupedStripIndexedCm.packets
