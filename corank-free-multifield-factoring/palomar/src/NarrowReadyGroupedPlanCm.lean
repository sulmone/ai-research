/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedTrialRoomCm
public import NarrowUniformPaidScanCm
public import NarrowSizedFieldPlanCm
public import Wave3GCompactProbeRate
public import Batteries.Tactic.OpenPrivate
import all NarrowGroupedStripIndexedCm
import all CompactSourceTemplateCm
import all FullPrivateParityCm

@[expose] public section

/-! Preserve ordered packet provenance from the actual saved archive and
the compact probe book through grouping. Every emitted header and each
ordered resident field receives its verified literal Trial.Ok. -/
noncomputable section
namespace NarrowReadyGroupedPlanCm

open BitTape BitXCode BitYCost BitTape.Packing BitYBackend
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)
open AcceptedFieldArchiveCm (accepted)
open CompactSourceTemplateCm (Window)
open NarrowFieldPacketRequestsCm (Job Kind)
open NarrowAddressRequestCm (Address address)
open NarrowAddressRunsCm (Group Valid joined)
open NarrowGroupedStripIndexedCm (Shares job reachedRequest node_address)
open NarrowCensusFieldsScreenCm (Field)
open NarrowUniformPaidScanCm (FieldRoom)
open private index_map member_address from NarrowGroupedStripIndexedCm

set_option autoImplicit false
set_option maxRecDepth 34500
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 135000

def limit (n m B U W : ℕ) :=
  200*(W+(m+2).size+U+1)+n+B+(BitYProbeCount.access (n+3)+20)+30

def span (w : Window) : Kind→ℕ
  | .source => w.sourceSpan
  | .evenBulk | .oddBulk => w.bulkSpan

def parent (w : Window) : Kind→ℕ
  | .source => w.prime
  | .evenBulk | .oddBulk => 2

theorem packets_ready {N M n m Q r cap count : ℕ} [NeZero N] (P : FieldSlot m→Proposal N n)
    (s : Store FreshSetupEntryCm.Tape Cell) (seed : T) (book : LateUniformProbeFamily.Tuple P)
    (w : Window) (kind : Kind) (B U W : ℕ) (rawGroups : List (List (Outcome N (Accepted n))))
    (draws : ∀ os∈rawGroups,NarrowGroupedStripRawArchiveCm.RawGroup N M n count os)
    {rows : List T} (rowsMatch : List.Forall₂ (OutcomeR N (Strong n)) rawGroups.flatten.reverse rows)
    (size : rows.length ≤ cap) (room : (accepted rawGroups.flatten.reverse).length=m+1)
    (widths : ∀ row∈rows,TreeIO.width row ≤ U)
    (numeric : ∀ a∈accepted rawGroups.flatten.reverse,
      w.width+N.size+n.size+a.Q.size+a.r.size ≤ W)
    (stockBase : w.base ≤ FifthOwnRationalPopulation.rationalCutoff N)
    (stockCut : w.upper ≤ FifthOwnRationalPopulation.rationalCutoff N)
    (raw : s CompactSourcePlanCm.archivePort=FieldArchiveDecodeCm.archive (rows.map (fun y=>T.pair y .nil)))
    (head : s CompactSourcePlanCm.headerPort=TreeIO.tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed))
    (live : s CompactSourcePlanCm.bookPort=TreeIO.tape (Wave3GCompactProbeMount.encoded P (some book)))
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (prime : NativeLiteralPrimeTest.test w.prime=true)
    (unit : ∀ a∈accepted rawGroups.flatten.reverse,a.Q.Coprime w.prime)
    (fits : ∀ a∈accepted rawGroups.flatten.reverse,∀ i,(a.field i).natAbs.size ≤ B) :
    ∃ (rs : List NarrowFieldPlanWalkCm.Outcome) (js : List Job) (gs : List (Group N)),
      NarrowFieldPlanWalkCm.block.Exec (NarrowFieldPlanWalkCm.start s w (CompactIndexedSourceScanCm.poolOrdinals m))
        (NarrowFieldPlanWalkCm.done s w rs) (NarrowFieldPlanWalkCm.price w rs) ∧
      NarrowFieldPlanWalkCm.stream rs=NarrowFieldPacketRequestsCm.input js ∧
      NarrowFieldPacketRequestsCm.requests kind js=batch NarrowGroupFramesCm.template (joined gs) ∧
      Valid none gs ∧ (∀ g∈gs,∀ j∈g.jobs,Shares kind g.head j) ∧
      gs.length ≤ rawGroups.length ∧ (joined gs).length ≤ rawGroups.length*count ∧
      ∀ g∈gs, (g.head.request.s.V=span w kind ∧ g.head.request.s.q=parent w kind ∧
          g.head.request.params.y=w.rational) ∧ (∃ field ctx, g.head.ctx=.pair (num field) ctx ∧
          Trial.Ok CompactSourceTemplateCm.entry (.pair (num field) ctx) g.head.request (limit n m B U W)) ∧
        ∃ fs : List (Field CompactSourceTemplateCm.entry g.head.request),
          fs.map Field.template=g.raw ∧ ∀ f∈fs,FieldRoom (limit n m B U W) f := by
  obtain ⟨nodes,rs,costed,idx,stream,ran,_⟩ :=
    NarrowSizedFieldPlanCm.allFields P s seed book w rowsMatch size room widths raw head live prime unit
  let a (i : Fin (m+1)) := (accepted rawGroups.flatten.reverse)[i.val]'(room.symm ▸ i.isLt)
  let jobAt (i : Fin (m+1)) :=
    job N n w (a i) (nodes i) B (i.val+2) (costed i).2 (fits (a i) (List.getElem_mem _))
  let requestAt (i : Fin (m+1)) :=
    reachedRequest N n w (a i) (nodes i) B (i.val+2) (costed i).2 (fits (a i) (List.getElem_mem _)) kind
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
  have shared : ∀ g∈gs,∀ j∈g.jobs,Shares kind g.head j := by
    intro g hg j hj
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
    exact ⟨strip,fun p=>⟨(NarrowGroupedStripCm.point strip p).2,
      NarrowGroupedStripCm.rational_request (jobAt i) (jobAt k) kind rfl win equal p⟩⟩
  refine ⟨rs,js,gs,ran,?_,?_,valid,shared,groupCount,fieldCount,?_⟩
  · rw [stream]
    simp only [js,jobAt,job,NarrowFieldPacketRequestsCm.input,batch,List.flatMap_map,a,
      NarrowFieldPacketRequestsCm.Job.packet]
  · rw [joinedEq]
    simp only [NarrowFieldPacketRequestsCm.requests,js,qs,batch,List.flatMap_map]
    congr 1
    funext i
    exact congrArg segment (NarrowGroupedStripCm.encoded (jobAt i) kind).symm
  · intro g hg
    have positive : 0<w.prime := ((NativeLiteralPrimeTest.correct rh grh w.prime).mp prime).pos
    have fit (i : Fin (m+1)) : NarrowGroupedTrialRoomCm.limit (jobAt i) ≤ limit n m B U W := by
      have iw : (i.val+2).size≤(m+2).size := Nat.size_le_size (by omega)
      have nw : CompactSourceTemplateCm.room (jobAt i).field ≤ W := numeric (a i) (List.getElem_mem _)
      have cw : TreeIO.width (jobAt i).field.code ≤ U :=
        (BitTape.Private.Source.width_left (nodes i).right.right.right).trans
          ((BitTape.Private.Source.width_right (nodes i).right.right).trans
            ((BitTape.Private.Source.width_right (nodes i).right).trans
              ((BitTape.Private.Source.width_right (nodes i)).trans (costed i).1)))
      change NarrowFieldPacketWidthCm.packetRoom (i.val+2) (jobAt i).field+n+B+(BitYProbeCount.access (n+3)+20)+30 ≤ _
      unfold NarrowFieldPacketWidthCm.packetRoom limit
      omega
    have occurrence (j : NarrowGroupFramesCm.Job N) (inside : j∈g.jobs) :
        ∃ i : Fin (m+1),requestAt i=j := by
      have there : j∈joined gs := List.mem_flatMap.mpr ⟨g,hg,inside⟩
      rw [joinedEq] at there
      obtain ⟨i,_,eq⟩ := List.mem_map.mp there
      exact ⟨i,eq⟩
    have geometry : g.head.request.s.V=span w kind ∧ g.head.request.s.q=parent w kind ∧
        g.head.request.params.y=w.rational := by
      obtain ⟨i,eq⟩ := occurrence g.head List.mem_cons_self
      rw [←eq]
      cases kind <;> exact ⟨rfl,rfl,rfl⟩
    refine ⟨geometry,?_,?_⟩
    · obtain ⟨i,eq⟩ := occurrence g.head List.mem_cons_self
      refine ⟨i.val+2,(jobAt i).field.code,?_,?_⟩
      · exact congrArg NarrowGroupFramesCm.Job.ctx eq.symm
      · rw [←eq]
        have ready := NarrowGroupedTrialRoomCm.ready (jobAt i) kind positive
        exact ⟨ready.1.mono (fit i),ready.2.1.trans (fit i),
          ⟨ready.2.2.1.1.trans (fit i),ready.2.2.1.2.1.trans (fit i),
            ready.2.2.1.2.2.1.trans (fit i),ready.2.2.1.2.2.2.trans (fit i)⟩,ready.2.2.2⟩
    · have each (j : NarrowGroupFramesCm.Job N) (inside : j∈g.jobs) :
          ∃ f : Field CompactSourceTemplateCm.entry g.head.request,
            f.template=NarrowGroupFramesCm.template j ∧ FieldRoom (limit n m B U W) f := by
        obtain ⟨i,eq⟩ := occurrence j inside
        have sharedAt : Shares kind g.head (requestAt i) := eq ▸ shared g hg j inside
        have same : Shares kind g.head (NarrowGroupedTrialRoomCm.groupJob (jobAt i) kind) := sharedAt
        let f := NarrowGroupedTrialRoomCm.member (jobAt i) kind g positive same
        have stored : f.template=NarrowGroupFramesCm.template j := by
          rw [←eq]
          exact (NarrowGroupedTrialRoomCm.member_template (jobAt i) kind g positive same).trans
            (NarrowGroupedTrialRoomCm.emitted (jobAt i) kind).symm
        exact ⟨f,stored,fit i,by cases kind <;> exact stockBase,by cases kind <;> exact stockCut⟩
      let fs := g.jobs.attach.map fun j=>(each j.val j.property).choose
      refine ⟨fs,?_,?_⟩
      · calc
          fs.map Field.template=g.jobs.attach.map (fun j=>NarrowGroupFramesCm.template j.val) := by
            unfold fs
            rw [List.map_map]
            apply List.map_congr_left
            intro j _
            exact (each j.val j.property).choose_spec.1
          _=g.raw := List.attach_map_val (f:=NarrowGroupFramesCm.template) (l:=g.jobs)
      · intro f inside
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp inside
        exact (each j.val j.property).choose_spec.2


theorem rate {X : ℕ → Type} {n m B U W : Cost X} {η : ℝ}
    (degree : Rate 0 n) (count : Rate η m) (coefficient : Rate 0 B)
    (closure : Rate 0 U) (numeric : Rate 0 W) :
    Rate 0 (fun N x=>limit (n N x) (m N x) (B N x) (U N x) (W N x)) := by
  let c := Rate.c (X:=X)
  have indexed := (count.add ((c 2).widen count.sign)).size
  have access := (Wave3GCompactProbeRate.access_rate (degree.add (c 3))).add (c 20)
  exact (((((c 200).left (((numeric.add indexed).add closure).add (c 1))).add degree).add coefficient).add access).add
    (c 30)

end NarrowReadyGroupedPlanCm

#print axioms NarrowReadyGroupedPlanCm.packets_ready
#print axioms NarrowReadyGroupedPlanCm.rate
