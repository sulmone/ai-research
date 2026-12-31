/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowSavedFieldWidthCm
public import NarrowFieldPlanWalkCm
import all NarrowIndexedArchivePlanCm
import all NarrowFieldPlanWalkCm

@[expose] public section

/-! Keep measured per-field work and the selected node width on the
actual ordinal planner traversal used by each reopened Narrow band. -/
noncomputable section
namespace NarrowSizedFieldPlanCm

open BitTape BitXCode BitTape.Packing
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open BitYSetup.Field (Strong OutcomeR)
open BitYProbeCount (access)
open BitYSetup (PricedRow)
open RoughInitializedSetupPacket (Accepted)
open CompactSourceTemplateCm (Window)
open NarrowFieldPlanWalkCm (Outcome plan ordinals stream reached block start done price fieldSlot slot_exact)

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 7600000
set_option linter.constructorNameAsVariable false

theorem allFields {N n m Q r cap U : ℕ} (P : FieldSlot m→Proposal N n)
    (s : Store FreshSetupEntryCm.Tape Cell) (seed : T) (book : LateUniformProbeFamily.Tuple P)
    (w : Window) {outs : List (MainInternalChildLoop.Outcome N (Accepted n))} {rows : List T}
    (rowsMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (size : rows.length ≤ cap)
    (room : (AcceptedFieldArchiveCm.accepted outs).length=m+1)
    (widths : ∀ y∈rows,TreeIO.width y ≤ U)
    (raw : s CompactSourcePlanCm.archivePort=FieldArchiveDecodeCm.archive (rows.map (fun y=>T.pair y .nil)))
    (head : s CompactSourcePlanCm.headerPort=TreeIO.tape (CompactSourceArchivePlanCm.savedHeader N n Q r seed))
    (live : s CompactSourcePlanCm.bookPort=TreeIO.tape (Wave3GCompactProbeMount.encoded P (some book)))
    (prime : NativeLiteralPrimeTest.test w.prime=true)
    (unit : ∀ a∈AcceptedFieldArchiveCm.accepted outs,a.Q.Coprime w.prime) :
    let accepted (i : Fin (m+1)) := (AcceptedFieldArchiveCm.accepted outs)[i.val]'(room.symm ▸ i.isLt)
    let packet (i : Fin (m+1)) (node : T) :=
      CompactIndexedArchivePlanCm.packet (i.val+2)
        (CompactSourceArchivePlanCm.field w N n (accepted i).Q (accepted i).r node)
    ∃ (nodes : Fin (m+1) → T) (rs : List Outcome),
      (∀ i,TreeIO.width (nodes i) ≤ U ∧ PricedRow n (access (n+3)+20) (accepted i) (nodes i)) ∧
      ordinals rs=CompactIndexedSourceScanCm.poolOrdinals m ∧
      stream rs=batch (fun i=>packet i (nodes i)) (List.finRange (m+1)) ∧
      block.Exec (start s w (CompactIndexedSourceScanCm.poolOrdinals m)) (done s w rs) (price w rs) ∧
      (∀ row∈rs,∃ i : Fin (m+1),row.index=i.val ∧
        row.work=3*(s CompactSourcePlanCm.archivePort).length+4+1+
          CompactSourcePlanCm.decodeFee (rows.map fun y=>.pair y .nil)+1+
          (CompactSourcePlanCm.prepareFee s (TreeIO.tape (CompactIndexedArchivePlanCm.indexWindow i.val w))
            (TreeIO.bill NarrowIndexedArchivePlanCm.program
              (CompactIndexedArchivePlanCm.input i.val w (CompactSourceArchivePlanCm.savedHeader N n Q r seed)
                (Wave3GCompactProbeMount.encoded P (some book)) (AcceptedFieldArchiveCm.cells rows))
              (packet i (nodes i)) true (CompactIndexedArchivePlanCm.scanPrice rows.length cap i.val+2*access i.val+15*i.val.size+320+
                CompactSourceTemplateCm.visits (CompactSourceArchivePlanCm.field w N n (accepted i).Q (accepted i).r (nodes i))))+2)) := by
  intro accepted packet
  let cost (i : Fin (m+1)) (node : T) :=
    3*(s CompactSourcePlanCm.archivePort).length+4+1+CompactSourcePlanCm.decodeFee (rows.map fun y=>.pair y .nil)+1+
      (CompactSourcePlanCm.prepareFee s (TreeIO.tape (CompactIndexedArchivePlanCm.indexWindow i.val w))
        (TreeIO.bill NarrowIndexedArchivePlanCm.program
          (CompactIndexedArchivePlanCm.input i.val w (CompactSourceArchivePlanCm.savedHeader N n Q r seed)
            (Wave3GCompactProbeMount.encoded P (some book)) (AcceptedFieldArchiveCm.cells rows))
          (packet i node) true (CompactIndexedArchivePlanCm.scanPrice rows.length cap i.val+2*access i.val+15*i.val.size+320+
            CompactSourceTemplateCm.visits (CompactSourceArchivePlanCm.field w N n (accepted i).Q (accepted i).r node)))+2)
  have per (i : Fin (m+1)) :
      ∃ node : T, (TreeIO.width node ≤ U ∧ PricedRow n (access (n+3)+20) (accepted i) node) ∧
        plan s w ⟨i.val,TreeIO.tape (packet i node),true,cost i node⟩ := by
    let encoded := Wave3GCompactProbeMount.encoded P (some book)
    let header := CompactSourceArchivePlanCm.savedHeader N n Q r seed
    have inside : i.val < (AcceptedFieldArchiveCm.accepted outs).length := room.symm ▸ i.isLt
    have fullBook : CompactProbeSlotGuardCm.slot i.val encoded =
        some (BitTape.Probe.Cache.vec (fun j=>BitTape.Probe.Cache.item (book (fieldSlot i) j))) := by
      rw [←slot_exact i]
      exact CompactProbeSlotGuardCm.slot_bank
        (fun k=>BitTape.Probe.Cache.vec (fun j=>BitTape.Probe.Cache.item (book k j))) (fieldSlot i)
    obtain ⟨node,bounded,priced,projected⟩ := NarrowSizedOrdinalProjectionCm.selected (Q:=Q) (r:=r)
      i.val w seed encoded rowsMatch size widths inside
    let f := CompactSourceArchivePlanCm.field w N n (accepted i).Q (accepted i).r node
    have allow : CompactSourceTemplateCm.allowed f := ⟨prime,unit _ (List.getElem_mem inside)⟩
    change BitYCost.Call NarrowIndexedArchivePlanCm.program
      (CompactIndexedArchivePlanCm.input i.val w header encoded (AcceptedFieldArchiveCm.cells rows))
      (if (CompactProbeSlotGuardCm.slot i.val encoded).isSome then CompactIndexedArchivePlanCm.result (i.val+2) f
        else .pair .nil (.bit false)) _ at projected
    rw [fullBook,Option.isSome_some,ite_eq_left rfl,CompactIndexedArchivePlanCm.result,ite_eq_left allow] at projected
    exact ⟨node,⟨bounded,priced⟩,NarrowIndexedSourcePlanCm.valid_archive s i.val w header encoded (rows.map fun y=>.pair y .nil)
      raw head live (TreeIO.one projected)⟩
  let node i := (per i).choose
  let item (i : Fin (m+1)) : Outcome :=
    ⟨i.val,TreeIO.tape (packet i (node i)),true,cost i (node i)⟩
  let rs := (List.finRange (m+1)).map item
  have plans (x : Outcome) (mem : x∈rs) : plan s w x := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact (per i).choose_spec.2
  have order : ordinals rs=CompactIndexedSourceScanCm.poolOrdinals m := by
    simp only [ordinals,rs,List.map_map]
    change (List.finRange (m+1)).map Fin.val=List.range (m+1)
    exact BitXCode.finRange_values (m+1)
  have out : stream rs=batch (fun i=>packet i (node i)) (List.finRange (m+1)) := by
    have exactFrame : (fun i=>NarrowFieldPlanWalkCm.frame (item i)) =
        (fun i=>Packing.segment (packet i (node i))) := by
      funext i
      rfl
    simpa only [stream,rs,List.flatMap_map,batch,Function.comp_apply] using
      congrArg (fun f=>List.flatMap f (List.finRange (m+1))) exactFrame
  have ran := reached s w rs plans
  rw [order] at ran
  refine ⟨node,rs,fun i=>(per i).choose_spec.1,order,out,ran,?_⟩
  intro row member
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
  exact ⟨i,rfl,rfl⟩

end NarrowSizedFieldPlanCm

#print axioms NarrowSizedFieldPlanCm.allFields
