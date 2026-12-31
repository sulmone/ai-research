/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTCommitRulesCm
public import PairedBandOrdinalCm
public import PairedArchiveParityOrdinalCm
public import Batteries.Tactic.OpenPrivate
import all ReachedNarrowCRTCommitRulesCm

@[expose] public section

/-! Match the exact native dense commit to consecutive source and bulk
public archives, preserving the certificate order and skipped targets. -/
noncomputable section
namespace CofinalNativeCommitOrdinalCm

open BitTape BitXCode BitTape.Packing
open NarrowSourceRepliesCm (Item)
open NarrowBandTargetLookupCm (first)
open NarrowTargetBandCommitCm (Evidence)
open NarrowBandCommitQueueCm (Trace)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open BandArchiveRationalParityCm (Archive)
open ReachedNarrowPairRuleFramesCm (Pair certificates)
open ReachedNarrowCRTCommitRulesCm (Selected replies kept)
open PairedBandOrdinalCm (archiveAt)
open private log_exact from ReachedNarrowCRTCommitRulesCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9700000
set_option synthInstance.maxSize 179000

def archives (xs : List Pair) : List (Option Archive) := xs.flatMap (fun p=>[some p.source,some p.bulk])

theorem archives_append (a b : List Pair) : archives (a++b)=archives a++archives b := by
  simp only [archives,List.flatMap_append]

theorem selected_target {items : List Item} (a : Selected items) : a.archives.source.parent=a.target := by
  have found := List.find?_some (show items.find? _=some a.item from a.ordered)
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp found).1

private theorem views_equal {s : Store FreshSetupEntryCm.Tape Cell} {items : List Item} (p : Selected items)
    (e : Evidence s p.item.source.archive p.bulk) : e.rows.map archiveAt=archives [p.archives] := by
  change [some e.src.archive,some e.dst.archive]=[some p.item.source.archive,some p.bulk]
  rw [e.sameSource,e.sameBulk]

/-- Follow the reached dense lookup in target order. Every hit emits
one certificate and exactly two public archives in the same step. -/
theorem committed (s : Store FreshSetupEntryCm.Tape Cell) (items : List Item) (targets : List ℕ)
    (valid : ∀ t∈items,t.good)
    (ready : ∀ t∈items,∀ bulk∈t.bulk.toList,Nonempty (Evidence s t.source.archive bulk))
    (old : List Public) (keys : List Cell) :
    ∃ (found : List (Selected items)) (new : List Public) (paid : ℕ),
      Trace s (replies items targets) (stream old).reverse (stream new).reverse keys
        ((certificates (found.map Selected.archives)).reverse++keys) (kept items targets) paid ∧
      new.map archiveAt=old.map archiveAt++archives (found.map Selected.archives) ∧
      (found.map Selected.target).Sublist targets := by
  induction targets generalizing old keys with
  | nil => exact ⟨[],old,0,Trace.done _ _,by simp [archives],.slnil⟩
  | cons p ps ih =>
    cases picked : first p items with
    | none =>
      obtain ⟨found,new,_,later,delta,order⟩ := ih old keys
      have missed := Trace.next (r:=T.nil) (retained:=false)
        (NarrowPairedLedgerCommitCm.missed_counted s (stream old).reverse keys) later
      exact ⟨found,new,_,by simpa only [replies,kept,NarrowBandTargetDenseMountCm.slots,List.map_cons,
        picked,Option.map_none,Option.getD_none,Option.isSome_none] using missed,delta,.cons p order⟩
    | some item =>
      have read := List.find?_some (show items.find? _=some item from picked)
      have member := List.mem_of_find?_eq_some (show items.find? _=some item from picked)
      have hit := (Bool.and_eq_true_iff.mp read).2
      cases h : item.bulk with
      | none=>simp [h] at hit
      | some bulk=>
        have matched := valid item member bulk (by simp [h])
        let selected : Selected items := ⟨item,bulk,member,h,p,picked,matched⟩
        obtain ⟨e⟩ := ready item member bulk (by simp [h])
        let mid := old++e.rows
        let appendKey := (segment (PairedBandKeyCm.record e.src e.dst)).reverse++keys
        have packet : item.reply=PairedBandShellCm.pairReply e.src.archive.tree e.dst.archive.tree .nil := by
          simp [Item.reply,NarrowSourceRepliesPairCm.reply,h,e.sameSource,e.sameBulk]
        have one := NarrowPairedLedgerCommitCm.accepted_counted s e.src e.dst old e.srcBound e.dstBound keys
          e.srcFit e.dstFit e.sourceBook e.bulkBook
        rw [←packet] at one
        obtain ⟨found,next,tail,later,delta,order⟩ := ih mid appendKey
        have step := Trace.next (r:=item.reply) (retained:=true) one later
        have shape : (certificates ((selected::found).map Selected.archives)).reverse++keys =
            (certificates (found.map Selected.archives)).reverse++appendKey := by
          rw [show appendKey=(segment selected.archives.raw).reverse++keys by
            unfold appendKey
            rw [log_exact selected e]]
          simp only [certificates,PrivateCompletionDictionaryCm.frames,batch,List.map_cons,List.flatMap_cons,
            List.reverse_append,List.append_assoc,Pair.raw]
        refine ⟨selected::found,next,NarrowBandCommitQueueCm.fee item.reply true
          (PairedBandKeyCm.fee e.src e.dst .nil+1+PairedBandLedgerCm.fee s e.src e.dst .nil+2)+2+tail,?_,?_,?_⟩
        · rw [shape]
          simpa only [replies,kept,NarrowBandTargetDenseMountCm.slots,List.map_cons,picked,Option.map_some,
            Option.getD_some,Option.isSome_some] using step
        · rw [delta,show mid=old++e.rows from rfl,List.map_append,views_equal selected e]
          rw [List.map_cons,show selected.archives::found.map Selected.archives=[selected.archives]++found.map Selected.archives from rfl,
            archives_append,List.append_assoc]
        · exact .cons_cons p order

private def tick {I C Q : Type} (rule : Rule I C Q) (x : Q×Store I C) := step rule x.1 x.2

private theorem iterate_runs {I C Q : Type} {rule : Rule I C Q} {q r : Q} {m out : Store I C} {n : ℕ}
    (run : Runs rule q m r out n) : ∃ k,((tick rule)^[k]) (q,m)=(r,out) := by
  induction run with
  | refl => exact ⟨0,rfl⟩
  | single eq => exact ⟨1,eq⟩
  | trans _ _ left right =>
    obtain ⟨i,a⟩ := left
    obtain ⟨j,b⟩ := right
    exact ⟨j+i,by rw [Function.iterate_add_apply,a,b]⟩
  | mono _ _ ih => exact ih

private theorem stopped_ticks {I C Q : Type} {rule : Rule I C Q} {q : Q}
    (stopped : Stopped rule q) (m : Store I C) (n : ℕ) :
    ((tick rule)^[n]) (q,m)=(q,m) := by
  have one : tick rule (q,m)=(q,m) := by
    unfold tick step
    rw [stopped]
    rfl
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Function.iterate_succ_apply',ih,one]

/-- Determinism includes runs with different upper-bound clocks. -/
theorem same_output {I : Type} {P : Block I} {m a b : Store I Cell} {x y : ℕ}
    (left : P.Exec m a x) (right : P.Exec m b y) : a=b := by
  obtain ⟨k,e⟩ := iterate_runs left
  obtain ⟨j,f⟩ := iterate_runs right
  have agree : (P.done,Block.fill P.Aux a)=(P.done,Block.fill P.Aux b) := by
    calc
      _ = ((tick P.rule)^[j+k]) (P.start,Block.fill P.Aux m) := by
        rw [Function.iterate_add_apply,e,stopped_ticks P.stopped]
      _ = ((tick P.rule)^[k+j]) (P.start,Block.fill P.Aux m) := by rw [Nat.add_comm j k]
      _ = _ := by rw [Function.iterate_add_apply,f,stopped_ticks P.stopped]
  funext i
  exact congrArg (fun s=>s.2 (.inl i)) agree

/-- Identify the actual commit's physical output with the chronological
archive and rule log, even if its upper-bound clock is different. -/
theorem actual (s : Store FreshSetupEntryCm.Tape Cell) (items : List Item) (targets : List ℕ)
    (valid : ∀ t∈items,t.good)
    (ready : ∀ t∈items,∀ bulk∈t.bulk.toList,Nonempty (Evidence s t.source.archive bulk))
    (old : List Public) (keys actualRows actualKeys : List Cell) {flags : List Bool} {work : ℕ}
    (ran : Trace s (replies items targets) (stream old).reverse actualRows keys actualKeys flags work) :
    ∃ (found : List (Selected items)) (new : List Public),
      actualRows=(stream new).reverse ∧ actualKeys=(certificates (found.map Selected.archives)).reverse++keys ∧
      new.map archiveAt=old.map archiveAt++archives (found.map Selected.archives) ∧
      (found.map Selected.target).Sublist targets := by
  obtain ⟨found,new,_,model,delta,order⟩ := committed s items targets valid ready old keys
  have hit := NarrowBandCommitQueueCm.reached ran false false
  have measured := NarrowBandCommitQueueCm.reached model false false
  have eq := same_output hit measured
  exact ⟨found,new,
    congrArg (fun v=>v (.inl (.inl (.inl (.inr ()))))) eq,
    congrArg (fun v=>v (.inl (.inr ()))) eq,delta,order⟩

end CofinalNativeCommitOrdinalCm

#print axioms CofinalNativeCommitOrdinalCm.committed
#print axioms CofinalNativeCommitOrdinalCm.actual
