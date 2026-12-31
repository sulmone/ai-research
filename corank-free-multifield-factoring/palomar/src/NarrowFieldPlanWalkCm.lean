/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowIndexedSourcePlanCm
public import CompactIndexedSourceScanCm
public import PrivateRowChronologyCm
public import ExpandedRadixRecoveryCm
public import BitXCodeFinsetRange
public import Batteries.Tactic.OpenPrivate
import all CompactIndexedSourceScanCm
import all PrivateRowChronologyCm
import all BitXCodeFinsetRange
import all NarrowIndexedArchivePlanCm
import all NarrowIndexedSourcePlanCm

public section

/-! Read every requested Strong-field ordinal. Append each ready
plan packet as one frame and release local work before the next field. -/
noncomputable section
namespace NarrowFieldPlanWalkCm

open BitTape BitXCode
open BitTape.Packing (segment batch)
open CompactSourceTemplateCm (Window)
open ExpandedRadixRecoveryCm (injection)
open CompactIndexedSourceScanCm (Port records load loadFee)
open private control update more mark from CompactIndexedSourceScanCm
open private transfer transferExec finish from PrivateRowChronologyCm

set_option maxRecDepth 36000
set_option maxHeartbeats 6300000

abbrev Tape := Port ⊕ Bool

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (scan : Store Port Cell) (reversed output : List Cell) : Store Tape Cell :=
  Sum.elim scan (fun b=>if b then output else reversed)

@[expose] def resultAt : Tape := .inr true
@[expose] def pendingAt : Tape := .inl (.inr .pending)
private def liveAt : Tape := .inl more
private def rawAt : Tape := .inl (.inl (.inr .x))
private def flagAt : Tape := .inl (.inl (.inr .second))

private def scanLink := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def workLink := injection (fun p : CompactSourcePlanCm.Tape=>(.inl (.inl p):Tape))
  (fun _ _ h=>Sum.inl.inj (Sum.inl.inj h))
private def sealPort : Bool→Tape
  | false => rawAt
  | true => .inr false
private def sealLink := injection sealPort (by intro a b h; cases a <;> cases b <;> cases h <;> rfl)
private def forward := injection (J:=Tape) Sum.inr (fun _ _ h=>Sum.inr.inj h)

private def accepted (view : View Tape Cell) := view flagAt == some (.bit true)
private def sealPacket := sealLink.subcall (transfer (some .last))
private def dropPacket := Block.clear rawAt
private def save := Rational.Branch.choose accepted sealPacket dropPacket
private def reset := Block.clear flagAt
private def lap := ((((scanLink.subcall load).seq (workLink.subcall NarrowIndexedSourcePlanCm.block)).seq
  save).seq reset).seq (scanLink.subcall control)

def block := (lap.loop liveAt).seq (forward.subcall PrivateRowChronologyCm.flush)

structure Outcome where
  index : ℕ
  raw : List Cell
  ready : Bool
  work : ℕ

@[expose] def frame (r : Outcome) : List Cell := if r.ready then r.raw++[Cell.last] else []
@[expose] def stream (rs : List Outcome) := rs.flatMap frame
@[expose] def ordinals (rs : List Outcome) := rs.map Outcome.index

@[expose] def start (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (is : List ℕ) : Store Tape Cell :=
  bank (CompactIndexedSourceScanCm.input s w is) [] []

@[expose] def done (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (rs : List Outcome) : Store Tape Cell :=
  bank (CompactIndexedSourceScanCm.input s w []) [] (stream rs)

def plan (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (r : Outcome) : Prop :=
  NarrowIndexedSourcePlanCm.block.Exec (CompactIndexedSourceScanCm.start s r.index w)
    (CompactSourcePlanCm.bank s r.raw [] [] (Compact.bin r.ready.toNat)) r.work

@[expose] def saveFee (r : Outcome) := if r.ready then r.raw.length+3 else r.raw.length+4

@[expose] def stepFee (w : Window) (r : Outcome) :=
  loadFee r.index w+1+r.work+1+saveFee r+1+((Compact.bin r.ready.toNat).length+2)+1+1

@[expose] def price (w : Window) (rs : List Outcome) :=
  (rs.map (fun r=>stepFee w r+2)).sum+1+1+((stream rs).length+1)

private theorem notMounted {I : Type} (l : Link I Tape) (p : Tape) (off : l.fromSlot p=none)
    (i : I) (on : l.toSlot i=some p) : False := by
  rw [l.forward i p on] at off
  cases off

private def mid (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (is : List ℕ)
    (raw flag reversed : List Cell) : Store Tape Cell :=
  bank (CompactIndexedSourceScanCm.store (CompactSourcePlanCm.bank s raw [] [] flag)
    (records is) (TreeIO.tape w.tree) [.mark]) reversed []

private theorem saved (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (is : List ℕ)
    (r : Outcome) (rev : List Cell) :
    save.Exec (mid s w is r.raw (Compact.bin r.ready.toNat) rev)
      (mid s w is [] (Compact.bin r.ready.toNat) ((frame r).reverse++rev)) (saveFee r) := by
  cases ready : r.ready
  · have reject : dropPacket.Exec (mid s w is r.raw (Compact.bin r.ready.toNat) rev)
        (mid s w is [] (Compact.bin r.ready.toNat) rev) (r.raw.length+2) :=
      Block.clear_exec _ rfl rfl (by
        rintro (((p|q)|e)|b) off
        · rfl
        · cases q <;> first | rfl | exact (off rfl).elim
        · cases e <;> rfl
        · cases b <;> rfl)
    have no : accepted (peek (mid s w is r.raw (Compact.bin r.ready.toNat) rev))=false := by
      rw [ready]
      rfl
    simpa only [save,frame,saveFee,ready,Bool.false_eq_true,ite_false,List.reverse_nil,List.nil_append] using
      Rational.Branch.choose_no (P:=sealPacket) no reject
  · have kept := sealLink.subrun (transferExec (some .last) r.raw rev)
      (m:=mid s w is r.raw (Compact.bin r.ready.toNat) rev)
      (s:=mid s w is [] (Compact.bin r.ready.toNat) ((frame r).reverse++rev))
      (by intro p; cases p <;> rfl)
      (by
        intro p
        cases p
        · rfl
        · change finish (some .last) (r.raw.reverse++rev)=(frame r).reverse++rev
          simp [finish,frame,ready,List.reverse_append])
      (by
        rintro (((p|q)|e)|b) off
        · rfl
        · cases q <;> first | rfl | exact (notMounted sealLink _ off false rfl).elim
        · cases e <;> rfl
        · cases b <;> first | rfl | exact (notMounted sealLink _ off true rfl).elim)
    have yes : accepted (peek (mid s w is r.raw (Compact.bin r.ready.toNat) rev))=true := by
      rw [ready]
      rfl
    simpa only [save,saveFee,sealPacket,ready,ite_true,Nat.add_assoc] using
      Rational.Branch.choose_yes (D:=dropPacket) yes kept

private theorem one (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (is : List ℕ)
    (r : Outcome) (rev : List Cell) (planned : plan s w r) :
    lap.Exec (bank (CompactIndexedSourceScanCm.input s w (r.index::is)) rev [])
      (bank (CompactIndexedSourceScanCm.input s w is) ((frame r).reverse++rev) [])
      (stepFee w r) := by
  let loaded := CompactIndexedSourceScanCm.store
    (CompactIndexedSourceScanCm.start s r.index w) (records is) (TreeIO.tape w.tree) [.mark]
  let flag := Compact.bin r.ready.toNat
  let next := (frame r).reverse++rev
  have a := scanLink.subrun (CompactIndexedSourceScanCm.load_run s r.index w is)
    (m:=bank (CompactIndexedSourceScanCm.input s w (r.index::is)) rev [])
    (s:=bank loaded rev []) (fun _=>rfl) (fun _=>rfl) (by
      rintro (p|b) off
      · exact (notMounted scanLink _ off p rfl).elim
      · cases b <;> rfl)
  have b := workLink.subrun planned (m:=bank loaded rev []) (s:=mid s w is r.raw flag rev)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro ((p|e)|b) off
      · exact (notMounted workLink _ off p rfl).elim
      · cases e <;> rfl
      · cases b <;> rfl)
  have c := saved s w is r rev
  have d : reset.Exec (mid s w is [] flag next) (mid s w is [] [] next) (flag.length+2) :=
    Block.clear_exec _ rfl rfl (by
      rintro (((p|q)|e)|b) off
      · rfl
      · cases q <;> first | rfl | exact (off rfl).elim
      · cases e <;> rfl
      · cases b <;> rfl)
  have resumed : control.Exec
      (CompactIndexedSourceScanCm.store (CompactSourcePlanCm.bank s [] [] [] [])
        (records is) (TreeIO.tape w.tree) [.mark])
      (CompactIndexedSourceScanCm.input s w is) 1 := by
    apply Order.Control.exec
    rintro (p|e)
    · rfl
    · cases e with
      | pending | resident => rfl
      | more =>
        change (if ([] : List Cell).head?.isNone && (records is).head?.isSome then Cmd.stay else Cmd.pop).act
          [.mark] = mark is
        cases is <;> simp [mark,records,Packing.segment,Cmd.act]
  have e := scanLink.subrun resumed (m:=mid s w is [] [] next)
    (s:=bank (CompactIndexedSourceScanCm.input s w is) next [])
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (p|b) off
      · exact (notMounted scanLink _ off p rfl).elim
      · cases b <;> rfl)
  simpa only [lap,stepFee,flag,next,Nat.add_assoc] using ((((a.seq b).seq c).seq d).seq e)

theorem reached (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (rs : List Outcome)
    (planned : ∀ r∈rs,plan s w r) :
    block.Exec (start s w (ordinals rs)) (done s w rs) (price w rs) := by
  have walked (rs : List Outcome) (rev : List Cell) (planned : ∀ r∈rs,plan s w r) :
      (lap.loop liveAt).Exec (bank (CompactIndexedSourceScanCm.input s w (ordinals rs)) rev [])
        (bank (CompactIndexedSourceScanCm.input s w []) ((stream rs).reverse++rev) [])
        ((rs.map (fun r=>stepFee w r+2)).sum+1) := by
    induction rs generalizing rev with
    | nil => exact Block.exit lap (i:=liveAt) (m:=bank (CompactIndexedSourceScanCm.input s w []) rev []) rfl
    | cons r rs ih =>
      have begin := one s w (ordinals rs) r rev (planned r List.mem_cons_self)
      have rest := ih ((frame r).reverse++rev) (fun x hx=>planned x (List.mem_cons_of_mem _ hx))
      have live : (bank (CompactIndexedSourceScanCm.input s w (r.index::ordinals rs)) rev []) liveAt≠[] := by
        change [Cell.mark]≠[]
        simp
      simpa only [ordinals,stream,List.map_cons,List.flatMap_cons,List.reverse_append,List.append_assoc,
        List.sum_cons,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using begin.iter live rest
  have gathered := walked rs [] planned
  rw [List.append_nil] at gathered
  have out := forward.subrun (PrivateRowChronologyCm.flush_exec (stream rs) [])
    (m:=bank (CompactIndexedSourceScanCm.input s w []) (stream rs).reverse []) (s:=done s w rs)
    (by intro p; cases p <;> rfl)
    (by
      intro p
      cases p
      · rfl
      · change stream rs++[]=stream rs
        exact List.append_nil _)
    (by rintro (_|b) off; rfl; exact (notMounted forward _ off b rfl).elim)
  simpa only [block,start,price,Nat.add_assoc] using gathered.seq out

theorem published (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (rs : List Outcome) :
    done s w rs resultAt=stream rs := by rfl

theorem emptyPending (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (rs : List Outcome) :
    done s w rs pendingAt=[] := by rfl

open RoughInitializedSetupPacket (Accepted)
open BitYSetup (PricedRow)
open BitYSetup.Field (Strong OutcomeR)
open NativeMixedLedger (FieldSlot slotID)
open NativeInitializedField (Proposal)
open BitYProbeCount (access)

@[expose] def fieldSlot {m : ℕ} (i : Fin (m+1)) : FieldSlot m :=
  if zero : i.val=0 then none else some ⟨i.val-1,by have := i.isLt; omega⟩

theorem slot_exact {m : ℕ} (i : Fin (m+1)) : slotID (fieldSlot i)=i.val := by
  unfold fieldSlot
  split
  · rename_i zero
    exact zero.symm
  · rename_i nonzero
    change i.val-1+1=i.val
    omega

/-- Scan all ordinal positions of the installed accepted pool. Each
framed packet retains the source and bulk templates for its own Strong
record's actual address. -/
theorem allFields {N n m Q r cap : ℕ} (P : FieldSlot m→Proposal N n)
    (s : Store FreshSetupEntryCm.Tape Cell) (seed : T) (book : LateUniformProbeFamily.Tuple P)
    (w : Window) {outs : List (MainInternalChildLoop.Outcome N (Accepted n))} {rows : List T}
    (rowsMatch : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (size : rows.length≤cap)
    (room : (AcceptedFieldArchiveCm.accepted outs).length=m+1)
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
      (∀ i,PricedRow n (access (n+3)+20) (accepted i) (nodes i)) ∧
      ordinals rs=CompactIndexedSourceScanCm.poolOrdinals m ∧
      stream rs=batch (fun i=>packet i (nodes i)) (List.finRange (m+1)) ∧
      block.Exec (start s w (CompactIndexedSourceScanCm.poolOrdinals m)) (done s w rs) (price w rs) := by
  intro accepted packet
  have per (i : Fin (m+1)) :
      ∃ (node : T) (work : ℕ), PricedRow n (access (n+3)+20) (accepted i) node ∧
        plan s w ⟨i.val,TreeIO.tape (packet i node),true,work⟩ := by
    let encoded := Wave3GCompactProbeMount.encoded P (some book)
    let header := CompactSourceArchivePlanCm.savedHeader N n Q r seed
    have inside : i.val < (AcceptedFieldArchiveCm.accepted outs).length := room.symm ▸ i.isLt
    have fullBook : CompactProbeSlotGuardCm.slot i.val encoded =
        some (BitTape.Probe.Cache.vec (fun j=>BitTape.Probe.Cache.item (book (fieldSlot i) j))) := by
      rw [←slot_exact i]
      exact CompactProbeSlotGuardCm.slot_bank
        (fun k=>BitTape.Probe.Cache.vec (fun j=>BitTape.Probe.Cache.item (book k j))) (fieldSlot i)
    obtain ⟨node,priced,projected⟩ := NarrowIndexedArchivePlanCm.selected (Q:=Q) (r:=r)
      i.val w seed encoded rowsMatch size inside
    let f := CompactSourceArchivePlanCm.field w N n (accepted i).Q (accepted i).r node
    have allow : CompactSourceTemplateCm.allowed f := ⟨prime,unit _ (List.getElem_mem inside)⟩
    change BitYCost.Call NarrowIndexedArchivePlanCm.program
      (CompactIndexedArchivePlanCm.input i.val w header encoded (AcceptedFieldArchiveCm.cells rows))
      (if (CompactProbeSlotGuardCm.slot i.val encoded).isSome then CompactIndexedArchivePlanCm.result (i.val+2) f
        else .pair .nil (.bit false)) _ at projected
    rw [fullBook,Option.isSome_some,ite_eq_left rfl,CompactIndexedArchivePlanCm.result,ite_eq_left allow] at projected
    exact ⟨node,_,priced,NarrowIndexedSourcePlanCm.valid_archive s i.val w header encoded (rows.map fun y=>.pair y .nil)
      raw head live (TreeIO.one projected)⟩
  let node i := (per i).choose
  let item (i : Fin (m+1)) : Outcome :=
    ⟨i.val,TreeIO.tape (packet i (node i)),true,(per i).choose_spec.choose⟩
  let rs := (List.finRange (m+1)).map item
  have plans (x : Outcome) (mem : x∈rs) : plan s w x := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact (per i).choose_spec.choose_spec.2
  have order : ordinals rs=CompactIndexedSourceScanCm.poolOrdinals m := by
    simp only [ordinals,rs,List.map_map]
    change (List.finRange (m+1)).map Fin.val=List.range (m+1)
    exact BitXCode.finRange_values (m+1)
  have out : stream rs=batch (fun i=>packet i (node i)) (List.finRange (m+1)) := by
    simp only [stream,rs,List.flatMap_map,item,frame,ite_true,Packing.segment,batch]
  have ran := reached s w rs plans
  rw [order] at ran
  exact ⟨node,rs,fun i=>(per i).choose_spec.choose_spec.1,order,out,ran⟩

end NarrowFieldPlanWalkCm

#print axioms NarrowFieldPlanWalkCm.reached
#print axioms NarrowFieldPlanWalkCm.published
#print axioms NarrowFieldPlanWalkCm.emptyPending

#print axioms NarrowFieldPlanWalkCm.allFields
