/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBandTargetLookupCm
public import Batteries.Tactic.OpenPrivate
public import PrivateRowChronologyCm
import all PrivateRowChronologyCm

public section

/-! Restore one exact pair frame per target ticket in chronological
order, inserting a framed nil for each missing ticket. -/
noncomputable section
namespace NarrowBandTargetDenseCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open private transfer transferExec finish from PrivateRowChronologyCm

set_option maxRecDepth 35000
set_option maxHeartbeats 6700000
set_option synthInstance.maxSize 100000

abbrev Tape := BulkMatchedSelectCm.Tape ⊕ Bool

@[expose] def bank (fences hits flag chosen scratch reversed out : List Cell) : Store Tape Cell :=
  Sum.elim (BulkMatchedSelectCm.bank fences hits flag chosen scratch) (fun b=>if b then out else reversed)

@[expose] def fenceAt : Tape := .inl BulkMatchedSelectCm.fenceAt
@[expose] def hitsAt : Tape := .inl BulkMatchedSelectCm.repliesAt
@[expose] def resultAt : Tape := .inr true
private def chosenAt : Tape := .inl BulkMatchedSelectCm.chosenAt

private def select := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def payloadPort : BulkMatchedPayloadCm.Tape → Tape
  | .source=>fenceAt
  | .scratch=>.inl BulkMatchedSelectCm.scratchAt
  | .output=>chosenAt
private def drop := injection payloadPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)
private def seedRule (v : View Tape Cell) (p : Tape) : Cmd Cell :=
  if p=chosenAt ∧ (v chosenAt).isNone then .push (.bit true) else .stay
private def seed := Order.Control.one seedRule
private def sealPort : Bool→Tape | false=>chosenAt | true=>.inr false
private def sealLink := injection sealPort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)
private def forward := injection (J:=Tape) Sum.inr (fun _ _ h=>Sum.inr.inj h)

private def lap := (((select.subcall BulkMatchedSelectCm.block).seq
  (drop.subcall (BulkMatchedPayloadCm.block false))).seq seed).seq
    (sealLink.subcall (transfer (some .last)))

def block := (lap.loop fenceAt).seq (forward.subcall PrivateRowChronologyCm.flush)

@[expose] def sparse : ℕ → List (Option T) → List Row
  | _,[]=>[]
  | i,t::ts=>(t.map (fun x=>(i,TreeIO.word x))).toList++sparse (i+1) ts

@[expose] def fences : ℕ → List (Option T) → List Row
  | _,[]=>[]
  | i,_::ts=>(i+1,[])::fences (i+1) ts

@[expose] def stream (ts : List (Option T)) := batch (fun t=>t.getD .nil) ts

@[expose] def start (w i : ℕ) (ts : List (Option T)) : Store Tape Cell :=
  bank (BitTape.output w (fences i ts)) (BitTape.output w (sparse i ts)) [] [] [] [] []

@[expose] def done (ts : List (Option T)) : Store Tape Cell := bank [] [] [] [] [] [] (stream ts)

@[expose] def price (w b : ℕ) (ts : List (Option T)) :=
  ts.length*(BulkMatchedSelectCm.fee w b 1+BulkMatchedPayloadCm.fee false w []+8+b+2)+
    1+1+((stream ts).length+1)

private theorem notMounted {I : Type} (l : Link I Tape) (p : Tape) (no : l.fromSlot p=none)
    (i : I) (has : l.toSlot i=some p) : False := by
  rw [l.forward i p has] at no
  cases no

private theorem lower (i : ℕ) (ts : List (Option T)) :
    ∀ r∈sparse i ts,i ≤ r.1 ∧ r.1 < i+ts.length := by
  induction ts generalizing i with
  | nil => intro r found; cases found
  | cons t ts ih =>
    intro r found
    rcases List.mem_append.mp found with head|rest
    · cases t with
      | none => cases head
      | some x =>
        have same := List.mem_singleton.mp head
        subst r
        simp [List.length_cons]
    · have h := ih (i+1) r rest
      simp only [List.length_cons]
      omega

private theorem wordNe (t : T) : TreeIO.word t≠[] := by cases t <;> simp [TreeIO.word]

private theorem widths (i : ℕ) (ts : List (Option T)) (b : ℕ)
    (fit : ∀ t∈ts,TreeIO.width (t.getD .nil)≤b) :
    ∀ r∈sparse i ts,r.2.length≤b := by
  induction ts generalizing i with
  | nil => intro r h; cases h
  | cons t ts ih =>
    intro r h
    rcases List.mem_append.mp h with head|tail
    · cases t with
      | none => cases head
      | some x =>
        have same := List.mem_singleton.mp head
        subst r
        exact fit (some x) List.mem_cons_self
    · exact ih (i+1) (fun t mem=>fit t (List.mem_cons_of_mem _ mem)) r tail

private theorem step (w b i : ℕ) (t : Option T) (ts : List (Option T))
    (count : i+(t::ts).length<2^w) (cap : ∀ x∈(t::ts),TreeIO.width (x.getD .nil)≤b)
    (rev : List Cell) :
    lap.Exec (bank (BitTape.output w (fences i (t::ts))) (BitTape.output w (sparse i (t::ts))) [] [] [] rev [])
      (bank (BitTape.output w (fences (i+1) ts)) (BitTape.output w (sparse (i+1) ts)) [] [] []
        ((segment (t.getD .nil)).reverse++rev) [])
      (BulkMatchedSelectCm.fee w b 1+BulkMatchedPayloadCm.fee false w []+8+b) := by
  let hit := (t.map (fun x=>(i,TreeIO.word x))).toList
  let tail := sparse (i+1) ts
  let unread := BitTape.output w (fences (i+1) ts)
  let f := BitTape.ready w (i+1,[])++unread
  let rest := BitTape.output w tail
  let body := t.elim [] TreeIO.tape
  let row := t.getD .nil
  let stage (fs reply picked log : List Cell) := bank fs reply [] picked [] log []
  have fit (r : Row) (mem : r∈hit++tail) : r.1<2^w ∧ r.2.length≤b :=
    ⟨(lower i (t::ts) r mem).2.trans count,widths i (t::ts) b cap r mem⟩
  have inHit (r : Row) (mem : r∈hit) : r.1 < i+1 ∧ r.2≠[] := by
    cases t with
    | none => simp [hit] at mem
    | some x =>
      have same := List.mem_singleton.mp mem
      subst r
      exact ⟨Nat.lt_succ_self _,wordNe x⟩
  have inside : i+1 < 2^w := (by simp only [List.length_cons] at count; omega)
  have take := BulkMatchedSelectCm.reached w b (i+1) [] unread [] hit tail inside fit inHit
    (fun r h=>(lower (i+1) ts r h).1)
  have exactBody : BulkMatchedSelectCm.selected [] hit=body := by cases t <;> rfl
  rw [exactBody] at take
  have selected := select.subrun take (m:=stage f (BitTape.output w (hit++tail)) [] rev)
    (s:=stage f rest body rev) (fun _=>rfl) (fun _=>rfl)
    (by rintro (p|q) h; exact (notMounted select _ h p rfl).elim; cases q <;> rfl)
  have dropped := drop.subrun (BulkMatchedPayloadCm.reached false w (i+1) [] unread body)
    (m:=stage f rest body rev) (s:=stage unread rest body rev)
    (by intro p; cases p <;> rfl) (by intro p; cases p <;> rfl)
    (by
      rintro ((p|q)|b) off
      · cases p <;> first | rfl | exact (notMounted drop _ off .source rfl).elim
      · cases q <;> rfl
      · cases b <;> rfl)
  have filled : seed.Exec (stage unread rest body rev) (stage unread rest (TreeIO.tape row) rev) 1 := by
    apply Order.Control.exec
    rintro ((p|q)|b)
    · rfl
    · cases q
      · rfl
      · cases t with
        | none => rfl
        | some x => cases x <;> rfl
    · cases b <;> rfl
  have sealed := sealLink.subrun (transferExec (some .last) (TreeIO.tape row) rev)
    (m:=stage unread rest (TreeIO.tape row) rev)
    (s:=stage unread rest [] ((segment row).reverse++rev))
    (by intro p; cases p <;> rfl)
    (by
      intro p
      cases p
      · rfl
      · change finish (some .last) ((TreeIO.tape row).reverse++rev)=(segment row).reverse++rev
        simp [Packing.segment,finish,List.reverse_append])
    (by
      rintro ((p|q)|z) h
      · rfl
      · cases q
        · rfl
        · exact (notMounted sealLink _ h false rfl).elim
      · cases z
        · exact (notMounted sealLink _ h true rfl).elim
        · rfl)
  have hLength : hit.length≤1 := by cases t <;> simp [hit]
  have bounded := cap t List.mem_cons_self
  have sealLength := TreeIO.tape_len row
  have cost : BulkMatchedSelectCm.fee w b hit.length+1 + BulkMatchedPayloadCm.fee false w []+1 + 1+1 +
      ((TreeIO.tape row).length+1) ≤ BulkMatchedSelectCm.fee w b 1+BulkMatchedPayloadCm.fee false w []+8+b := by
    have selectCost : BulkMatchedSelectCm.fee w b hit.length≤BulkMatchedSelectCm.fee w b 1 := by
      unfold BulkMatchedSelectCm.fee BulkMatchedSelectCm.charge
      exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hLength) _) _
    change TreeIO.width row≤b at bounded
    omega
  have ran := (((selected.seq dropped).seq filled).seq sealed).mono cost
  simpa only [lap,stage,f,rest,unread,hit,tail,row,BitTape.output,BitTape.block,BitTape.ready,
    List.flatMap_cons,fences,sparse] using ran

theorem reached (w i b : ℕ) (ts : List (Option T)) (total : i+ts.length<2^w)
    (fit : ∀ t∈ts,TreeIO.width (t.getD .nil)≤b) :
    block.Exec (start w i ts) (done ts) (price w b ts) := by
  let charge := BulkMatchedSelectCm.fee w b 1+BulkMatchedPayloadCm.fee false w []+8+b
  have walk (i : ℕ) (ts : List (Option T)) (rev : List Cell) (total : i+ts.length<2^w)
      (fit : ∀ t∈ts,TreeIO.width (t.getD .nil)≤b) :
      (lap.loop fenceAt).Exec (bank (BitTape.output w (fences i ts)) (BitTape.output w (sparse i ts)) [] [] [] rev [])
        (bank [] [] [] [] [] ((stream ts).reverse++rev) []) (ts.length*(charge+2)+1) := by
    induction ts generalizing i rev with
    | nil =>
      simpa only [fences,sparse,stream,batch,List.flatMap_nil,List.reverse_nil,List.nil_append,
        List.length_nil,zero_mul,zero_add,BitTape.output,BitTape.block] using
        Block.exit lap (i:=fenceAt) (m:=bank [] [] [] [] [] rev []) rfl
    | cons t ts ih =>
      have turn := step w b i t ts total fit rev
      have rest : i+1+ts.length<2^w := by simp only [List.length_cons] at total; omega
      have read := ih (i+1) ((segment (t.getD .nil)).reverse++rev) rest
        (fun x h=>fit x (List.mem_cons_of_mem _ h))
      have active : (bank (BitTape.output w (fences i (t::ts))) (BitTape.output w (sparse i (t::ts))) [] [] [] rev []) fenceAt≠[] := by
        simp [bank,fenceAt,BulkMatchedSelectCm.fenceAt,BulkMatchedSelectCm.bank,Merge.setup,Merge.bank,fences,
          BitTape.output,BitTape.block,BitTape.stage,BitTape.pack]
      simpa only [stream,batch,List.flatMap_cons,List.reverse_append,List.append_assoc,List.length_cons,
        Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,charge] using turn.iter active read
  have prepared := walk i ts [] total fit
  simp only [List.append_nil] at prepared
  have put := forward.subrun (PrivateRowChronologyCm.flush_exec (stream ts) [])
    (m:=bank [] [] [] [] [] (stream ts).reverse []) (s:=done ts)
    (by intro p; cases p <;> rfl) (by
      intro p
      cases p
      · rfl
      · change stream ts++[]=stream ts
        exact List.append_nil _)
    (by rintro (_|b) h; rfl; exact (notMounted forward _ h b rfl).elim)
  simpa only [block,start,price,charge,Nat.add_assoc] using prepared.seq put

end NarrowBandTargetDenseCm

#print axioms NarrowBandTargetDenseCm.reached
