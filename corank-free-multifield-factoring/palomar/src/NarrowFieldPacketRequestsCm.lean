/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBulkParityTemplateCm
public import CompactIndexedArchivePlanCm
public import PrivateRowChronologyCm
public import BitTapePackReader
public import ExpandedRadixRecoveryCm
public import Batteries.Tactic.OpenPrivate
import all PrivateRowChronologyCm
import all BitTapePackReader
import all CompactSourceTemplateCm

public section

/-! Split each reached field plan into its original source request and
both ordinary bulk parity requests. Each output keeps the input order. -/
noncomputable section
namespace NarrowFieldPacketRequestsCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (tape width state bill)
open CompactSourceTemplateCm (Field)
open ExpandedRadixRecoveryCm (injection)
open private transfer transferExec finish from PrivateRowChronologyCm

set_option maxRecDepth 36500
set_option maxHeartbeats 7200000
set_option synthInstance.maxSize 120000

inductive Kind where
  | source | evenBulk | oddBulk
  deriving DecidableEq

@[expose] instance : Fintype Kind := ⟨{.source,.evenBulk,.oddBulk},by intro k;cases k <;> simp⟩

abbrev Tape := Walk.Port ⊕ (Unit ⊕ (Kind ⊕ Kind))

def bank (reader : Store Walk.Port Cell) (scratch : List Cell)
    (reversed output : Kind→List Cell) : Store Tape Cell
  | .inl p=>reader p
  | .inr (.inl ())=>scratch
  | .inr (.inr (.inl k))=>reversed k
  | .inr (.inr (.inr k))=>output k

@[expose] def pendingAt : Tape := .inl .src
@[expose] def sourceAt : Tape := .inr (.inr (.inr .source))
@[expose] def evenAt : Tape := .inr (.inr (.inr .evenBulk))
@[expose] def oddAt : Tape := .inr (.inr (.inr .oddBulk))
private def activeAt : Tape := .inl .ctx
private def spareAt : Tape := .inr (.inl ())
private def revAt (k : Kind) : Tape := .inr (.inr (.inl k))
@[expose] def requestAt (k : Kind) : Tape := .inr (.inr (.inr k))

private def reader := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)
private def treePort : Pair.Port→Tape
  | .x=>activeAt
  | .arg=>.inl .tmp
  | .first=>.inl .out
  | .second=>.inl .flag
private def tree := injection treePort (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)
private def emitPort (k : Kind) : Bool→Tape
  | false=>activeAt
  | true=>revAt k
private def emitLink (k : Kind) := injection (emitPort k)
  (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)
private def orientPort (k : Kind) : Bool→Tape
  | false=>revAt k
  | true=>requestAt k
private def orientLink (k : Kind) := injection (orientPort k)
  (by intro i j h; cases i <;> cases j <;> cases h <;> rfl)

structure Job where
  index : ℕ
  field : Field
  form : FieldIncidences.Form (field.n+2)
  coefficientWidth : ℕ
  coefficientWork : ℕ
  coefficients : ∀ j,Call field.code (num j.val) (integer (form j)) coefficientWork
  bound : ∀ j,(form j).natAbs.size≤coefficientWidth

@[expose] def Job.context (j : Job) : T := .pair (num j.index) j.field.code
@[expose] def Job.packet (j : Job) : T := CompactIndexedArchivePlanCm.packet j.index j.field
@[expose] def Job.trial (j : Job) (bulk : Bool) : BitYSource.Rank.Request j.field.N :=
  CompactSourceTemplateCm.request bulk j.field j.form j.coefficientWidth j.coefficientWork j.coefficients j.bound
@[expose] def Job.source (j : Job) : T := Trial.request j.context (j.trial false)
@[expose] def Job.bulkInput (j : Job) : T := NarrowBulkParityTemplateCm.input (j.trial true) j.context j.field.window.upper
@[expose] def Job.bulk (j : Job) (odd : Bool) : T :=
  Trial.request j.context (NarrowBulkParityTemplateCm.request (j.trial true) j.field.window.upper odd)

@[expose] def Job.request (j : Job) : Kind→T
  | .source=>j.source
  | .evenBulk=>j.bulk false
  | .oddBulk=>j.bulk true

theorem packet_source (j : Job) : j.packet.left=j.source := by rfl
theorem packet_bulk (j : Job) : .pair j.packet.right.right j.packet.right.left.right=j.bulkInput := by rfl

private def wrapped (j : Job) : T := .pair j.packet .nil

private def sourceCode : T := .pair (T.arg.fst.fst.mk (.literal (.bit true))) .nil
private def bulkCode : T := .pair ((T.arg.fst.snd.snd.mk T.arg.fst.snd.fst.snd).mk (.literal (.bit true))) .nil

private theorem sourceCall (j : Job) : Call sourceCode (wrapped j) (.pair j.source (.bit true)) 8 :=
  Call.body ((Within.arg.left.left.mk Within.literal).mono (by decide))

private theorem bulkCall (j : Job) : Call bulkCode (wrapped j) (.pair j.bulkInput (.bit true)) 15 :=
  Call.body (((Within.arg.left.right.right.mk Within.arg.left.right.left.right).mk Within.literal).mono (by decide))

private def read := reader.subcall Walk.beginBlock
private def copy := Block.copy activeAt spareAt (by nofun)
private def restore := Block.move spareAt activeAt (by nofun)
private def projectSource := tree.subcall (TreeIO.body sourceCode)
private def projectBulk := tree.subcall (TreeIO.body bulkCode)
private def parity (odd : Bool) := tree.subcall (NarrowBulkParityTemplateCm.block odd)
private def emit (k : Kind) := (emitLink k).subcall (transfer (some .last))
private def orient (k : Kind) := (orientLink k).subcall PrivateRowChronologyCm.flush
private def reset := Order.Control.one (fun (_ : View Tape Cell) p=>match p with
  | .inl .ctx=>.push (.bit true)
  | .inl .flag=>.pop
  | _=>.stay)

private def lap :=
  let src := ((read.seq copy).seq projectSource).seq (emit .source)
  let ready := ((src.seq restore).seq projectBulk).seq copy
  let even := (ready.seq (parity false)).seq (emit .evenBulk)
  let odd := ((even.seq restore).seq (parity true)).seq (emit .oddBulk)
  odd.seq reset

def block := (((lap.loop pendingAt).seq (orient .source)).seq (orient .evenBulk)).seq (orient .oddBulk)

@[expose] def input (js : List Job) := batch Job.packet js
@[expose] def requests (k : Kind) (js : List Job) := batch (fun j=>j.request k) js
def start (js : List Job) : Store Tape Cell :=
  bank (Walk.place (input js) .nil []) [] (fun _=>[]) (fun _=>[])
def done (js : List Job) : Store Tape Cell :=
  bank (Walk.place [] .nil []) [] (fun _=>[]) (fun k=>requests k js)

private def bulkFee (j : Job) (odd : Bool) :=
  bill (NarrowBulkParityTemplateCm.program odd) j.bulkInput (j.bulk odd) true 140

def rowFee (j : Job) :=
  (2*width j.packet+2)+1+(3*width (wrapped j)+4)+1+
    bill sourceCode (wrapped j) j.source true 8+1+(width j.source+1)+1+
    (4*width (wrapped j)+7)+1+bill bulkCode (wrapped j) j.bulkInput true 15+1+
    (3*width j.bulkInput+4)+1+bulkFee j false+1+(width (j.bulk false)+1)+1+
    (4*width j.bulkInput+7)+1+bulkFee j true+1+(width (j.bulk true)+1)+1+1

def price (js : List Job) :=
  (js.map (fun j=>rowFee j+2)).sum+1+
    1+((requests .source js).length+1)+1+((requests .evenBulk js).length+1)+1+((requests .oddBulk js).length+1)

private theorem absent {I : Type} (ln : Link I Tape) (p : Tape) (off : ln.fromSlot p=none)
    (i : I) (same : ln.toSlot i=some p) : False := by
  rw [ln.forward i p same] at off
  cases off

private def stepState (left main flag saved : List Cell) (rev : Kind→List Cell) : Store Tape Cell :=
  bank (Walk.bank left main [] [] flag) saved rev (fun _=>[])

private theorem copied (left : List Cell) (x : T) (rev : Kind→List Cell) :
    copy.Exec (stepState left (tape x) [.bit true] [] rev)
      (stepState left (tape x) [.bit true] (tape x) rev) (3*width x+4) := by
  have run := Block.copy_exec activeAt spareAt (by nofun)
    (m:=stepState left (tape x) [.bit true] [] rev)
    (s:=stepState left (tape x) [.bit true] (tape x) rev) (a:=tape x)
    rfl rfl rfl (by
      rintro (i|(u|(k|k))) off
      · rfl
      · cases u
        exact (off rfl).elim
      · rfl
      · rfl)
  simpa only [copy,TreeIO.tape_len] using run

private theorem restored (left : List Cell) (x : T) (rev : Kind→List Cell) :
    restore.Exec (stepState left [] [.bit true] (tape x) rev)
      (stepState left (tape x) [.bit true] [] rev) (4*width x+7) := by
  have run := Block.move_exec spareAt activeAt (by nofun)
    (m:=stepState left [] [.bit true] (tape x) rev)
    (s:=stepState left (tape x) [.bit true] [] rev) (a:=tape x)
    rfl rfl rfl rfl (by
      rintro (i|(u|(k|k))) off skip
      · cases i <;> first | rfl | exact (skip rfl).elim
      · cases u
        exact (off rfl).elim
      · rfl
      · rfl)
  simpa only [restore,TreeIO.tape_len] using run

private theorem localTree (left saved : List Cell) (rev : Kind→List Cell)
    {P : Block Pair.Port} {x y : T} {work : ℕ}
    (ran : P.Exec (state x true) (state y true) work) :
    (tree.subcall P).Exec (stepState left (tape x) [.bit true] saved rev)
      (stepState left (tape y) [.bit true] saved rev) work := by
  apply tree.subrun ran (fun i=>by cases i <;> rfl) (fun i=>by cases i <;> rfl)
  rintro (i|p) off
  · cases i with
    | src=>rfl
    | ctx=>exact (absent tree _ off .x rfl).elim
    | out=>exact (absent tree _ off .first rfl).elim
    | tmp=>exact (absent tree _ off .arg rfl).elim
    | flag=>exact (absent tree _ off .second rfl).elim
  · rcases p with (⟨⟩|(_|_)) <;> rfl

@[expose] def add (rev : Kind→List Cell) (k : Kind) (x : T) : Kind→List Cell :=
  fun i=>if i=k then (segment x).reverse++rev k else rev i

private theorem emitted (left saved : List Cell) (rev : Kind→List Cell) (k : Kind) (x : T) :
    (emit k).Exec (stepState left (tape x) [.bit true] saved rev)
      (stepState left [] [.bit true] saved (add rev k x)) (width x+1) := by
  have ran := transferExec (some .last) (tape x) (rev k)
  rw [TreeIO.tape_len] at ran
  apply (emitLink k).subrun ran
  · intro p; cases p <;> rfl
  · intro p
    cases p
    · rfl
    · change finish (some .last) ((tape x).reverse++rev k)=add rev k x k
      simp [finish,add,Packing.segment,List.reverse_append]
  · rintro (i|(u|(r|r))) off
    · cases i <;> first | rfl | exact (absent (emitLink k) _ off false rfl).elim
    · cases u; rfl
    · by_cases eq : r=k
      · subst r
        exact (absent (emitLink k) _ off true rfl).elim
      · change rev r=add rev k x r
        simp [add,eq]
    · rfl

private def accumulated (j : Job) (rev : Kind→List Cell) :=
  add (add (add rev .source j.source) .evenBulk (j.bulk false)) .oddBulk (j.bulk true)

private theorem lap_run (j : Job) (left : List Cell) (rev : Kind→List Cell) :
    lap.Exec (stepState (segment j.packet++left) (tape .nil) [] [] rev)
      (stepState left (tape .nil) [] [] (accumulated j rev)) (rowFee j) := by
  let packet := wrapped j
  let src := add rev .source j.source
  let even := add src .evenBulk (j.bulk false)
  let odd := add even .oddBulk (j.bulk true)
  have a := reader.subrun (Walk.begin_run j.packet .nil left [])
    (m:=stepState (segment j.packet++left) (tape .nil) [] [] rev)
    (s:=stepState left (tape packet) [.bit true] [] rev) (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|p) off
      · exact (absent reader _ off i rfl).elim
      · rcases p with (⟨⟩|(_|_)) <;> rfl)
  have b := copied left packet rev
  have c := localTree left (tape packet) rev (TreeIO.one (sourceCall j))
  have d := emitted left (tape packet) rev .source j.source
  have e := restored left packet src
  have f := localTree left [] src (TreeIO.one (bulkCall j))
  have g := copied left j.bulkInput src
  have h := localTree left (tape j.bulkInput) src
    (NarrowBulkParityTemplateCm.reached (j.trial true) j.context j.field.window.upper false)
  have i := emitted left (tape j.bulkInput) src .evenBulk (j.bulk false)
  have k := restored left j.bulkInput even
  have l := localTree left [] even
    (NarrowBulkParityTemplateCm.reached (j.trial true) j.context j.field.window.upper true)
  have m := emitted left [] even .oddBulk (j.bulk true)
  have n : reset.Exec (stepState left [] [.bit true] [] odd) (stepState left (tape .nil) [] [] odd) 1 := by
    apply Order.Control.exec
    rintro (i|p)
    · cases i <;> rfl
    · rcases p with (⟨⟩|(_|_)) <;> rfl
  have throughSource := ((a.seq b).seq c).seq d
  have ready := ((throughSource.seq e).seq f).seq g
  have throughEven := (ready.seq h).seq i
  have throughOdd := ((throughEven.seq k).seq l).seq m
  simpa only [lap,read,projectSource,projectBulk,parity,rowFee,bulkFee,Job.bulkInput,Job.bulk,accumulated,packet,src,even,odd,Nat.add_assoc]
    using throughOdd.seq n

private theorem walk (js : List Job) (rev : Kind→List Cell) :
    (lap.loop pendingAt).Exec (stepState (input js) (tape .nil) [] [] rev)
      (stepState [] (tape .nil) [] [] (fun k=>(requests k js).reverse++rev k))
      ((js.map (fun j=>rowFee j+2)).sum+1) := by
  induction js generalizing rev with
  | nil => exact Block.exit lap (i:=pendingAt) (m:=stepState [] (tape .nil) [] [] rev) rfl
  | cons j js ih =>
    have one := lap_run j (input js) rev
    have tail := ih (accumulated j rev)
    have live : stepState (segment j.packet++input js) (tape .nil) [] [] rev pendingAt≠[] := by
      change segment j.packet++input js≠[]
      simp [Packing.segment]
    have next : (fun k=>(requests k js).reverse++accumulated j rev k) =
        fun k=>(requests k (j::js)).reverse++rev k := by
      funext k
      cases k <;> simp [requests,batch,accumulated,add,Job.request,List.reverse_append,List.append_assoc]
    rw [next] at tail
    simpa only [input,batch,List.flatMap_cons,List.map_cons,List.sum_cons,Nat.add_assoc,
      Nat.add_comm,Nat.add_left_comm] using one.iter live tail

private def finalState (rev output : Kind→List Cell) : Store Tape Cell :=
  bank (Walk.place [] .nil []) [] rev output

private theorem oriented (k : Kind) (rev output : Kind→List Cell) (dst : output k=[]) :
    (orient k).Exec (finalState rev output)
      (finalState (fun i=>if i=k then [] else rev i)
        (fun i=>if i=k then (rev k).reverse else output i)) ((rev k).length+1) := by
  have turn := PrivateRowChronologyCm.flush_exec (rev k).reverse []
  rw [List.reverse_reverse,List.length_reverse] at turn
  apply (orientLink k).subrun turn
  · intro p
    cases p
    · rfl
    · exact dst.symm
  · intro p
    cases p
    · change []=(if k=k then [] else rev k)
      simp
    · change (rev k).reverse++[]=(if k=k then (rev k).reverse else output k)
      simp
  · rintro (p|(_|(i|i))) off
    · rfl
    · rfl
    · by_cases same : i=k
      · subst i
        exact (absent (orientLink k) _ off false rfl).elim
      · change rev i=(if i=k then [] else rev i)
        simp [same]
    · by_cases same : i=k
      · subst i
        exact (absent (orientLink k) _ off true rfl).elim
      · change output i=(if i=k then (rev k).reverse else output i)
        simp [same]

theorem reached (js : List Job) : block.Exec (start js) (done js) (price js) := by
  let scrub := fun k=> (requests k js).reverse
  let firstRev : Kind → List Cell := fun k=>if k=.source then [] else scrub k
  let firstOut : Kind → List Cell := fun k=>if k=.source then (scrub .source).reverse else []
  let secondRev : Kind → List Cell := fun k=>if k=.evenBulk then [] else firstRev k
  let secondOut : Kind → List Cell := fun k=>if k=.evenBulk then (firstRev .evenBulk).reverse else firstOut k
  let lastRev : Kind → List Cell := fun k=>if k=.oddBulk then [] else secondRev k
  let lastOut : Kind → List Cell := fun k=>if k=.oddBulk then (secondRev .oddBulk).reverse else secondOut k
  have gathered := walk js (fun _=>[])
  simp only [List.append_nil] at gathered
  have one := oriented .source scrub (fun _=>[]) rfl
  have two := oriented .evenBulk firstRev firstOut rfl
  have three := oriented .oddBulk secondRev secondOut rfl
  have one' : (orient .source).Exec (finalState scrub (fun _=>[])) (finalState firstRev firstOut)
      ((requests .source js).length+1) := by simpa only [scrub,List.length_reverse] using one
  have two' : (orient .evenBulk).Exec (finalState firstRev firstOut) (finalState secondRev secondOut)
      ((requests .evenBulk js).length+1) := by
    have widthEq : (firstRev .evenBulk).length=(requests .evenBulk js).length := List.length_reverse
    simpa only [widthEq] using two
  have three' : (orient .oddBulk).Exec (finalState secondRev secondOut) (finalState lastRev lastOut)
      ((requests .oddBulk js).length+1) := by
    have widthEq : (secondRev .oddBulk).length=(requests .oddBulk js).length := List.length_reverse
    simpa only [widthEq] using three
  have clear : lastRev=fun _=>[] := by funext k; cases k <;> rfl
  have publish : lastOut=fun k=>requests k js := by
    funext k
    cases k <;> simp [lastOut,secondRev,secondOut,firstRev,firstOut,scrub]
  rw [clear,publish] at three'
  exact (((gathered.seq one').seq two').seq three')

theorem published (js : List Job) (k : Kind) :
    done js (requestAt k)=batch id (js.map (fun j=>j.request k)) := by
  change requests k js=_
  simp only [requests,batch,List.flatMap_map,id_eq]

theorem input_frames (js : List Job) : input js=batch id (js.map Job.packet) := by
  simp only [input,batch,List.flatMap_map,id_eq]

theorem same_context (j : Job) (k : Kind) :
    (j.request k).left=.pair (num j.index) j.field.code := by
  cases k <;> rfl

/-- The decoder context can be initialized from a blank work area. -/
def unopened (js : List Job) := stepState (input js) [] [] [] (fun _=>[])
def finished (js : List Job) :=
  bank (Walk.bank [] [] [] [] []) [] (fun _=>[]) (fun k=>requests k js)

private def arm := Order.Control.one (fun (_ : View Tape Cell) p=>match p with
  | .inl .ctx=>.push (.bit true)
  | _=>.stay)

def mountedBlock := (arm.seq block).seq (Block.clear activeAt)

theorem mounted (js : List Job) :
    mountedBlock.Exec (unopened js) (finished js) (price js+6) := by
  have armed : arm.Exec (unopened js) (start js) 1 := by
    apply Order.Control.exec
    rintro (i|p)
    · cases i <;> rfl
    · rcases p with (⟨⟩|(_|_)) <;> rfl
  have erase : (Block.clear activeAt).Exec (done js) (finished js) 3 :=
    Block.clear_exec _ (a:=[Cell.bit true]) rfl rfl (by
      rintro (i|p) off
      · cases i <;> first | rfl | exact (off rfl).elim
      · rcases p with (⟨⟩|(_|_)) <;> rfl)
  have all := (armed.seq (reached js)).seq erase
  have sizes : 1+1+price js+1+3=price js+6 := by omega
  rw [sizes] at all
  exact all

theorem finished_requests (js : List Job) (k : Kind) :
    finished js (requestAt k)=batch id (js.map (fun j=>j.request k)) := published js k

theorem affine (js : List Job) (rowBound frameBound : ℕ)
    (fits : ∀ j∈js,rowFee j≤rowBound)
    (short : ∀ j∈js,∀ k,width (j.request k)≤frameBound) :
    price js≤js.length*(rowBound+2+3*(frameBound+1))+7 := by
  have fees : (js.map (fun j=>rowFee j+2)).sum≤js.length*(rowBound+2) := by
    induction js with
    | nil => exact Nat.zero_le _
    | cons j js ih =>
      have head := fits j List.mem_cons_self
      have rest := ih (fun r h=>fits r (List.mem_cons_of_mem _ h)) (fun r h=>short r (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have data (k : Kind) : (requests k js).length≤js.length*(frameBound+1) :=
    Packing.batch_length (fun j=>j.request k) js (fun j h=>short j h k)
  have a := data .source
  have b := data .evenBulk
  have c := data .oddBulk
  unfold price
  rw [Nat.mul_add,Nat.mul_comm _ (3*(frameBound+1)),Nat.mul_assoc,Nat.mul_comm (frameBound+1) js.length]
  omega

end NarrowFieldPacketRequestsCm

#print axioms NarrowFieldPacketRequestsCm.reached
#print axioms NarrowFieldPacketRequestsCm.published
#print axioms NarrowFieldPacketRequestsCm.same_context

#print axioms NarrowFieldPacketRequestsCm.mounted
#print axioms NarrowFieldPacketRequestsCm.affine
