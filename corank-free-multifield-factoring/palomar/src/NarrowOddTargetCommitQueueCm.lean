/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddCommitPipelineCm
public import NarrowBandCommitQueueCm
public import LaterBandTargetLatchCm
public import Batteries.Tactic.OpenPrivate
import all NarrowBandCommitQueueCm

public section

/-! Read one dense certificate per original target, latch only an
absent target, and commit the complete multiarchive reply to both ledgers. -/
noncomputable section
namespace NarrowOddTargetCommitQueueCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape width)
open ExpandedRadixRecoveryCm (injection)
open LaterBandTargetLatchCm (latch)
open private project projected from NarrowBandCommitQueueCm

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8500000

abbrev Ledger := NarrowOddLedgerCommitCm.Tape
abbrev Tape := Ledger⊕(Walk.Port⊕Unit)

@[expose] def bank (writer : Store Ledger Cell) (reader : Store Walk.Port Cell) (failed : List Cell) : Store Tape Cell :=
  Sum.elim writer (Sum.elim reader (fun _=>failed))

@[expose] def inputPort : Tape := .inr (.inl .src)
@[expose] def failurePort : Tape := .inr (.inr ())
@[expose] def replyPort : Tape := .inl NarrowOddLedgerCommitCm.ctx
@[expose] def ledgerPort : Tape := .inl NarrowOddLedgerCommitCm.ledgerPort
@[expose] def keyPort : Tape := .inl NarrowOddLedgerCommitCm.keyPort
@[expose] def bookPort : Tape := .inl NarrowOddLedgerCommitCm.bookPort

private def readPort : Walk.Port→Tape
  | .ctx => replyPort
  | i => .inr (.inl i)
private def read := injection readPort (by
  intro i j h
  cases i <;> cases j <;> cases h <;> rfl)
private def projectPort : Pair.Port→Tape
  | .x => replyPort
  | .arg => .inr (.inl .tmp)
  | .first => .inr (.inl .out)
  | .second => .inr (.inl .flag)
private def projectLink := injection projectPort (by
  intro i j h
  cases i <;> cases j <;> cases h <;> rfl)
private def keep := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)

private theorem off {I : Type} (l : Link I Tape) (p : Tape) (h : l.fromSlot p=none)
    (i : I) (on : l.toSlot i=some p) : False := by
  rw [l.forward i p on] at h
  cases h

private def arm := Order.Control.one (fun (_ : View Tape Cell) p=>
  if p=replyPort then .push (.bit true) else .stay)

private def stampRule (late : Bool) (v : View Tape Cell) (i : Tape) : Cmd Cell :=
  if i=failurePort then
    if late && (v replyPort == some (.bit true)) && (v failurePort).isNone
    then .push .mark else .stay
  else .stay
private def stamp (late : Bool) := Order.Control.one (stampRule late)

def lap (late : Bool) :=
  (((((arm.seq (read.subcall Walk.beginBlock)).seq
    (projectLink.subcall (TreeIO.body project))).seq (stamp late)).seq
    (keep.subcall NarrowOddLedgerCommitCm.block)).seq (Block.clear replyPort))

def block (late : Bool) := (lap late).loop inputPort

@[expose] def writer (reply : List Cell) (book : T) (ledger keys : List Cell) : Store Ledger Cell :=
  NarrowOddLedgerCommitCm.bank (Walk.bank [] reply [] [] []) [] (tape book) ledger keys

@[expose] def state (book : T) (pending ledger keys : List Cell) (failed : Bool) : Store Tape Cell :=
  bank (writer [] book ledger keys) (Walk.bank pending [] [] [] []) (latch failed)

@[expose] def retained : T→Bool
  | .nil => false
  | .pair _ _ => true

inductive Commits (book : T) :
    T → List Cell → List Cell → List Cell → List Cell → ℕ → Prop
  | miss (ledger keys : List Cell) : Commits book .nil ledger ledger keys keys 5
  | hit (source : BandArchiveRationalParityCm.Archive) (bulk : List BandArchiveRationalParityCm.Archive)
      (xs : List NarrowOddCertificateSurveyCm.Item) (old : List CorrectedPrivateSurveyCm.Public)
      (keys : List Cell) (same : NarrowOddCertificateSurveyCm.archives xs=source::bulk)
      (resident : ∀ it∈xs,book=CorrectedArchiveBookMountCm.savedBook it.job) :
      Commits book
        (PrivateCompletionDictionaryCm.record
          (NarrowOddCertificateCommitCm.certificate source bulk))
        (CorrectedArchiveLedgerAppendCm.stream old).reverse
        (CorrectedArchiveLedgerAppendCm.stream (old++NarrowOddCertificateSurveyCm.rows xs)).reverse
        keys
        ((segment (PrivateCompletionDictionaryCm.record
          (NarrowOddCertificateCommitCm.certificate source bulk))).reverse++keys)
        (NarrowOddLedgerCommitCm.price
          (NarrowOddCertificateCommitCm.certificate source bulk) book xs)

private theorem head (r : T) : ((tape r).head?==some (.bit true)) = !retained r := by
  cases r <;> rfl

private theorem invoke {book : T} {r : T} {old new keys nextKeys : List Cell} {work : ℕ}
    (h : Commits book r old new keys nextKeys work) :
    NarrowOddLedgerCommitCm.block.Exec (writer (tape r) book old keys)
      (writer (if retained r then tape .nil else []) book new nextKeys) work := by
  cases h with
  | miss => exact NarrowOddLedgerCommitCm.missed book old keys
  | hit source bulk xs old keys same resident =>
    exact NarrowOddLedgerCommitCm.committed source bulk xs book same resident old keys

def fee (r : T) (work : ℕ) :=
  1+1+(2*width r+2)+1+TreeIO.bill project (.pair r .nil) r false 6+
    1+1+1+work+1+(if retained r then 3 else 2)

theorem onetarget (book : T) (late failed : Bool) {r : T} {work : ℕ}
    (rest : List Cell) {old new keys nextKeys : List Cell}
    (ran : Commits book r old new keys nextKeys work) :
    (lap late).Exec (state book (segment r++rest) old keys failed)
      (state book rest new nextKeys (failed || (late && !retained r))) (fee r work) := by
  let failed' := failed || (late && !retained r)
  let stage (raw : List Cell) (rd : Store Walk.Port Cell) (ledger log : List Cell) (bad : Bool) :=
    bank (writer raw book ledger log) rd (latch bad)
  let pending := Walk.bank (segment r++rest) [] [] [] []
  let advanced := Walk.bank rest [] [] [] []
  let armed := stage (tape .nil) pending old keys failed
  let readFrame := stage (tape (.pair r .nil)) (Walk.bank rest [] [] [] [.bit true]) old keys failed
  let ready := stage (tape r) advanced old keys failed
  let marked := stage (tape r) advanced old keys failed'
  let reply := if retained r then tape .nil else []
  let after := stage reply advanced new nextKeys failed'
  have a : arm.Exec (state book (segment r++rest) old keys failed) armed 1 := by
    apply Order.Control.exec
    rintro ((i|j)|(p|u))
    · cases i <;> rfl
    · cases j <;> rfl
    · cases p <;> rfl
    · cases u; rfl
  have b := read.subrun (Walk.begin_run r .nil rest []) (m:=armed) (s:=readFrame)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((i|j)|(p|u)) h
      · cases i <;> first | rfl | exact (off read _ h .ctx rfl).elim
      · cases j <;> rfl
      · cases p <;> first | rfl | exact (off read _ h .src rfl).elim | exact (off read _ h .flag rfl).elim
      · cases u; rfl)
  have c := projectLink.subrun (TreeIO.one (projected r)) (m:=readFrame) (s:=ready)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((i|j)|(p|u)) h
      · cases i <;> first | rfl | exact (off projectLink _ h .x rfl).elim
      · cases j <;> rfl
      · cases p <;> first | rfl | exact (off projectLink _ h .second rfl).elim
      · cases u; rfl)
  have d : (stamp late).Exec ready marked 1 := by
    apply Order.Control.exec
    rintro (i|(i|u))
    · rfl
    · cases i <;> rfl
    · cases u
      cases failed <;> cases late <;> cases r <;> rfl
  have e := keep.subrun (invoke ran) (m:=marked) (s:=after) (fun _=>rfl) (fun _=>rfl) (by
    rintro (i|_) h
    · exact (off keep _ h i rfl).elim
    · rfl)
  have done : (Block.clear replyPort).Exec after (state book rest new nextKeys failed') (reply.length+2) := by
    apply Block.clear_exec replyPort rfl rfl
    rintro ((i|j)|_) h
    · cases i <;> first | rfl | exact (h rfl).elim
    · cases j <;> rfl
    · rfl
  have charged : reply.length+2=(if retained r then 3 else 2) := by
    dsimp only [reply]
    cases retained r <;> rfl
  rw [charged] at done
  simpa only [lap,fee,Nat.add_assoc] using ((((a.seq b).seq c).seq d).seq e).seq done

inductive Trace (book : T) :
    List T → List Cell → List Cell → List Cell → List Cell → ℕ → Prop
  | done (old keys : List Cell) : Trace book [] old old keys keys 0
  | next {r : T} {rest : List T} {old mid new keys midKeys nextKeys : List Cell} {work later : ℕ}
      (one : Commits book r old mid keys midKeys work)
      (following : Trace book rest mid new midKeys nextKeys later) :
      Trace book (r::rest) old new keys nextKeys (fee r work+2+later)

@[expose] def missed (rs : List T) : Bool := rs.any (fun r=> !retained r)

theorem reached {book : T} {rs : List T} {old new keys nextKeys : List Cell} {work : ℕ}
    (trace : Trace book rs old new keys nextKeys work) (late failed : Bool) :
    (block late).Exec (state book (batch id rs) old keys failed)
      (state book [] new nextKeys (failed || (late && missed rs))) (work+1) := by
  induction trace generalizing failed with
  | done old keys =>
    simpa [block,batch,missed] using
      Block.exit (lap late) (i:=inputPort) (m:=state book [] old keys failed) rfl
  | @next r rs old mid new keys midKeys nextKeys work later one rest ih =>
    have openTarget : state book (batch id (r::rs)) old keys failed inputPort≠[] := by
      change segment r++batch id rs≠[]
      simp [Packing.segment]
    have single := onetarget book late failed (batch id rs) one
    have later := ih (failed || (late && !retained r))
    have latchStep : ((failed || (late && !retained r)) || (late && missed rs)) =
        (failed || (late && missed (r::rs))) := by
      simp only [missed,List.any_cons]
      cases late <;> cases failed <;> cases retained r <;> rfl
    rw [latchStep] at later
    simpa only [block,batch,List.flatMap_cons,id_eq,Nat.add_assoc] using single.iter openTarget later

end NarrowOddTargetCommitQueueCm

#print axioms NarrowOddTargetCommitQueueCm.onetarget
#print axioms NarrowOddTargetCommitQueueCm.reached
