/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowPairedLedgerCommitCm
public import BitTapePackReader
import all BitTapePackReader
import all NarrowPairedLedgerCommitCm

public section

/-! Consume one paired reply per original target. A later blank
reply sets the band failure latch before clearing its local flag. -/
noncomputable section
namespace NarrowBandCommitQueueCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (tape)
open ExpandedRadixRecoveryCm (injection)
open NarrowPairedLedgerCommitCm (replyPort flagPort)

set_option maxRecDepth 34500
set_option maxHeartbeats 5500000

abbrev Ledger := NarrowPairedLedgerCommitCm.Tape
abbrev Tape := Ledger ⊕ (Walk.Port ⊕ Unit)
local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (written : Store Ledger Cell) (reader : Store Walk.Port Cell) (failed : List Cell) : Store Tape Cell :=
  Sum.elim written (Sum.elim reader (fun _=>failed))

@[expose] def inputPort : Tape := .inr (.inl .src)
@[expose] def failurePort : Tape := .inr (.inr ())
@[expose] def ledgerFlag : Tape := .inl flagPort
@[expose] def replyAt : Tape := .inl replyPort

private def readPort : Walk.Port → Tape
  | .ctx => replyAt
  | i => .inr (.inl i)

private def pairPort : Pair.Port → Tape
  | .x => replyAt
  | .arg => .inr (.inl .tmp)
  | .first => .inr (.inl .out)
  | .second => .inr (.inl .flag)

private def read := injection readPort (by intro i j h;cases i <;> cases j <;> cases h <;> rfl)
private def pair := injection pairPort (by intro i j h;cases i <;> cases j <;> cases h <;> rfl)
private def keep := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)

private def project : T := .pair (T.arg.fst.mk (.literal (.bit false))) .nil

private theorem projected (r : T) : Call project (.pair r .nil) (.pair r (.bit false)) 6 :=
  Call.body ((Within.arg.left.mk Within.literal).mono (by decide))

private def stampRule (late : Bool) (v : View Tape Cell) : Tape → Cmd Cell
  | .inr (.inr ()) =>
    if late && (v ledgerFlag).isNone && (v failurePort).isNone then .push .mark else .stay
  | _ => .stay
private def stamp (late : Bool) := Order.Control.one (stampRule late)

private def clear := Block.clear ledgerFlag
private def armRule (_ : View Tape Cell) : Tape → Cmd Cell
  | .inl (.inl (.inl (.inl (.inr .x)))) => .push (.bit true)
  | _ => .stay
private def armReply := Order.Control.one armRule

def lap (late : Bool) :=
  (((((armReply.seq (read.subcall Walk.beginBlock)).seq
    (pair.subcall (TreeIO.body project))).seq (keep.subcall NarrowPairedLedgerCommitCm.block)).seq
      (stamp late)).seq clear)

def block (late : Bool) := (lap late).loop inputPort

@[expose] def failTape (failed : Bool) : List Cell := if failed then [.mark] else []

@[expose] def state (s : Store FreshSetupEntryCm.Tape Cell) (pending flags keys prior : List Cell) (failed : Bool) : Store Tape Cell :=
  bank (NarrowPairedLedgerCommitCm.state s [] flags prior keys) (Walk.bank pending [] [] [] []) (failTape failed)

def fee (r : T) (retained : Bool) (work : ℕ) :=
  1+1+(2*TreeIO.width r+2)+1+TreeIO.bill project (.pair r .nil) r false 6+
    1+work+1+1+1+((if retained then 1 else 0)+2)

theorem onetarget (s : Store FreshSetupEntryCm.Tape Cell) (late failed retained : Bool)
    {r : T} {work : ℕ} (rest old new keys nextKeys : List Cell)
    (ran : NarrowPairedLedgerCommitCm.block.Exec
      (NarrowPairedLedgerCommitCm.state s (tape r) [] old keys)
      (NarrowPairedLedgerCommitCm.state s [] (if retained then [.bit true] else []) new nextKeys) work) :
    (lap late).Exec (state s (Packing.segment r++rest) [] keys old failed)
      (state s rest [] nextKeys new (failed || (late && !retained))) (fee r retained work) := by
  let oldFields := Walk.bank (Packing.segment r++rest) [] [] [] []
  let ready := bank (NarrowPairedLedgerCommitCm.state s (tape .nil) [] old keys) oldFields (failTape failed)
  let staged := bank (NarrowPairedLedgerCommitCm.state s (tape (.pair r .nil)) [] old keys)
    (Walk.bank rest [] [] [] [.bit true]) (failTape failed)
  let opened := bank (NarrowPairedLedgerCommitCm.state s (tape r) [] old keys)
    (Walk.bank rest [] [] [] []) (failTape failed)
  let flag : List Cell := if retained then [.bit true] else []
  let done := state s rest flag nextKeys new failed
  let marked := state s rest flag nextKeys new (failed || (late && !retained))
  have arm : armReply.Exec (state s (Packing.segment r++rest) [] keys old failed) ready 1 := by
    apply Order.Control.exec
    rintro (((((_ | j) | _) | _) | _) | (_ | _))
    · rfl
    · cases j <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have openedField := read.subrun (Walk.begin_run r .nil rest [])
    (m:=ready) (s:=staged) (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl) (by
      rintro (((((_ | j) | _) | _) | _) | (i | _)) off
      · rfl
      · cases j <;> try rfl
        have bad := off.symm.trans (read.forward .ctx replyAt rfl)
        cases bad
      · rfl
      · rfl
      · rfl
      · cases i <;> try rfl
        · have bad := off.symm.trans (read.forward .src inputPort rfl)
          cases bad
        · have bad := off.symm.trans (read.forward .flag (.inr (.inl .flag)) rfl)
          cases bad
      · rfl)
  have fetched := pair.subrun (TreeIO.one (projected r)) (m:=staged) (s:=opened)
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl) (by
      rintro (((((_ | j) | _) | _) | _) | (i | _)) off
      · rfl
      · cases j <;> try rfl
        have bad := off.symm.trans (pair.forward .x replyAt rfl)
        cases bad
      · rfl
      · rfl
      · rfl
      · cases i <;> try rfl
        have bad := off.symm.trans (pair.forward .second (.inr (.inl .flag)) rfl)
        cases bad
      · rfl)
  have committed := keep.subrun ran (m:=opened) (s:=done)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) off
      · have bad := off.symm.trans (keep.forward i (.inl i) rfl)
        cases bad
      · rfl)
  have tagged : (stamp late).Exec done marked 1 := by
    apply Order.Control.exec
    rintro (_|(_|i))
    · rfl
    · rfl
    · cases i
      cases late <;> cases failed <;> cases retained <;> rfl
  have cleaned : clear.Exec marked (state s rest [] nextKeys new (failed || (late && !retained)))
      (flag.length+2) := by
    apply Block.clear_exec (a:=flag)
    · cases retained <;> rfl
    · rfl
    · rintro (((((_ | j) | _) | _) | _) | _) off
      · rfl
      · cases j <;> first | rfl | exact (off rfl).elim
      · rfl
      · rfl
      · rfl
      · rfl
  have result := ((((arm.seq openedField).seq fetched).seq committed).seq tagged).seq cleaned
  have length : flag.length=(if retained then 1 else 0) := by cases retained <;> rfl
  simpa only [lap,fee,length,Nat.add_assoc] using result

inductive Trace (s : Store FreshSetupEntryCm.Tape Cell) :
    List T → List Cell → List Cell → List Cell → List Cell → List Bool → ℕ → Prop
  | done (old keys : List Cell) : Trace s [] old old keys keys [] 0
  | next {r : T} {rs : List T} {old mid new keys midKeys nextKeys : List Cell}
      {retained : Bool} {more : List Bool} {work tail : ℕ}
      (pair : NarrowPairedLedgerCommitCm.block.Exec
        (NarrowPairedLedgerCommitCm.state s (tape r) [] old keys)
        (NarrowPairedLedgerCommitCm.state s [] (if retained then [.bit true] else []) mid midKeys) work)
      (following : Trace s rs mid new midKeys nextKeys more tail) :
      Trace s (r::rs) old new keys nextKeys (retained::more) (fee r retained work+2+tail)

@[expose] def missed (report : List Bool) := report.any (! ·)

theorem reached {s : Store FreshSetupEntryCm.Tape Cell} {r : List T}
    {old new keys nextKeys : List Cell} {report : List Bool} {work : ℕ}
    (trace : Trace s r old new keys nextKeys report work) (late failed : Bool) :
    (block late).Exec (state s (batch id r) [] keys old failed)
      (state s [] [] nextKeys new (failed || (late && missed report))) (work+1) := by
  induction trace generalizing failed with
  | done old keys =>
    simpa [block,missed,batch] using
      (Block.exit (lap late) (i:=inputPort) (m:=state s [] [] keys old failed) rfl)
  | @next r rs old mid new keys midKeys nextKeys retained more work tail pair following ih =>
    have start : state s (batch id (r::rs)) [] keys old failed inputPort ≠ [] := by
      change Packing.segment r++batch id rs≠[]
      simp [Packing.segment]
    have step := onetarget s late failed retained (batch id rs) old mid keys midKeys pair
    have rest := ih (failed || (late && !retained))
    have shape :
        ((failed || (late && !retained)) || (late && missed more)) =
          (failed || (late && missed (retained::more))) := by
      unfold missed
      cases failed <;> cases late <;> cases retained <;> simp
    rw [shape] at rest
    simpa only [block,batch,List.flatMap_cons,id_eq,Nat.add_assoc] using step.iter start rest

end NarrowBandCommitQueueCm

#print axioms NarrowBandCommitQueueCm.reached
