/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExpandedSignedLedgerAppendCm
public import BitTapePackQueueLap
public import Batteries.Tactic.OpenPrivate
import all BitTapePackQueueLap
public import PrivateRowChronologyCm
import all PrivateRowChronologyCm

public section

/-! Traverse actual framed rows on tape. A reached row callback writes
its opaque expanded frame, which the walk appends in chronology. -/
noncomputable section
namespace ExpandedFrameWalkCm

open BitTape BitXCode BitTape.Packing
open BitTape.Packing.Queue (Reg place invoke callback)
open TreeIO (tape width state)
open ExpandedLedgerSurveyCm (Record frame)
open ExpandedSignedLedgerAppendCm (stream)
open private transfer transferExec finish from PrivateRowChronologyCm

set_option maxRecDepth 30000
set_option maxHeartbeats 3600000

variable {Work : Type} [Fintype Work]

abbrev Port (Work : Type) := Reg ⊕ Work

@[expose] def bank (queue : Store Reg Cell) (work : Store Work Cell) : Store (Port Work) Cell :=
  Sum.elim queue work

private def queueLink : Link Reg (Port Work) where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def callLink : Link (Pair.Port ⊕ Work) (Port Work) where
  toSlot
    | .inl i => (callback.toSlot i).map Sum.inl
    | .inr i => some (.inr i)
  fromSlot
    | .inl i => (callback.fromSlot i).map Sum.inl
    | .inr i => some (.inr i)
  forward := by
    rintro (i|i) j h
    · cases e : callback.toSlot i with
      | none => simp [e] at h
      | some q => simp only [e, Option.map_some, Option.some.injEq] at h; subst j
                  simp only [callback.forward i q e, Option.map_some]
    · cases h; rfl
  backward := by
    rintro (j|j) i h
    · cases e : callback.fromSlot j with
      | none => simp [e] at h
      | some q => simp only [e, Option.map_some, Option.some.injEq] at h; subst i
                  simp only [callback.backward j q e, Option.map_some]
    · cases h; rfl

private def writeLink : Link Bool Reg where
  toSlot | false => some .arg | true => some .rev
  fromSlot | .arg => some false | .rev => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

@[expose] def callState (pair : Store Pair.Port Cell) (work : Store Work Cell) : Store (Pair.Port ⊕ Work) Cell :=
  Sum.elim pair work

private def append := writeLink.subcall (transfer (some .last))

def lap (P : Block (Pair.Port ⊕ Work)) :=
  ((queueLink.subcall BitTape.Packing.Queue.Read.block).seq (callLink.subcall P)).seq (queueLink.subcall append)

def block (P : Block (Pair.Port ⊕ Work)) := (lap P).loop (.inl .src)

@[expose] def fee (ctx msg : T) (r : Record) (paid : ℕ) :=
  (2*width msg+2*width ctx+4) + 1 + paid + 1 + (width (frame r)+1)

theorem one (P : Block (Pair.Port ⊕ Work)) (ctx msg : T) (pending ledger : List Cell)
    (before after : Store Work Cell) (r : Record) {paid : ℕ}
    (built : P.Exec (callState (state (.pair ctx msg) true) before)
      (callState (state (frame r) false) after) paid) :
    (lap P).Exec (bank (place ctx (Packing.segment msg++pending) ledger) before)
      (bank (place ctx pending ((Packing.segment (frame r)).reverse++ledger)) after) (fee ctx msg r paid) := by
  let out := (Packing.segment (frame r)).reverse++ledger
  have a := queueLink.subrun (BitTape.Packing.Queue.Read.exec ctx msg pending ledger)
    (m:=bank (place ctx (Packing.segment msg++pending) ledger) before)
    (s:=bank (invoke ctx pending ledger (.pair ctx msg) true) before)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h; cases h; rfl)
  have b := callLink.subrun built
    (m:=bank (invoke ctx pending ledger (.pair ctx msg) true) before)
    (s:=bank (invoke ctx pending ledger (frame r) false) after)
    (by rintro (i|p); cases i <;> rfl; rfl) (by rintro (i|p); cases i <;> rfl; rfl)
    (by
      rintro (i|p) h
      · cases i <;> first | rfl | cases h
      · cases h)
  have transfer := transferExec (some .last) (tape (frame r)) ledger
  have eq : finish (some .last) ((tape (frame r)).reverse++ledger) = out := by
    simp only [out,finish,Option.elim,Packing.segment,List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append]
  rw [eq,TreeIO.tape_len] at transfer
  have localWrite := writeLink.subrun transfer (m:=invoke ctx pending ledger (frame r) false) (s:=place ctx pending out)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have c := queueLink.subrun localWrite (m:=bank (invoke ctx pending ledger (frame r) false) after)
    (s:=bank (place ctx pending out) after)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h; cases h; rfl)
  exact (a.seq b).seq c

inductive Trace (P : Block (Pair.Port ⊕ Work)) (ctx : T) :
    List T → List Record → Store Work Cell → Store Work Cell → ℕ → Prop
  | done (w : Store Work Cell) : Trace P ctx [] [] w w 0
  | next {msg pending r grown before mid final cost later}
      (built : P.Exec (callState (state (.pair ctx msg) true) before)
        (callState (state (frame r) false) mid) cost)
      (rest : Trace P ctx pending grown mid final later) :
      Trace P ctx (msg::pending) (r::grown) before final (fee ctx msg r cost+2+later)

theorem reached {P : Block (Pair.Port ⊕ Work)} {ctx pending grown before final work}
    (trace : Trace P ctx pending grown before final work) (ledger : List Cell) :
    (block P).Exec (bank (place ctx (batch id pending) ledger) before)
      (bank (place ctx [] ((stream grown).reverse++ledger)) final) (work+1) := by
  induction trace generalizing ledger with
  | done w => exact Block.exit (lap P) rfl
  | @next msg pending r grown before mid final cost later built rest ih =>
    have a := one P ctx msg (batch id pending) ledger before mid r built
    have b := ih ((Packing.segment (frame r)).reverse++ledger)
    have live : bank (place ctx (Packing.segment msg++batch id pending) ledger) before (.inl .src)≠[] := by
      simp [bank,place,BitTape.Packing.Queue.mem,Packing.segment]
    simpa only [block,batch,stream,List.flatMap_cons,id_eq,List.reverse_append,List.append_assoc,Nat.add_assoc]
      using a.iter live b

end ExpandedFrameWalkCm

#print axioms ExpandedFrameWalkCm.reached
