/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateDescendantTagsCm
public import BitTapePackQueueLap
public import Batteries.Tactic.OpenPrivate
import all BitTapePackQueueLap
public import PrivateRowChronologyCm
import all PrivateRowChronologyCm

public section

/-! Walk the chronological copy of the capped private ledger. The
resident context carries the row ordinal and first-band limits. -/
noncomputable section
namespace CappedPrivateDescendantWalkCm

open BitTape BitXCode BitYCost
open TreeIO (tape state width)
open BitTape.Packing (batch)
open BitTape.Packing.Queue (Reg place invoke callback)
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open BitDirectPrivateSlots (Trial primes)
open CappedPrivateDescendantSlotCm (Row)
open private transfer transferExec finish from PrivateRowChronologyCm

set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 2100000

variable {N : ℕ}

@[expose] def context (N lo hi : ℕ) (ctx : T) (i : ℕ) : T :=
  .pair (num N) (.pair (.pair (num i) ctx) (BandLowerDependenciesCm.bounds lo hi))

@[expose] def source (rows : List (Row N)) : List Cell := batch Row.archive rows

private def prepare : T :=
  let c := T.arg.fst
  ((c.fst.mk (c.snd.fst.mk T.arg.snd)).mk (.literal (.bit true))) |>.pair .nil

private theorem prepare_run (lo hi : ℕ) (ctx : T) (i : ℕ) (row : Row N) :
    Call prepare (.pair (context N lo hi ctx i) row.archive)
      (.pair (CappedPrivateDescendantSlotCm.input ctx i row) (.bit true)) 25 := by
  apply Call.body
  exact ((Within.arg.left.left.mk (Within.arg.left.right.left.mk Within.arg.right)).mk
    (Within.literal (y := T.bit true))).mono (show _ ≤ 25 by decide)

private def tagCode : T :=
  .pair (.app (.literal PrivateDescendantTagsCm.program) (T.arg.snd.snd.snd.mk T.arg.fst)) .nil

private def queryLink : Link Pair.Port Reg where
  toSlot | .x => some .ctx | .arg => some .tmp | .first => some .arg | .second => some .flag
  fromSlot | .ctx => some .x | .tmp => some .arg | .arg => some .first | .flag => some .second | _ => none
  forward := by
    intro i j h
    cases i <;> cases h
    all_goals rfl
  backward := by
    intro i j h
    cases i <;> cases h
    all_goals rfl

private def receive := Private.Move.turn Reg.arg Reg.tmp (by nofun)
private def tag := queryLink.subcall (Private.Query.block tagCode)
private def tags := receive.seq tag

private theorem tag_call (lo hi N i : ℕ) (ctx : T) (o : Outcome N Records) :
    Call tagCode (.pair (CappedPrivateDescendantSlotCm.output i o) (context N lo hi ctx i))
      (.pair (PrivateDescendantTagsCm.output lo hi i o) (.bit false)) (PrivateDescendantTagsCm.cost lo hi o + 20) := by
  apply Call.body
  let e := TreeIO.frame tagCode.left
    (.pair (CappedPrivateDescendantSlotCm.output i o) (context N lo hi ctx i)) .nil
  have x : Within T.arg e (.pair (CappedPrivateDescendantSlotCm.output i o) (context N lo hi ctx i)) 2 := .arg
  exact ((PrivateDescendantTagsCm.counted lo hi i o).run Within.literal
    (x.right.right.right.mk x.left)).mono (by omega)

private def tagPrice (lo hi N i : ℕ) (ctx : T) (o : Outcome N Records) :=
  width (CappedPrivateDescendantSlotCm.output i o) + 1 + 1 +
    Private.Query.fee tagCode (context N lo hi ctx i) (CappedPrivateDescendantSlotCm.output i o)
      (PrivateDescendantTagsCm.output lo hi i o) false (PrivateDescendantTagsCm.cost lo hi o + 20)

private theorem tags_run (lo hi : ℕ) (ctx : T) (i : ℕ) (o : Outcome N Records)
    (pending ledger : List Cell) :
    tags.Exec (invoke (context N lo hi ctx i) pending ledger (CappedPrivateDescendantSlotCm.output i o) false)
      (invoke (context N lo hi ctx i) pending ledger (PrivateDescendantTagsCm.output lo hi i o) false)
      (tagPrice lo hi N i ctx o) := by
  let c := context N lo hi ctx i
  let y := CappedPrivateDescendantSlotCm.output i o
  let m := invoke c pending ledger y false
  let s := BitTape.Packing.Queue.mem pending (tape c) [] ledger [] [] (tape y).reverse
  have move : receive.Exec m s ((tape y).length + 1) :=
    Private.Move.turn_exec _ _ (by nofun) rfl rfl rfl (by
      change (tape y).reverse = (tape y).reverse ++ []
      rw [List.append_nil]) (by
      intro j a b; cases j <;> first | rfl | exact (a rfl).elim | exact (b rfl).elim)
  have printed := queryLink.subrun (Private.Query.exec (tag_call lo hi N i ctx o)) (m := s)
    (s := invoke c pending ledger (PrivateDescendantTagsCm.output lo hi i o) false)
    (by intro j; cases j <;> rfl) (by intro j; cases j <;> rfl) (by intro j h; cases j <;> first | rfl | cases h)
  rw [TreeIO.tape_len] at move
  exact move.seq printed

private def writeLink : Link Bool Reg where
  toSlot | false => some .arg | true => some .rev
  fromSlot | .arg => some false | .rev => some true | _ => none
  forward := by
    intro i j h
    cases i <;> cases h
    all_goals rfl
  backward := by
    intro i j h
    cases i <;> cases h
    all_goals rfl

private def write := writeLink.subcall (transfer (some .last))

private theorem write_run (ctx data : T) (pending ledger : List Cell) :
    write.Exec (invoke ctx pending ledger data false)
      (place ctx pending ((BitTape.Packing.segment data).reverse ++ ledger)) (width data + 1) := by
  have go := transferExec (some .last) (tape data) ledger
  have same : finish (some .last) ((tape data).reverse ++ ledger) = (BitTape.Packing.segment data).reverse ++ ledger := by
    rw [BitTape.Packing.segment, List.reverse_append, List.reverse_singleton]
    rfl
  rw [same, TreeIO.tape_len] at go
  exact writeLink.subrun go (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
    intro j h; cases j <;> first | rfl | cases h)

private def contextLink : Link Pair.Port Reg where
  toSlot | .x => some .ctx | .arg => some .digits | .first => some .tmp | .second => some .flag
  fromSlot | .ctx => some .x | .digits => some .arg | .tmp => some .first | .flag => some .second | _ => none
  forward := by
    intro i j h
    cases i <;> cases h
    all_goals rfl
  backward := by
    intro i j h
    cases i <;> cases h
    all_goals rfl

private def arm := Order.Control.one (fun (_ : View Reg Cell) i => if i = .flag then .push (.bit true) else .stay)

private def tick : T :=
  let sub := T.arg.snd
  let pair := sub.fst
  let id := T.app succCode pair.fst
  .pair ((T.arg.fst.mk ((id.mk pair.snd).mk sub.snd)).mk (.literal (.bit false))) .nil

private def advance := arm.seq (contextLink.subcall (TreeIO.body tick))

private def tickPrice (lo hi N i : ℕ) (ctx : T) :=
  1 + 1 + TreeIO.bill tick (context N lo hi ctx i) (context N lo hi ctx (i+1)) false (15*i.size+40)

private theorem advance_run (lo hi N i : ℕ) (ctx : T) (pending ledger : List Cell) :
    advance.Exec (place (context N lo hi ctx i) pending ledger) (place (context N lo hi ctx (i+1)) pending ledger)
      (tickPrice lo hi N i ctx) := by
  let c := context N lo hi ctx i
  let after := context N lo hi ctx (i+1)
  let m := place c pending ledger
  let s := BitTape.Packing.Queue.mem pending (tape c) [] ledger [.bit true] [] []
  have active : arm.Exec m s 1 := by
    apply Order.Control.exec
    intro j; cases j <;> rfl
  have counted : Call tick c (.pair after (.bit false)) (15*i.size+40) := by
    apply Call.body
    have x : Within T.arg (TreeIO.frame tick.left c .nil) c 2 := .arg
    have moved := BitYPre.succ_apply x.right.left.left
    exact ((x.left.mk ((moved.mk x.right.left.right).mk x.right.right)).mk Within.literal).mono (by omega)
  have paid := contextLink.subrun (TreeIO.one counted) (m := s) (s := place after pending ledger)
    (by intro j; cases j <;> rfl) (by intro j; cases j <;> rfl) (by intro j h; cases j <;> first | rfl | cases h)
  exact active.seq paid

def lap (P : Draw.Block Pair.Port) (field : T) :=
  (((((BitTape.Packing.Queue.Read.block.draw.seq (callback.subcall (TreeIO.body prepare)).draw).seq
    (callback.drawSub (CappedPrivateDescendantSlotCm.block P field))).seq tags.draw).seq write.draw).seq advance.draw)

def block (P : Draw.Block Pair.Port) (field : T) := (lap P field).again Reg.src

@[expose] def receipt (lo hi i Q r : ℕ) (row : Row N) (o : Outcome N Records) : T :=
  PrivateDescendantTagsCm.output lo hi i (CappedPrivateDescendantSlotCm.result Q r row o)

def lapPrice (field ctx : T) (lo hi i Q r C W : ℕ) (row : Row N) (o : Outcome N Records) :=
  let c := context N lo hi ctx i
  let target := CappedPrivateDescendantSlotCm.result Q r row o
  let printed := receipt lo hi i Q r row o
  (2 * width row.archive + 2 * width c + 4) + 1 +
    TreeIO.bill prepare (.pair c row.archive) (CappedPrivateDescendantSlotCm.input ctx i row) true 25 + 1 +
    CappedPrivateDescendantSlotCm.price ctx field Q r C W i row o + 1 +
    tagPrice lo hi N i ctx target + 1 + (width printed + 1) + 1 + tickPrice lo hi N i ctx

theorem lap_run {P : Draw.Block Pair.Port} {src : Trial N}
    (field ctx : T) (lo hi i Q r C W : ℕ) (row : Row N) (rest : List (Row N)) (ledger : List Cell)
    (pos : 0 < N) (fits : row.original.endpoint.a ≤ N)
    (fieldRead : Call field ctx (.pair (num Q) (num r)) C) (serve : Private.Entry.Served P ctx N W src)
    {coins tail : List Bool} {o : Outcome N Records}
    (reached : primes src row.factors coins = some (o, tail)) :
    ∃ used, coins = used ++ tail ∧
      (lap P field).Exec (place (context N lo hi ctx i) (source (row :: rest)) ledger)
        (place (context N lo hi ctx (i+1)) (source rest) ((BitTape.Packing.segment (receipt lo hi i Q r row o)).reverse ++ ledger))
        used (lapPrice field ctx lo hi i Q r C W row o) := by
  let c := context N lo hi ctx i
  let todo := source rest
  let request := CappedPrivateDescendantSlotCm.input ctx i row
  let target := CappedPrivateDescendantSlotCm.result Q r row o
  let printed := receipt lo hi i Q r row o
  let nextLedger := (BitTape.Packing.segment printed).reverse ++ ledger
  have read := BitTape.Packing.Queue.Read.exec c row.archive todo ledger
  have formatted := callback.subrun (TreeIO.one (prepare_run lo hi ctx i row))
    (m := invoke c todo ledger (.pair c row.archive) true) (s := invoke c todo ledger request true)
    (by intro j; cases j <;> rfl) (by intro j; cases j <;> rfl) (by intro j h; cases j <;> first | rfl | cases h)
  obtain ⟨used, suffix, called⟩ := CappedPrivateDescendantSlotCm.run
    field ctx Q r C W i row pos fits fieldRead serve reached
  have called := callback.drawRun called (m := invoke c todo ledger request true)
    (s := invoke c todo ledger (CappedPrivateDescendantSlotCm.output i target) false)
    (by intro j; cases j <;> rfl) (by intro j; cases j <;> rfl) (by intro j h; cases j <;> first | rfl | cases h)
  have tagged := tags_run lo hi ctx i target todo ledger
  have written := write_run c printed todo ledger
  have advanced := advance_run lo hi N i ctx todo nextLedger
  refine ⟨used, suffix, ?_⟩
  simpa only [lap, lapPrice, List.nil_append, List.append_nil, source, batch, List.flatMap_cons,
    c, todo, target, printed, nextLedger] using
    (((((read.draw.seq formatted.draw).seq called).seq tagged.draw).seq written.draw).seq advanced.draw)

inductive Trace (field ctx : T) (lo hi Q r C W : ℕ) (src : Trial N) :
    ℕ → List (Row N) → List T → List Bool → List Bool → ℕ → Prop
  | done (i : ℕ) (tail : List Bool) : Trace field ctx lo hi Q r C W src i [] [] tail tail 0
  | next {i : ℕ} {row : Row N} {rest : List (Row N)} {receipts : List T}
      {coins middle tail : List Bool} {o : Outcome N Records} {later : ℕ}
      (fits : row.original.endpoint.a ≤ N)
      (reached : primes src row.factors coins = some (o, middle))
      (next : Trace field ctx lo hi Q r C W src (i+1) rest receipts middle tail later) :
      Trace field ctx lo hi Q r C W src i (row :: rest) (receipt lo hi i Q r row o :: receipts)
        coins tail (lapPrice field ctx lo hi i Q r C W row o + 2 + later)

/-- Execute the exact row trace in capped-ledger order. Each record
and each associated list of band tags keeps the original ordinal. -/
theorem run {P : Draw.Block Pair.Port} {src : Trial N} (field ctx : T) (lo hi Q r C W : ℕ)
    (pos : 0 < N) (fieldRead : Call field ctx (.pair (num Q) (num r)) C)
    (serve : Private.Entry.Served P ctx N W src)
    {i : ℕ} {rows : List (Row N)} {receipts : List T} {coins tail : List Bool} {work : ℕ}
    (trace : Trace field ctx lo hi Q r C W src i rows receipts coins tail work) (ledger : List Cell) :
    ∃ used, coins = used ++ tail ∧
      (block P field).Exec (place (context N lo hi ctx i) (source rows) ledger)
        (place (context N lo hi ctx (i+rows.length)) [] ((batch id receipts).reverse ++ ledger))
        used (work + 1) := by
  suffices h : ∀ ledger, ∃ used, coins = used ++ tail ∧
      (lap P field).Travel Reg.src (place (context N lo hi ctx i) (source rows) ledger)
        (place (context N lo hi ctx (i+rows.length)) [] ((batch id receipts).reverse ++ ledger)) used work by
    obtain ⟨used, suffix, ran⟩ := h ledger
    exact ⟨used, suffix, ran.exit rfl⟩
  induction trace with
  | done i tail =>
    intro ledger
    exact ⟨[], rfl, Draw.Runs.refl _ _⟩
  | @next i row rest receipts coins middle tail o later fits hit trace ih =>
    intro ledger
    obtain ⟨used, suffix, first⟩ := lap_run field ctx lo hi i Q r C W row rest ledger pos fits fieldRead serve hit
    obtain ⟨after, keep, later⟩ := ih ((BitTape.Packing.segment (receipt lo hi i Q r row o)).reverse ++ ledger)
    have active : (place (context N lo hi ctx i) (source (row :: rest)) ledger) Reg.src ≠ [] := by
      change source (row :: rest) ≠ []
      simp [source, batch, BitTape.Packing.segment]
    have joined := (first.travel (i := Reg.src) active).trans later
    refine ⟨used ++ after, by rw [suffix, keep, List.append_assoc], ?_⟩
    simpa only [source, batch, List.flatMap_cons, List.reverse_append, List.append_assoc, List.length_cons,
      id_eq, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using joined

end CappedPrivateDescendantWalkCm

#print axioms CappedPrivateDescendantWalkCm.run
