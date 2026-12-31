module

public import RelaxedLedgerCm
public import BitTapePackQueueRead
public import BitTapeDFSLoop
public import BitTapeOrderControl
import all BitTapePackQueueRead
import all BitTapeDFSLoop
import all BitTapeOrderControl

public section

/-! Read framed terminal prime requests, mount the fixed resident field
for each request, and stop on the first failure or proper divisor. -/
noncomputable section
namespace RelaxedTerminalQueueCm

open BitTape
open BitTape.Packing.Queue (Reg)
open BitTape.Private.Source (outTree)
open BitXCode (T num)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open SmallFactorStreamedTrials (Input ret)
open TerminalLedgerCm (address finalSource resultTapes)
open RelaxedDispatchCm (Mount)
open RelaxedDispatchCm.Mount (Ready)
open LateInternalGatePrices (genus)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2100000

variable {N W : ℕ} {c : Mount N}

inductive Extra where
  | pending | resident | more
  deriving DecidableEq

@[expose] instance : Fintype Extra :=
  ⟨{.pending, .resident, .more}, by intro i; cases i <;> simp⟩

abbrev Port := TerminalLedgerCm.Port ⊕ Extra

@[expose] def label (p : ℕ) : T := .pair (num p) .nil

@[expose] def context (c : Mount N) : T :=
  .pair .nil (c.field.data (c.field.S.first :: c.field.S.tail))

@[expose] def records (w : ℕ) (ps : List ℕ) : List Cell :=
  ps.flatMap fun p => BitTape.Packing.segment (label p) ++ address w p ++ [.last]

private def mark (ps : List ℕ) : List Cell := if ps.isEmpty then [] else [.mark]

@[expose] def store (localTape : Store TerminalLedgerCm.Port Cell) (pending resident more : List Cell) :
    Store Port Cell
  | .inl i => localTape i
  | .inr .pending => pending
  | .inr .resident => resident
  | .inr .more => more

def input (c : Mount N) (w : ℕ) (ps : List ℕ) (ledger : List Cell) : Store Port Cell :=
  store (TerminalLedgerCm.store (fun _ => []) [] ledger)
    (records w ps) (TreeIO.tape (context c)) (mark ps)

private def readLink : Link Reg Port where
  toSlot
    | .src => some (.inr .pending)
    | .ctx => some (.inr .resident)
    | .flag => some (.inl (.inl .second))
    | .arg => some (.inl (.inl .x))
    | _ => none
  fromSlot
    | .inr .pending => some .src
    | .inr .resident => some .ctx
    | .inl (.inl .second) => some .flag
    | .inl (.inl .x) => some .arg
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((i | b) | e) j h
    · cases i <;> cases h <;> rfl
    · cases h
    · cases e <;> cases h <;> rfl

namespace Header

inductive Tape where
  | pending | address | reverse
  deriving DecidableEq

@[expose] instance : Fintype Tape :=
  ⟨{.pending, .address, .reverse}, by intro i; cases i <;> simp⟩

inductive Phase where
  | take | back | done
  deriving DecidableEq

@[expose] instance : Fintype Phase :=
  ⟨{.take, .back, .done}, by intro i; cases i <;> simp⟩

@[expose] def bank {A : Type} (pending address rev : A) : Tape → A
  | .pending => pending
  | .address => address
  | .reverse => rev

@[expose] def rule : Rule Tape Cell Phase
  | .take, v => match v .pending with
    | some .last => (.back, bank .pop .stay .stay)
    | some x => (.take, bank .pop .stay (.push x))
    | none => (.back, fun _ => .stay)
  | .back, v => match v .reverse with
    | some x => (.back, bank .stay (.push x) .pop)
    | none => (.done, fun _ => .stay)
  | .done, _ => (.done, fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

theorem take (a pending rev : List Cell) (clean : Cell.last ∉ a) :
    Runs rule .take (bank (a ++ .last :: pending) [] rev) .back
      (bank pending [] (a.reverse ++ rev)) (a.length + 1) := by
  induction a generalizing rev with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons x a ih =>
    have unequal : x ≠ .last := fun e => clean (e ▸ List.mem_cons_self)
    have good : Cell.last ∉ a := fun mem => clean (List.mem_cons_of_mem _ mem)
    have tick : Runs rule .take (bank (x :: (a ++ .last :: pending)) [] rev) .take
        (bank (a ++ .last :: pending) [] (x :: rev)) 1 := by
      cases x
      case last => exact (unequal rfl).elim
      all_goals exact Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm] using
      tick.trans (ih (x :: rev) good)

theorem back (pending a rev : List Cell) :
    Runs rule .back (bank pending a rev) .done
      (bank pending (rev.reverse ++ a) []) (rev.length + 1) := by
  induction rev generalizing a with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons x rev ih =>
    have tick : Runs rule .back (bank pending a (x :: rev)) .back
        (bank pending (x :: a) rev) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm] using
      tick.trans (ih (x :: a))

@[expose] def link : Link Tape Port where
  toSlot
    | .pending => some (.inr .pending)
    | .address => some (.inl (.inr false))
    | .reverse => none
  fromSlot
    | .inr .pending => some .pending
    | .inl (.inr false) => some .address
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((i | b) | e) j h
    · cases h
    · cases b <;> cases h
      rfl
    · cases e <;> cases h
      rfl

def block : Block Port := link.call rule .take .done stopped

theorem run (a pending resident more : List Cell) (clean : Cell.last ∉ a)
    (pair : Store Pair.Port Cell) (ledger : List Cell) :
    block.Exec (store (TerminalLedgerCm.store pair [] ledger) (a ++ .last :: pending) resident more)
      (store (TerminalLedgerCm.store pair a ledger) pending resident more) (2 * a.length + 2) := by
  have first := take a pending [] clean
  have second := back pending [] a.reverse
  rw [List.append_nil] at first
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at second
  apply link.invoke stopped ((first.trans second).mono (show _ ≤ 2 * a.length + 2 by omega))
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro ((i | b) | e) h
    · rfl
    · cases b <;> first | rfl | cases h
    · cases e <;> first | rfl | cases h

end Header

private def relationLink : Link TerminalLedgerCm.Port Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (i | e) j h
    · cases h
      rfl
    · cases h

private def stepControl (v : View Port Cell) : Port → Cmd Cell
  | .inr .more =>
    if (v (.inl (.inl .x))).isNone && (v (.inr .pending)).isSome then .stay else .pop
  | _ => .stay

private def control : Block Port := Order.Control.one stepControl

private def load : Block Port :=
  (readLink.subcall BitTape.Packing.Queue.Read.block).seq Header.block

def lap : Draw.Block Port :=
  (load.draw.seq (relationLink.drawSub RelaxedLedgerCm.block)).seq control.draw

def block : Draw.Block Port := lap.again (.inr .more)

private theorem addressClean (w p : ℕ) : Cell.last ∉ address w p := by
  simp [address, BitTape.bits]

private theorem lengthAddress (w p : ℕ) : (address w p).length = w + 2 := by
  simp [address, BitTape.bits, low]

private theorem recordsEmpty (w : ℕ) (ps : List ℕ) : (records w ps).isEmpty = ps.isEmpty := by
  cases ps <;> simp [records, BitTape.Packing.segment]

private def loaded (c : Mount N) (w p : ℕ) (ps : List ℕ) (ledger : List Cell) : Store Port Cell :=
  store (TerminalLedgerCm.store (TreeIO.state (c.field.root p) true) (address w p) ledger)
    (records w ps) (TreeIO.tape (context c)) [.mark]

@[expose] def loadPrice (c : Mount N) (w p : ℕ) : ℕ :=
  2 * TreeIO.width (label p) + 2 * TreeIO.width (context c) + 4 + 1 + (2 * (w + 2) + 2)

private theorem load_run (c : Mount N) (w p : ℕ) (ps : List ℕ) (ledger : List Cell) :
    load.Exec (input c w (p :: ps) ledger) (loaded c w p ps ledger) (loadPrice c w p) := by
  let rest := address w p ++ .last :: records w ps
  let middle := store (TerminalLedgerCm.store (TreeIO.state (c.field.root p) true) [] ledger)
    rest (TreeIO.tape (context c)) [.mark]
  have read := readLink.subrun (BitTape.Packing.Queue.Read.exec (context c) (label p) rest [])
    (m := input c w (p :: ps) ledger) (s := middle)
    (by
      intro i
      cases i <;> simp [input, store, records, rest, readLink, Link.get,
        BitTape.Packing.Queue.place, BitTape.Packing.Queue.mem, TerminalLedgerCm.store, List.append_assoc])
    (by intro i; cases i <;> rfl)
    (by
      rintro ((i | b) | e) h
      · cases i <;> first | rfl | cases h
      · cases b <;> rfl
      · cases e <;> first | rfl | cases h)
  have header := Header.run (address w p) (records w ps) (TreeIO.tape (context c)) [.mark]
    (addressClean w p) (TreeIO.state (c.field.root p) true) ledger
  rw [lengthAddress] at header
  exact read.seq header

def after (c : Mount N) (w p : ℕ) (ps : List ℕ) (ledger : List Cell) (o : Outcome N Word) :
    Store Port Cell :=
  let reply := resultTapes w p o ledger
  let localTape := TerminalLedgerCm.store (finalSource w p o ledger) reply.2.1 reply.2.2
  store localTape (records w ps) (TreeIO.tape (context c))
    (if reply.1.isEmpty then mark ps else [])

private theorem control_run (c : Mount N) (w p : ℕ) (ps : List ℕ) (ledger : List Cell)
    (o : Outcome N Word) :
    let reply := resultTapes w p o ledger
    let localTape := TerminalLedgerCm.store (finalSource w p o ledger) reply.2.1 reply.2.2
    control.Exec (store localTape (records w ps) (TreeIO.tape (context c)) [.mark])
      (after c w p ps ledger o) 1 := by
  intro reply localTape
  apply Order.Control.exec
  rintro (i | e)
  · rfl
  · cases e
    · rfl
    · rfl
    · change (if reply.1.head?.isNone && (records w ps).head?.isSome then Cmd.stay else Cmd.pop).act
          [.mark] = if reply.1.isEmpty then mark ps else []
      cases reply.1 <;> cases ps <;> simp [mark, records, BitTape.Packing.segment, Cmd.act]

@[expose] def lapPrice (c : Mount N) (W algCost w p : ℕ) : ℕ :=
  loadPrice c w p + 1 + RelaxedLedgerCm.price c W algCost w + 1 + 1

theorem lap_run (ready : Ready c W) (algCost : ℕ)
    (reportBound : ∀ R, c.field.Active R → RelaxedDescentCm.reportUnit c W * genus R.child ≤ algCost)
    (w p : ℕ) (primeSize : p.size ≤ W) (ps : List ℕ) (ledger : List Cell)
    {bits tail : List Bool} {o : Outcome N Word} (hit : c.top p bits = some (o, tail)) :
    ∃ used, bits = used ++ tail ∧
      lap.Exec (input c w (p :: ps) ledger) (after c w p ps ledger o) used
        (lapPrice c W algCost w p) := by
  obtain ⟨used, split, node⟩ := RelaxedLedgerCm.run ready algCost reportBound w p primeSize ledger hit
  let reply := resultTapes w p o ledger
  let localTape := TerminalLedgerCm.store (finalSource w p o ledger) reply.2.1 reply.2.2
  let middle := store localTape (records w ps) (TreeIO.tape (context c)) [.mark]
  have search := relationLink.drawRun node (m := loaded c w p ps ledger) (s := middle)
    (by intro i; rfl) (by intro i; rfl)
    (by
      rintro (i | e) h
      · cases h
      · cases e <;> rfl)
  have result := (((load_run c w p ps ledger).draw.seq search).seq
    (control_run c w p ps ledger o).draw)
  rw [List.nil_append, List.append_nil] at result
  exact ⟨used, split, result⟩

inductive Result (N : ℕ) where
  | done (ledger : List Cell)
  | halted (prime : ℕ) (pending : List ℕ) (reply : Outcome N Word) (ledger : List Cell)

@[expose] def committed (w p : ℕ) (word : Word) (ledger : List Cell) : List Cell :=
  MaterializedLedgerDecode.frame w [(p, TreeIO.tape (BitTape.Private.Log.wordTree word))] ++ ledger

@[expose] def collect (c : Mount N) (w : ℕ) : List ℕ → List Cell → Input (Result N)
  | [], ledger => ret (.done ledger)
  | p :: ps, ledger => fun coins =>
      match c.top p coins with
      | none => none
      | some (.row word, tail) => collect c w ps (committed w p word ledger) tail
      | some (reply, tail) => some (.halted p ps reply ledger, tail)

def final (c : Mount N) (w : ℕ) : Result N → Store Port Cell
  | .done ledger => input c w [] ledger
  | .halted p ps reply ledger => after c w p ps ledger reply

private theorem after_row (c : Mount N) (w p : ℕ) (ps : List ℕ) (ledger : List Cell) (word : Word) :
    after c w p ps ledger (.row word) = input c w ps (committed w p word ledger) := by
  funext i
  rcases i with (i | e)
  · rcases i with (i | b)
    · cases i <;> rfl
    · cases b <;> rfl
  · cases e <;> rfl

@[expose] def price (c : Mount N) (W algCost w : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => lapPrice c W algCost w p + 2 + price c W algCost w ps

private theorem travel (ready : Ready c W) (algCost : ℕ)
    (reports : ∀ R, c.field.Active R → RelaxedDescentCm.reportUnit c W * genus R.child ≤ algCost)
    (w : ℕ) (ps : List ℕ) (primeSize : ∀ p ∈ ps, p.size ≤ W)
    (ledger : List Cell) {coins tail : List Bool} {o : Result N}
    (hit : collect c w ps ledger coins = some (o, tail)) :
    ∃ used, coins = used ++ tail ∧
      lap.Travel (.inr .more) (input c w ps ledger) (final c w o) used (price c W algCost w ps) ∧
      final c w o (.inr .more) = [] := by
  induction ps generalizing ledger coins tail o with
  | nil =>
    have last : some (Result.done ledger, coins) = some (o, tail) := hit
    cases last
    exact ⟨[], rfl, Draw.Runs.refl _ _, rfl⟩
  | cons p ps ih =>
    cases first : c.top p coins with
    | none => simp [collect, first] at hit
    | some answer =>
      obtain ⟨reply, rest⟩ := answer
      obtain ⟨used, consumed, step⟩ := lap_run ready algCost reports w p
        (primeSize p List.mem_cons_self) ps ledger first
      have lapStep := step.travel (i := .inr .more) (show input c w (p :: ps) ledger (.inr .more) ≠ [] from
        by change [Cell.mark] ≠ []; simp)
      cases reply with
      | failed =>
        have same : some (Result.halted p ps .failed ledger, rest) = some (o, tail) := by
          simpa only [collect, first] using hit
        cases same
        exact ⟨used, consumed, lapStep.mono (by simp [price]), rfl⟩
      | factor d proper =>
        have same : some (Result.halted p ps (.factor d proper) ledger, rest) = some (o, tail) := by
          simpa only [collect, first] using hit
        cases same
        exact ⟨used, consumed, lapStep.mono (by simp [price]), rfl⟩
      | row word =>
        have nextHit : collect c w ps (committed w p word ledger) rest = some (o, tail) := by
          simpa only [collect, first] using hit
        obtain ⟨usedRest, consumedRest, remaining, stop⟩ := ih
          (fun q mem => primeSize q (List.mem_cons_of_mem _ mem)) (committed w p word ledger) nextHit
        rw [after_row] at lapStep
        refine ⟨used ++ usedRest, ?_, lapStep.trans remaining, stop⟩
        rw [consumed, consumedRest, List.append_assoc]

/-- The physical queue processes each supplied terminal request until the
first failed search or early divisor. Its tape and coin suffixes agree with
the reached reader, including when the request list is empty. -/
theorem run (ready : Ready c W) (algCost : ℕ)
    (reports : ∀ R, c.field.Active R → RelaxedDescentCm.reportUnit c W * genus R.child ≤ algCost)
    (w : ℕ) (ps : List ℕ) (primeSize : ∀ p ∈ ps, p.size ≤ W)
    (ledger : List Cell) {coins tail : List Bool} {o : Result N}
    (hit : collect c w ps ledger coins = some (o, tail)) :
    ∃ used, coins = used ++ tail ∧
      block.Exec (input c w ps ledger) (final c w o) used (price c W algCost w ps + 1) := by
  obtain ⟨used, eq, loop, stop⟩ := travel ready algCost reports w ps primeSize ledger hit
  exact ⟨used, eq, loop.exit stop⟩

end RelaxedTerminalQueueCm

#print axioms RelaxedTerminalQueueCm.lap_run

#print axioms RelaxedTerminalQueueCm.run
