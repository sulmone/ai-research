module

public import TerminalKeyFramesCm
public import Batteries.Tactic.OpenPrivate
public import RelaxedTerminalQueueCm
import all RelaxedTerminalQueueCm

public section

/-! Physically hand the final routed band request stream and resident
ledger to the separate-cutoff terminal queue. -/
noncomputable section
namespace TerminalRequestsCm

open BitTape
open RelaxedDispatchCm (Mount)
open RelaxedDispatchCm.Mount (Ready)
open RelaxedTerminalQueueCm (Port records collect final context)
open LateInternalGatePrices (genus)
open private RelaxedTerminalQueueCm.mark from RelaxedTerminalQueueCm

set_option autoImplicit false
set_option maxRecDepth 24000

variable {N W : ℕ} {c : Mount N}

abbrev Tape := Option Port

@[expose] def store (source : List Cell) (q : Store Port Cell) : Store Tape Cell
  | none => source
  | some i => q i

private def pending : Port := .inr .pending
private def more : Port := .inr .more

private def prepareLink : Link Packing.Once.Port Tape where
  toSlot | .x => some (some pending) | .out => some none
  fromSlot
    | none => some .out
    | some (.inr .pending) => some .x
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_ | (i | e)) j h
    · cases h
      rfl
    · cases h
    · cases e <;> cases h
      rfl

private def queueLink : Link Port Tape where
  toSlot i := some (some i)
  fromSlot := id
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (_ | i) j h
    · cases h
    · cases h
      rfl

private def waitForQueue (flags : List Cell) (q : Store Port Cell) : Store Port Cell
  | .inr .more => flags
  | i => q i

@[expose] def input (c : Mount N) (requests : List (List ℕ)) (ledger : List Cell) : Store Tape Cell :=
  let w := AnchorBandBody.codeWidth requests
  store (Packing.Emit.stream w requests 0)
    (RelaxedTerminalQueueCm.store (TerminalLedgerCm.store (fun _ => []) [] ledger)
      (Rank.zeros w) (TreeIO.tape (context c)) [])

private def awaiting (c : Mount N) (w : ℕ) (primes : List ℕ) (ledger : List Cell) : Store Tape Cell :=
  store [] (waitForQueue [] (RelaxedTerminalQueueCm.input c w primes ledger))

private def initAction (v : View Tape Cell) : Tape → Cmd Cell
  | some (.inr .more) => if (v (some pending)).isSome then .push .mark else .stay
  | _ => .stay

private def initializeBlock : Block Tape := Order.Control.one initAction

private theorem initialize_run (c : Mount N) (w : ℕ) (primes : List ℕ) (ledger : List Cell) :
    initializeBlock.Exec (awaiting c w primes ledger)
      (store [] (RelaxedTerminalQueueCm.input c w primes ledger)) 1 := by
  apply Order.Control.exec
  rintro (_ | (i | e))
  · rfl
  · rfl
  · cases e
    · rfl
    · rfl
    · change (if (records w primes).head?.isSome then Cmd.push Cell.mark else Cmd.stay).act [] =
        RelaxedTerminalQueueCm.mark primes
      cases primes <;> simp [records, BitTape.Packing.segment, RelaxedTerminalQueueCm.mark, Cmd.act]

private def prepare : Block Tape :=
  (prepareLink.subcall (Packing.Demand.Dictionary.program.seq TerminalKeyFramesCm.block)).seq
    initializeBlock

def block : Draw.Block Tape := prepare.draw.seq (queueLink.drawSub RelaxedTerminalQueueCm.block)

@[expose] def preparePrice (requests : List (List ℕ)) : ℕ :=
  let w := AnchorBandBody.codeWidth requests
  Packing.Demand.Dictionary.cost w (Packing.Emit.pairs requests 0).length + 1 +
    TerminalKeyFramesCm.price w (AnchorBandBody.keys requests).length + 1 + 1

private theorem prepare_run (c : Mount N) (requests : List (List ℕ)) (ledger : List Cell) :
    let w := AnchorBandBody.codeWidth requests
    let primes := AnchorBandBody.keys requests
    prepare.Exec (input c requests ledger) (store [] (RelaxedTerminalQueueCm.input c w primes ledger))
      (preparePrice requests) := by
  intro w primes
  have format := prepareLink.subrun (TerminalKeyFramesCm.from_requests requests)
    (m := input c requests ledger) (s := awaiting c w primes ledger)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (_ | (i | e)) h
      · cases h
      · rfl
      · cases e <;> first | rfl | cases h)
  exact format.seq (initialize_run c w primes ledger)

/-- Deduplicate and frame the materialized terminal requests, mount one
resident field for their exact cutoffs, and run the reached terminal queue. -/
theorem run (ready : Ready c W) (algCost : ℕ)
    (reports : ∀ R, c.field.Active R → RelaxedDescentCm.reportUnit c W * genus R.child ≤ algCost)
    (requests : List (List ℕ)) (widthFits : AnchorBandBody.codeWidth requests ≤ W)
    (ledger : List Cell) {coins tail : List Bool} {o : RelaxedTerminalQueueCm.Result N}
    (hit : collect c (AnchorBandBody.codeWidth requests) (AnchorBandBody.keys requests)
      ledger coins = some (o, tail)) :
    ∃ used, coins = used ++ tail ∧ block.Exec (input c requests ledger) (store [] (final c
      (AnchorBandBody.codeWidth requests) o)) used
      (preparePrice requests + 1 + (RelaxedTerminalQueueCm.price c W algCost
        (AnchorBandBody.codeWidth requests) (AnchorBandBody.keys requests) + 1)) := by
  let w := AnchorBandBody.codeWidth requests
  let primes := AnchorBandBody.keys requests
  have keyFits : ∀ p ∈ primes, p.size ≤ W := fun p mem =>
    (Nat.size_le.mpr (Packing.Demand.Dictionary.keys_fit requests p mem)).trans widthFits
  obtain ⟨used, eq, walk⟩ := RelaxedTerminalQueueCm.run ready algCost reports w primes keyFits ledger hit
  have runQueue := queueLink.drawRun walk
    (m := store [] (RelaxedTerminalQueueCm.input c w primes ledger)) (s := store [] (final c w o))
    (by intro i; rfl) (by intro i; rfl)
    (by
      rintro (_ | i) h
      · rfl
      · cases h)
  have reached := (prepare_run c requests ledger).draw.seq runQueue
  rw [List.nil_append] at reached
  exact ⟨used, eq, reached⟩

end TerminalRequestsCm

#print axioms TerminalRequestsCm.run
