module

public import TerminalRequestsCm
public import BitTapePackQueueLap
public import BitTapeRationalBranch
import all BitTapePackQueueLap
import all BitTapeRationalBranch
import all RelaxedTerminalQueueCm

public section

/-! Decode the terminal queue's final status and expose an early proper
divisor in the binary encoding used by the batch. -/
noncomputable section
namespace TerminalExitCm

open BitTape
open BitTape.Private.Source (outTree)
open BitTape.Packing.Queue (Reg Answer replyTree follow terminal disposal)
open BitTape.Packing.Queue (invoke)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open RelaxedDispatchCm (Mount)
open RelaxedDispatchCm.Mount (Ready)
open RelaxedTerminalQueueCm (Result collect final)
open LateInternalGatePrices (genus)

set_option autoImplicit false
set_option maxRecDepth 24000

variable {N W : ℕ} {c : Mount N}

inductive Extra where
  | digits | divisor | status
  deriving DecidableEq

@[expose] instance : Fintype Extra :=
  ⟨{.digits, .divisor, .status}, by intro i; cases i <;> simp⟩

abbrev Tape := TerminalRequestsCm.Tape ⊕ Extra

private def replyPort : TerminalRequestsCm.Tape := some (.inl (.inl .x))
private def residentPort : TerminalRequestsCm.Tape := some (.inr .resident)

@[expose] def bank (terminal : Store TerminalRequestsCm.Tape Cell) (digits divisor status : List Cell) : Store Tape Cell
  | .inl i => terminal i
  | .inr .digits => digits
  | .inr .divisor => divisor
  | .inr .status => status

private def eraseReply (terminal : Store TerminalRequestsCm.Tape Cell) : Store TerminalRequestsCm.Tape Cell
  | some (.inl (.inl .x)) => []
  | i => terminal i

private def finishLink : Link Reg Tape where
  toSlot
    | .ctx => some (.inl residentPort)
    | .digits => some (.inr .digits)
    | .rev => some (.inr .divisor)
    | .flag => some (.inr .status)
    | .arg => some (.inl replyPort)
    | _ => none
  fromSlot
    | .inl (some (.inr .resident)) => some .ctx
    | .inl (some (.inl (.inl .x))) => some .arg
    | .inr .digits => some .digits
    | .inr .divisor => some .rev
    | .inr .status => some .flag
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((_ | ((i | b) | e)) | a) j h
    · cases h
    · cases i <;> cases h
      rfl
    · cases h
    · cases e <;> cases h
      rfl
    · cases a <;> cases h <;> rfl

private def acceptAction (_ : View Tape Cell) : Tape → Cmd Cell
  | .inr .status => .push (.bit true)
  | _ => .stay

private def accepted : Block Tape := Order.Control.one acceptAction

private def abnormal : Block Tape :=
  (finishLink.subcall BitTape.Packing.Queue.Commit.block).seq
    (finishLink.subcall BitTape.Packing.Queue.Finish.block)

private def hasReply (v : View Tape Cell) : Bool := (v (.inl replyPort)).isSome

def finish : Block Tape := Rational.Branch.choose hasReply abnormal accepted

private theorem unchanged {source : Store TerminalRequestsCm.Tape Cell} {i : Tape}
    {d r f d' r' f' : List Cell} (unbound : finishLink.fromSlot i = none) :
    bank source d r f i = bank (eraseReply source) d' r' f' i := by
  rcases i with ((_ | ((j | b) | e)) | a)
  · rfl
  · cases j <;> first | rfl | cases unbound
  · rfl
  · rfl
  · cases a <;> cases unbound

private theorem accepted_run (source : Store TerminalRequestsCm.Tape Cell)
    (empty : source replyPort = []) :
    finish.Exec (bank source [] [] []) (bank source [] [] [.bit true]) 3 := by
  have step := Order.Control.exec acceptAction (bank source [] [] []) (bank source [] [] [.bit true])
    (by rintro (i | a); rfl; cases a <;> rfl)
  have gate : hasReply (peek (bank source [] [] [])) = false := by
    change (source replyPort).head?.isSome = false
    rw [empty]
    rfl
  exact Rational.Branch.choose_no gate step

private theorem rejected_run (source : Store TerminalRequestsCm.Tape Cell) {ctx : BitXCode.T}
    (resident : source residentPort = TreeIO.tape ctx)
    (reply : source replyPort = TreeIO.tape (outTree (.failed : Outcome N Word))) :
    finish.Exec (bank source [] [] []) (bank (eraseReply source) [] [] [.bit false]) 10 := by
  let answer : Answer N 1 := .failed
  have commit : BitTape.Packing.Queue.Commit.block.Exec (invoke ctx [] [] (replyTree 0 answer) false)
      (follow ctx [] [] 0 answer) 5 := by
    exact (Sweep.identity Reg).invoke (fun _ => rfl)
      (BitTape.Packing.Queue.Commit.reject [] (TreeIO.tape ctx) [])
      (fun _ => rfl) (fun _ => rfl) (by intro i h; cases h)
  have step := finishLink.subrun commit (m := bank source [] [] [])
    (s := bank (eraseReply source) [] [] [.bit false])
    (by intro i; cases i <;> first | rfl | exact resident.symm | exact reply.symm)
    (by intro i; cases i <;> first | rfl | exact resident.symm)
    (fun _ unbound => unchanged (source := source) unbound)
  have endStep := finishLink.subrun (BitTape.Packing.Queue.Finish.exec ctx (.failed : ReachedAuxiliaryPivot.Returned N 1))
    (m := bank (eraseReply source) [] [] [.bit false]) (s := bank (eraseReply source) [] [] [.bit false])
    (by intro i; cases i <;> first | rfl | exact resident.symm)
    (by intro i; cases i <;> first | rfl | exact resident.symm)
    (by intro i _; rfl)
  have gate : hasReply (peek (bank source [] [] [])) = true := by
    change (source replyPort).head?.isSome = true
    rw [reply]
    rfl
  exact Rational.Branch.choose_yes gate (step.seq endStep)

private theorem divisor_run (source : Store TerminalRequestsCm.Tape Cell) {ctx : BitXCode.T}
    (resident : source residentPort = TreeIO.tape ctx)
    {d : ℕ} (proper : 1 < d ∧ d < N ∧ d ∣ N)
    (reply : source replyPort = TreeIO.tape (outTree (.factor d proper : Outcome N Word))) :
    finish.Exec (bank source [] [] []) (bank (eraseReply source) [] (Compact.bin d) []) (5 * d.size + 14) := by
  let answer : Answer N 1 := .factor d proper
  have commit : BitTape.Packing.Queue.Commit.block.Exec (invoke ctx [] [] (replyTree 0 answer) false)
      (follow ctx [] [] 0 answer) (4 * d.size + 9) := by
    have reached := BitTape.Packing.Queue.Commit.divisor [] (TreeIO.tape ctx) [] d
    simp only [List.length_nil, Nat.zero_add] at reached
    exact (Sweep.identity Reg).invoke (fun _ => rfl) reached
      (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
      (by intro i h; cases h)
  have step := finishLink.subrun commit (m := bank source [] [] [])
    (s := bank (eraseReply source) (Compact.bin d).reverse [] [.last])
    (by intro i; cases i <;> first | rfl | exact resident.symm | exact reply.symm)
    (by intro i; cases i <;> first | rfl | exact resident.symm)
    (fun _ unbound => unchanged (source := source) unbound)
  have endStep := finishLink.subrun (BitTape.Packing.Queue.Finish.exec ctx
      (.factor d proper : ReachedAuxiliaryPivot.Returned N 1))
    (m := bank (eraseReply source) (Compact.bin d).reverse [] [.last])
    (s := bank (eraseReply source) [] (Compact.bin d) [])
    (by intro i; cases i <;> first | rfl | exact resident.symm)
    (by intro i; cases i <;> first | rfl | exact resident.symm)
    (by
      rintro (i | a) h
      · rfl
      · cases a <;> cases h)
  have gate : hasReply (peek (bank source [] [] [])) = true := by
    change (source replyPort).head?.isSome = true
    rw [reply]
    rfl
  have executed : finish.Exec _ _ (4 * d.size + 9 + 1 + (d.size + 2) + 2) :=
    Rational.Branch.choose_yes gate (step.seq endStep)
  exact executed.mono (by
    omega)

private theorem no_halt_row {w p : ℕ} (ps : List ℕ) (ledger : List Cell) (word : Word)
    (pending : List ℕ) (seen : List Cell) (coins tail : List Bool) :
    collect c w ps ledger coins ≠ some (.halted p pending (.row word) seen, tail) := by
  intro hit
  induction ps generalizing ledger coins with
  | nil =>
    change some (Result.done ledger, coins) = _ at hit
    cases hit
  | cons q qs ih =>
    cases call : c.top q coins with
    | none => simp [collect, call] at hit
    | some output =>
      obtain ⟨reply, left⟩ := output
      cases reply with
      | row row => exact ih _ _ (by simpa only [collect, call] using hit)
      | failed => simp [collect, call] at hit
      | factor d proper => simp [collect, call] at hit

private def queueLink : Link TerminalRequestsCm.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (i | a) j h
    · cases h
      rfl
    · cases h

def block : Draw.Block Tape :=
  (queueLink.drawSub TerminalRequestsCm.block).seq finish.draw

def output (source : Store TerminalRequestsCm.Tape Cell) : Result N → Store Tape Cell
  | .done _ => bank source [] [] [.bit true]
  | .halted _ _ (.factor d _) _ => bank (eraseReply source) [] (Compact.bin d) []
  | .halted _ _ _ _ => bank (eraseReply source) [] [] [.bit false]

@[expose] def passed (v : View Tape Cell) : Bool :=
  (v (.inr .status) == some (.bit true)) || (v (.inr .divisor)).isSome

@[expose] def rejected : Result N → Bool
  | .done _ => false
  | .halted _ _ (.factor _ _) _ => false
  | .halted _ _ _ _ => true

/-- The phase guard accepts a completed terminal queue or a certified
early divisor, and rejects an exhausted terminal search. -/
theorem passed_eq (source : Store TerminalRequestsCm.Tape Cell) (o : Result N) :
    passed (peek (output source o)) = !rejected o := by
  cases o with
  | done _ => rfl
  | halted p ps reply ledger =>
    cases reply with
    | failed => rfl
    | row word => rfl
    | factor d proper =>
      have positive : 0 < d.size := Nat.size_pos.mpr ((by decide : 0 < 1).trans proper.1)
      have nonempty : Compact.bin d ≠ [] := by
        intro no
        have zero : d.size = 0 := by rw [← Compact.bin_len, no]; rfl
        omega
      change (Compact.bin d).head?.isSome = true
      cases h : Compact.bin d
      · exact (nonempty h).elim
      · rfl

@[expose] def price (c : Mount N) (W algCost : ℕ) (requests : List (List ℕ)) : ℕ :=
  TerminalRequestsCm.preparePrice requests + 1 +
    (RelaxedTerminalQueueCm.price c W algCost (AnchorBandBody.codeWidth requests)
      (AnchorBandBody.keys requests) + 1) + 1 + (5 * N.size + 14)

/-- Early divisor, rejection, and completed queue have distinct machine
outputs. Existing ledger and unread finite-stream suffix are preserved. -/
theorem run (ready : Ready c W) (algCost : ℕ)
    (reports : ∀ R, c.field.Active R → RelaxedDescentCm.reportUnit c W * genus R.child ≤ algCost)
    (requests : List (List ℕ)) (widthFits : AnchorBandBody.codeWidth requests ≤ W)
    (ledger : List Cell) {coins tail : List Bool} {o : Result N}
    (hit : collect c (AnchorBandBody.codeWidth requests) (AnchorBandBody.keys requests)
      ledger coins = some (o, tail)) :
    ∃ used, coins = used ++ tail ∧ block.Exec (bank (TerminalRequestsCm.input c requests ledger) [] [] [])
      (output (TerminalRequestsCm.store [] (final c (AnchorBandBody.codeWidth requests) o)) o)
      used (price c W algCost requests) := by
  obtain ⟨used, eq, searched⟩ := TerminalRequestsCm.run ready algCost reports requests widthFits ledger hit
  let source := TerminalRequestsCm.store [] (final c (AnchorBandBody.codeWidth requests) o)
  have runQueue := queueLink.drawRun searched
    (m := bank (TerminalRequestsCm.input c requests ledger) [] [] []) (s := bank source [] [] [])
    (by intro i; rfl) (by intro i; rfl) (by rintro (i | a) h; cases h; cases a <;> rfl)
  have endRun : finish.Exec (bank source [] [] []) (output source o) (5 * N.size + 14) := by
    cases o with
    | done found => exact (accepted_run source rfl).mono (by omega)
    | halted p ps reply prior =>
      cases reply with
      | row word => exact (no_halt_row (AnchorBandBody.keys requests) ledger word ps prior coins tail hit).elim
      | failed => exact (rejected_run (N := N) source rfl rfl).mono (by omega)
      | factor d proper =>
        exact (divisor_run source rfl proper rfl).mono (by
          have low := Nat.size_le_size proper.2.1.le
          omega)
  have result := runQueue.seq endRun.draw
  rw [List.append_nil] at result
  exact ⟨used, eq, result⟩

end TerminalExitCm

#print axioms TerminalExitCm.run
#print axioms TerminalExitCm.passed_eq
