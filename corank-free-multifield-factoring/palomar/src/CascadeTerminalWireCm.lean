module

public import BandLowerArchiveDecodeCm
public import TerminalRequestsCm

public section

/-! Mount the terminal dictionary directly on the final cascade request
and ledger tapes. Decode the binary width into the dictionary counter. -/
noncomputable section
namespace CascadeTerminalWireCm

open BitTape BitTape.Packing
open BitXCode (T num)
open TreeIO (tape width)
open BitYFeasible (Fast Num Small)
open BitTape.Packing.Walk (Step)
open RelaxedDispatchCm (Mount)
open RelaxedDispatchCm.Mount (Ready)
open LateInternalGatePrices (genus)

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2200000

private theorem zerosFast : Emits (fun (_ : ℕ) => T.nil) num id Rank.zeros num := by
  let env := fun w : ℕ => T.pair .nil (num w)
  have fast : Fast env id num := Packing.second (p := fun _ => .nil) Fast.input
  have n : Num env id id := Num.of_small Small.scale fast
  apply Fast.pair _ fast
  have zeros := Packing.fill (.bit false) n Small.scale (a := fun _ => []) (.const .nil)
  simpa only [List.append_nil, Rank.zeros, id_eq] using zeros

private theorem zerosStep (w : ℕ) :
    Step zerosFast.code (zerosFast.fee (5 * w + 1)) .nil (num w) (Rank.zeros w) (num w) := by
  have small : w.size ≤ w := Nat.size_le.mpr Nat.lt_two_pow_self
  have wide := Genus.width_num w
  apply zerosFast.step w (by change w ≤ _; omega)
  · simp
  · omega
  · omega
  · simp [Rank.zeros]; omega

def widthBlock : Block Once.Port := Once.block zerosFast.code

def widthPrice (w : ℕ) : ℕ := Once.price zerosFast.code (zerosFast.fee (5 * w + 1))

/-- Materialize zero counter cells from the emitted tree-coded width. -/
theorem width_run (w : ℕ) :
    widthBlock.Exec (Once.bank (tape (num w)) []) (Once.bank (tape (num w)) (Rank.zeros w))
      (widthPrice w) :=
  Once.exec (zerosStep w)

abbrev Cascade := BandLowerDependenciesCm.Tape
abbrev Terminal := TerminalRequestsCm.Tape
abbrev Tape := Cascade ⊕ Terminal

@[expose] def resultWidth : Cascade := .inl (.inr ())
@[expose] def resultRequests : Cascade := .inl (.inl .requests)
@[expose] def residentLedger : Cascade := .inl (.inl .ledger)
@[expose] def zeroCounter : Cascade := .inl (.inl .count)

@[expose] def queueCounter : Terminal := some (.inr .pending)
@[expose] def queueLedger : Terminal := some (.inl (.inr true))

private def shared : Terminal → Option Cascade
  | none => some resultRequests
  | some (.inr .pending) => some zeroCounter
  | some (.inl (.inr true)) => some residentLedger
  | _ => none

private def cascadeLink : Link Cascade Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (i | t) j h
    · cases h
      rfl
    · cases h

@[expose] def widthLink : Link Once.Port Tape where
  toSlot | .x => some (.inl resultWidth) | .out => some (.inl zeroCounter)
  fromSlot
    | .inl (.inl (.inr _)) => some .x
    | .inl (.inl (.inl .count)) => some .out
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (((i | u) | v) | t) j h
    · cases i <;> cases h
      rfl
    · cases u; cases h; rfl
    · cases h
    · cases h

private def terminalLink : Link Terminal Tape where
  toSlot i :=
    match shared i with
    | some j => some (.inl j)
    | none => some (.inr i)
  fromSlot
    | .inl (.inl (.inl .requests)) => some none
    | .inl (.inl (.inl .count)) => some queueCounter
    | .inl (.inl (.inl .ledger)) => some queueLedger
    | .inl _ => none
    | .inr i => if (shared i).isNone then some i else none
  forward := by
    rintro (_ | ((i | b) | e)) j h
    · cases h; rfl
    · cases h; rfl
    · cases b <;> cases h <;> rfl
    · cases e <;> cases h <;> rfl
  backward := by
    rintro (((i | u) | v) | t) j h
    · cases i <;> cases h <;> rfl
    · cases h
    · cases h
    · change (if (shared t).isNone then some t else none) = some j at h
      cases sharedDef : shared t with
      | none =>
        have eq : t = j := by simpa [sharedDef] using h
        subst j
        change (match shared t with | some i => some (Sum.inl i : Tape) | none => some (Sum.inr t)) = _
        rw [sharedDef]
      | some overlap => simp [sharedDef] at h

/-- The cascade owns the three shared wires. All remaining terminal
registers are carried by the terminal bank. -/
def store (cascade : Store Cascade Cell) (terminal : Store Terminal Cell) : Store Tape Cell
  | .inl i => cascade i
  | .inr i => if (shared i).isNone then terminal i else []

@[expose] def setCounter (cascade : Store Cascade Cell) (counter : List Cell) : Store Cascade Cell
  | .inl (.inl .count) => counter
  | i => cascade i

@[expose] def terminalResult (cascade : Store Cascade Cell) (terminal : Store Terminal Cell) :
    Store Cascade Cell
  | .inl (.inl .requests) => terminal none
  | .inl (.inl .count) => terminal queueCounter
  | .inl (.inl .ledger) => terminal queueLedger
  | i => cascade i

theorem width_mount (cascade : Store Cascade Cell) (terminal : Store Terminal Cell) (w : ℕ)
    (header : cascade resultWidth = tape (num w)) (empty : cascade zeroCounter = []) :
    (widthLink.subcall widthBlock).Exec (store cascade terminal)
      (store (setCounter cascade (Rank.zeros w)) terminal) (widthPrice w) := by
  apply widthLink.subrun (width_run w)
  · intro i
    cases i
    · exact header.symm
    · exact empty.symm
  · intro i
    cases i
    · exact header.symm
    · rfl
  · rintro (((i | u) | v) | t) h
    · cases i <;> first | rfl | cases h
    · rfl
    · rfl
    · rfl

def block : Draw.Block Tape :=
  (((cascadeLink.subcall BandLowerArchiveDecodeCm.cascade).seq (widthLink.subcall widthBlock)).draw).seq
    (terminalLink.drawSub TerminalRequestsCm.block)

def price {N : ℕ} (c : Mount N) (W algCost work : ℕ) (requests : List (List ℕ)) : ℕ :=
  work + 1 + widthPrice (AnchorBandBody.codeWidth requests) + 1 +
    (TerminalRequestsCm.preparePrice requests + 1 +
      (RelaxedTerminalQueueCm.price c W algCost
        (AnchorBandBody.codeWidth requests) (AnchorBandBody.keys requests) + 1))

/-- Run the actual cascade and terminal blocks in sequence on the same
three mounted tapes. The supplied terminal field is resident before the
cascade, and the terminal entry does not re-encode the requests or ledger. -/
theorem run {N W : ℕ} {c : Mount N} (ready : Ready c W) (algCost : ℕ)
    (reports : ∀ R, c.field.Active R → RelaxedDescentCm.reportUnit c W * genus R.child ≤ algCost)
    {start finish : Store Cascade Cell} {work : ℕ}
    (band : BandLowerArchiveDecodeCm.cascade.Exec start finish work)
    (requests : List (List ℕ)) (ledger : List Cell)
    (requestTape : finish resultRequests = Emit.stream (AnchorBandBody.codeWidth requests) requests 0)
    (widthTape : finish resultWidth = tape (num (AnchorBandBody.codeWidth requests)))
    (ledgerTape : finish residentLedger = ledger) (blankCounter : finish zeroCounter = [])
    (widthFits : AnchorBandBody.codeWidth requests ≤ W)
    {coins tail : List Bool} {o : RelaxedTerminalQueueCm.Result N}
    (hit : RelaxedTerminalQueueCm.collect c (AnchorBandBody.codeWidth requests)
      (AnchorBandBody.keys requests) ledger coins = some (o, tail)) :
    ∃ used, coins = used ++ tail ∧
      block.Exec (store start (TerminalRequestsCm.input c requests ledger))
        (store (terminalResult finish (TerminalRequestsCm.store [] (RelaxedTerminalQueueCm.final c
          (AnchorBandBody.codeWidth requests) o))) (TerminalRequestsCm.store [] (RelaxedTerminalQueueCm.final c
          (AnchorBandBody.codeWidth requests) o))) used (price c W algCost work requests) := by
  let w := AnchorBandBody.codeWidth requests
  let input := TerminalRequestsCm.input c requests ledger
  let output := TerminalRequestsCm.store [] (RelaxedTerminalQueueCm.final c w o)
  let counted := setCounter finish (Rank.zeros w)
  have cascade := cascadeLink.subrun band (m := store start input) (s := store finish input)
    (by intro i; rfl) (by intro i; rfl)
    (by
      rintro (i | t) h
      · cases h
      · rfl)
  have width := width_mount finish input w widthTape blankCounter
  obtain ⟨used, suffix, searched⟩ := TerminalRequestsCm.run ready algCost reports requests widthFits ledger hit
  have terminal := terminalLink.drawRun searched (m := store counted input)
    (s := store (terminalResult finish output) output)
    (by
      rintro (_ | ((i | b) | e))
      · exact requestTape.symm
      · rfl
      · cases b
        · rfl
        · exact ledgerTape.symm
      · cases e <;> rfl)
    (by
      rintro (_ | ((i | b) | e))
      · rfl
      · rfl
      · cases b <;> rfl
      · cases e <;> rfl)
    (by
      rintro (((i | u) | v) | t) h
      · cases i <;> first | rfl | cases h
      · rfl
      · cases v
        rfl
      · have notShared : (shared t).isNone = false := by
          change (if (shared t).isNone then some t else none) = none at h
          by_cases isNone : (shared t).isNone = true
          · simp [isNone] at h
          · exact Bool.eq_false_iff.mpr isNone
        simp [store, notShared])
  have executed := (cascade.seq width).draw.seq terminal
  rw [List.nil_append] at executed
  exact ⟨used, suffix, executed⟩

end CascadeTerminalWireCm

#print axioms CascadeTerminalWireCm.width_run
#print axioms CascadeTerminalWireCm.run
