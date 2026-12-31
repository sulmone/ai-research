module

public import BandToSparseCm

public section

/-! Turn a band's materialized lower dependencies into the request
stream that the next band's physical dictionary consumes. -/
noncomputable section
namespace BandRequestFeedCm

open BitTape BitTape.Packing AnchorBandBody

abbrev Tape := AnchorBandBody.Tape ⊕ Unit

@[expose] def bank (band : Store AnchorBandBody.Tape Cell) (width : List Cell) : Store Tape Cell :=
  Sum.elim band (fun _ => width)

private def bandLink : Link AnchorBandBody.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (j | _) i h <;> cases h; rfl

private def decodeLink : Link MaterializedLedgerDecode.Tape Tape where
  toSlot | .source => some (.inl .lower) | .output => some (.inl .requests) | _ => none
  fromSlot | .inl .lower => some .source | .inl .requests => some .output | _ => none
  forward := by intro i port h; cases i <;> cases h <;> rfl
  backward := by rintro (port | _) i h; cases port <;> cases h <;> rfl; cases h

private def emitLink : Link Once.Port Tape where
  toSlot | .x => some (.inr ()) | .out => some (.inl .requests)
  fromSlot | .inr _ => some .x | .inl .requests => some .out | _ => none
  forward := by intro i port h; cases i <;> cases h <;> rfl
  backward := by
    rintro (port | right) i h
    · cases port <;> cases h; rfl
    · cases right; cases h; rfl

private def decode :=
  decodeLink.call MaterializedLedgerDecode.rule .start .done MaterializedLedgerDecode.stopped

def route := decode.seq (emitLink.subcall (Wire.walk Emit.fast.code))

def block := (bandLink.subcall AnchorBandBody.block).seq route

@[expose] def updated (band : Store AnchorBandBody.Tape Cell) (lowerRequests : List Cell) :
    Store AnchorBandBody.Tape Cell
  | .lower => []
  | .requests => lowerRequests
  | i => band i

theorem route_run (band : Store AnchorBandBody.Tape Cell) (oldWidth : ℕ)
    (deps : List (ℕ × List Cell)) (next : List (List ℕ))
    (empty : band .requests = []) (framed : band .lower = MaterializedLedgerDecode.frame oldWidth deps)
    (payload : deps.flatMap Prod.snd = Survey.records next 0) :
    let w := codeWidth next
    let header := TreeIO.tape (BitXCode.num w)
    route.Exec (bank band header) (bank (updated band (Emit.stream w next 0)) header)
      (MaterializedLedgerDecode.steps oldWidth deps + 1 +
        Walk.price Emit.fast.code (Emit.fast.fee (Emit.cap w)) next.length) := by
  intro w header
  let decoded := updated band (Survey.records next 0)
  have read := decodeLink.invoke MaterializedLedgerDecode.stopped (MaterializedLedgerDecode.run oldWidth deps)
    (m := bank band header) (s := bank decoded header)
    (by
      intro i
      cases i with
      | source => exact framed.symm
      | reverse => rfl
      | output => exact empty.symm)
    (by
      intro i
      cases i with
      | source => rfl
      | reverse => rfl
      | output => exact payload)
    (by
      rintro (port | _) h
      · cases port <;> first | rfl | cases h
      · rfl)
  have emit := emitLink.subrun (Wire.walk_run (Emit.compiled next))
    (m := bank decoded header) (s := bank (updated band (Emit.stream w next 0)) header)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (port | _) h
      · cases port <;> first | rfl | cases h
      · rfl)
  exact read.seq emit

theorem band_and_route (requests : List (List ℕ)) (witnesses dependencies : List Row)
    (ledger : List Cell) (ceiling : ℕ) (deps : List (ℕ × List Cell)) (next : List (List ℕ))
    (orderedWitnesses : SparseSequentialJoin.Ordered witnesses)
    (orderedDependencies : SparseSequentialJoin.Ordered dependencies)
    (witnessFit : ∀ r ∈ witnesses, r.1 < 2 ^ codeWidth requests ∧ r.2.length ≤ ceiling)
    (dependencyFit : ∀ r ∈ dependencies, r.1 < 2 ^ codeWidth requests ∧ r.2.length ≤ ceiling)
    (framed : joined requests dependencies = MaterializedLedgerDecode.frame (codeWidth requests) deps)
    (payload : deps.flatMap Prod.snd = Survey.records next 0) :
    let w := codeWidth next
    let header := TreeIO.tape (BitXCode.num w)
    block.Exec (bank (start requests witnesses dependencies ledger) header)
      (bank (updated (done requests witnesses dependencies ledger) (Emit.stream w next 0)) header)
      (price requests witnesses dependencies ceiling + 1 +
        (MaterializedLedgerDecode.steps (codeWidth requests) deps + 1 +
          Walk.price Emit.fast.code (Emit.fast.fee (Emit.cap w)) next.length)) := by
  intro w header
  have band := bandLink.subrun
    (band_exec requests witnesses dependencies ledger ceiling orderedWitnesses orderedDependencies
      witnessFit dependencyFit)
    (m := bank (start requests witnesses dependencies ledger) header)
    (s := bank (done requests witnesses dependencies ledger) header)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h; cases h; rfl)
  exact band.seq (route_run _ _ deps next rfl framed payload)

end BandRequestFeedCm

#print axioms BandRequestFeedCm.band_and_route
