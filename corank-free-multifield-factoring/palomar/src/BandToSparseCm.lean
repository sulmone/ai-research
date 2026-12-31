module

public import AnchorBandBody
public import LedgerBatchFeed

public section

/-! Preserve the outgoing requests while turning the materialized
band and the earlier ledger into both physical sparse orientations. -/
namespace BandToSparseCm

open BitTape

abbrev Tape := AnchorBandBody.Tape ⊕ MaterializedRecordEncoder.Tape

private def bandLink : Link AnchorBandBody.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    intro j i h
    cases j with
    | inl j => cases h; rfl
    | inr _ => cases h

private def sparseLink : Link (Option MaterializedRecordEncoder.Tape) Tape where
  toSlot | none => some (.inl .ledger) | some i => some (.inr i)
  fromSlot
    | .inl .ledger => some none
    | .inl _ => none
    | .inr i => some (some i)
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    intro j i h
    cases j with
    | inl t => cases t <;> cases h; rfl
    | inr _ => cases h; rfl

@[expose] def setup (band : Store AnchorBandBody.Tape Cell) (sparse : Store MaterializedRecordEncoder.Tape Cell) :
    Store Tape Cell := Sum.elim band sparse

@[expose] def consumed (band : Store AnchorBandBody.Tape Cell) : Store AnchorBandBody.Tape Cell
  | .ledger => []
  | i => band i

noncomputable def block : Block Tape :=
  (bandLink.subcall AnchorBandBody.block).seq (sparseLink.subcall LedgerBatchFeed.sparse)

@[expose] def records (requests : List (List ℕ)) (payload : ℕ → List Cell) (prior : List (ℕ × List Cell)) :
    List (ℕ × List Cell) :=
  ((AnchorBandBody.keys requests).map fun key => (key, payload key)) ++ prior

private theorem frame_append (w : ℕ) (a b : List (ℕ × List Cell)) :
    MaterializedLedgerDecode.frame w (a ++ b) =
      MaterializedLedgerDecode.frame w a ++ MaterializedLedgerDecode.frame w b := by
  simp only [MaterializedLedgerDecode.frame, List.map_append, input, BitTape.block, List.flatMap_append]

theorem encodeBand_exec (requests : List (List ℕ)) (witnesses dependencies : List Row)
    (prior : List (ℕ × List Cell)) (payload : ℕ → List Cell) (rows : List (List ℕ)) (ceiling : ℕ)
    (witnessOrder : SparseSequentialJoin.Ordered witnesses)
    (dependencyOrder : SparseSequentialJoin.Ordered dependencies)
    (witnessFit : ∀ r ∈ witnesses, r.1 < 2 ^ AnchorBandBody.codeWidth requests ∧ r.2.length ≤ ceiling)
    (dependencyFit : ∀ r ∈ dependencies, r.1 < 2 ^ AnchorBandBody.codeWidth requests ∧ r.2.length ≤ ceiling)
    (lookup : ∀ key ∈ AnchorBandBody.keys requests,
      SparseSequentialJoin.lookup key witnesses = some (MaterializedLedgerDecode.encodePayload (payload key)))
    (serialized : (records requests payload prior).flatMap Prod.snd = Packing.Survey.records rows 0)
    (sorted : ∀ row ∈ rows, row.Pairwise (· < ·)) :
    let w := AnchorBandBody.codeWidth requests
    let history := MaterializedLedgerDecode.frame w prior
    let u := MaterializedRecordEncoder.width rows
    let es := Packing.Emit.pairs rows 0
    let header := TreeIO.tape (BitXCode.num u)
    block.Exec
      (setup (AnchorBandBody.start requests witnesses dependencies history)
        (MaterializedRecordEncoder.bank header [] [] (Rank.zeros u)))
      (setup (consumed (AnchorBandBody.done requests witnesses dependencies history))
        (MaterializedRecordEncoder.bank header (SparseRecordEncoder.forward u es)
          (SparseRecordEncoder.backward u es) (Compact.bin (Rank.order es).length)))
      (AnchorBandBody.price requests witnesses dependencies ceiling + 1 +
        (MaterializedLedgerDecode.steps w (records requests payload prior) + 1 +
          MaterializedRecordEncoder.price rows)) := by
  intro w history u es header
  let bandStart := AnchorBandBody.start requests witnesses dependencies history
  let bandDone := AnchorBandBody.done requests witnesses dependencies history
  let sparseStart := MaterializedRecordEncoder.bank header [] [] (Rank.zeros u)
  let sparseDone := MaterializedRecordEncoder.bank header (SparseRecordEncoder.forward u es)
    (SparseRecordEncoder.backward u es) (Compact.bin (Rank.order es).length)
  have first := bandLink.subrun
    (AnchorBandBody.band_exec requests witnesses dependencies history ceiling
      witnessOrder dependencyOrder witnessFit dependencyFit)
    (m := setup bandStart sparseStart) (s := setup bandDone sparseStart)
    (by intro i; rfl) (by intro i; rfl)
    (by rintro (_ | j) h <;> first | rfl | cases h)
  have framed : bandDone .ledger = MaterializedLedgerDecode.frame w (records requests payload prior) := by
    change AnchorBandBody.joined requests witnesses ++ history = _
    rw [AnchorBandBody.emitted_lower_payloads requests witnesses _ lookup, records, frame_append]
    simp only [MaterializedLedgerDecode.frame, List.map_map, Function.comp_def]
    rfl
  have second := sparseLink.subrun (LedgerBatchFeed.sparse_exec w (records requests payload prior) rows serialized sorted)
    (m := setup bandDone sparseStart) (s := setup (consumed bandDone) sparseDone)
    (by
      intro i
      cases i with
      | none => exact framed.symm
      | some i => rfl)
    (by intro i; cases i <;> rfl)
    (by
      intro j unbound
      cases j with
      | inl j => cases j <;> first | rfl | cases unbound
      | inr _ => cases unbound)
  exact first.seq second

end BandToSparseCm

#print axioms BandToSparseCm.encodeBand_exec
