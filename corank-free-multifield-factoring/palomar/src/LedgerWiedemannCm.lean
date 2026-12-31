module

public import LedgerBatchFeed
public import MultiFieldSparseTrial
public import BitTapePreHitMainMark
public import BitTapePickPattern
import all BitTapePreHitMainMark
import all BitTapePickPattern

public section

/-! The materialized relation ledger is physically encoded and passed to
Brown's sampled marked Wiedemann trial. The trial reads the emitted tape. -/
namespace LedgerWiedemannCm

open BitTape
open BitTape.PreHit.Main

noncomputable section

abbrev Tape := Option MaterializedRecordEncoder.Tape ⊕ Pipeline.Stack

@[expose] def bank (ledger : List Cell) (sparse : Store MaterializedRecordEncoder.Tape Cell)
    (trial : Store Pipeline.Stack Cell) : Store Tape Cell :=
  Sum.elim (LedgerBatchFeed.store ledger sparse) trial

private def ledgerLink : Link (Option MaterializedRecordEncoder.Tape) Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

private def orientLink : Link Orient.Stack Tape where
  toSlot
    | .src => some (.inl (some (some .forward)))
    | .dest => some (.inr (.inl (.inr .edge)))
    | _ => none
  fromSlot
    | .inl (some (some .forward)) => some .src
    | .inr (.inl (.inr .edge)) => some .dest
    | _ => none
  forward := by
    intro i j h
    cases i <;> cases h
    all_goals rfl
  backward := by
    rintro ((_ | (_ | j)) | ((j | j) | j)) i h <;> try cases h
    all_goals cases j <;> cases h
    all_goals rfl

private def trialLink : Link Pipeline.Stack Tape where
  toSlot i := some (.inr i)
  fromSlot | .inl _ => none | .inr i => some i
  forward := by intro i j h; cases h; rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

def block : Draw.Block Tape :=
  (((ledgerLink.subcall LedgerBatchFeed.sparse).seq
    (orientLink.call Orient.Swap.rule .start .done Orient.Swap.stopped)).draw).seq
    (trialLink.drawSub Mark.program)

open SparsePrintedIteration (Pattern)
open SparseSequentialProducts (edges coordinates)
open BitSparseCost (front canonical)
open BitTape.Packing
open KalaiExactCoin (Word encode value)
open SparseSolverField (width)

/-- Both encoded orientations and the count survive the trial, while the
marked binary answer is written by the actual solver. -/
theorem exec {R C : Type} [Fintype R] [Fintype C] {matrix : Matrix R C (ZMod 2)}
    (P : Pattern matrix) (mark : R) (addressWidth j : ℕ)
    (records : List (ℕ × List Cell)) (rows : List (List ℕ))
    (serialized : records.flatMap Prod.snd = Packing.Survey.records rows 0)
    (sorted : ∀ row ∈ rows, row.Pairwise (· < ·))
    (incidences : (Rank.withRank (Emit.pairs rows 0)).map Prod.swap = edges (front P).get)
    (hm : Fintype.card R ≤ 2 ^ MaterializedRecordEncoder.width rows)
    (hn : Fintype.card C ≤ 2 ^ MaterializedRecordEncoder.width rows)
    (b : Word j) (marked : (P.rowOrder mark).val = value j b)
    (coins : Law.Input (Fintype.card R) (Fintype.card C) (width (Fintype.card R))) :
    let w := MaterializedRecordEncoder.width rows
    let es := Emit.pairs rows 0
    let header := TreeIO.tape (BitXCode.num w)
    let ready := MaterializedRecordEncoder.bank header
      (SparseRecordEncoder.forward w es) (SparseRecordEncoder.backward w es)
      (Compact.bin (Rank.order es).length)
    block.Exec
      (bank (MaterializedLedgerDecode.frame addressWidth records)
        (MaterializedRecordEncoder.bank header [] [] (Rank.zeros w))
        (Mark.raw (Fintype.card R) (Fintype.card C) w j []))
      (bank [] ready (Pipeline.after (AutoField.seed mark) P mark
        (Law.seeds (AutoField.seed mark) P coins) w))
      (encode j b ++ LiteralSparsePacket.write coins)
      (MaterializedLedgerDecode.steps addressWidth records + 1 + MaterializedRecordEncoder.price rows +
        1 + ((Rank.withRank es).length * (7 * w + 11) + 3) + 1 +
        Mark.ticks (Pass.weight (front P)) (Fintype.card R) (Fintype.card C) w j) := by
  intro w es header ready
  let raw := Mark.raw (Fintype.card R) (Fintype.card C) w j []
  let installed := Mark.initial P w j
  have layout : Orient.raw w ((Rank.withRank es).map Prod.swap) = Trial.matrix (front P) w :=
    congrArg (Orient.raw w) incidences
  have encodeRows := ledgerLink.subrun (LedgerBatchFeed.sparse_exec addressWidth records rows serialized sorted)
    (m := bank (MaterializedLedgerDecode.frame addressWidth records)
      (MaterializedRecordEncoder.bank header [] [] (Rank.zeros w)) raw)
    (s := bank [] ready raw)
    (by intro i; rfl) (by intro i; rfl) (by rintro (i|i) h <;> first | rfl | cases h)
  have transpose := orientLink.invoke Orient.Swap.stopped (Orient.Swap.run w (Rank.withRank es))
    (m := bank [] ready raw) (s := bank [] ready installed)
    (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> first | rfl | exact layout)
    (by
      rintro (i|((i|i)|i)) h
      · rfl
      · rfl
      · cases i <;> first | rfl | cases h
      · cases i <;> rfl)
  have solve := trialLink.drawRun (Mark.exec P mark hm hn b marked coins)
    (m := bank [] ready installed) (s := bank [] ready (Pipeline.after (AutoField.seed mark)
      P mark (Law.seeds (AutoField.seed mark) P coins) w))
    (by intro i; rfl) (by intro i; rfl) (by rintro (i|i) h <;> first | rfl | cases h)
  simpa only [block, List.nil_append] using ((encodeRows.seq transpose).draw.seq solve)

/-- The emitted edge list is exactly the support list for the ledger rows,
including the row numbering across empty rows. -/
theorem incidence_support (rows : List (List ℕ)) :
    (Rank.withRank (Emit.pairs rows 0)).map Prod.swap =
      edges (LatePublicSparseErasure.supports id rows rows.length) := by
  simpa [Packing.Matrix.incidences] using
    (SparseRecordEncoder.encoder_matrix Function.injective_id rows)


/-- The solver's precise matrix on the decoded ledger. Empty rows remain
in its row index, and the columns are the ranked distinct keys. -/
@[expose] def rowMount (rows : List (List ℕ)) :=
  BitSparseLiveReserve.fromSupports (LatePublicSparseErasure.supports id rows rows.length)

private theorem rowProper (rows : List (List ℕ)) (sorted : ∀ row ∈ rows, row.Pairwise (· < ·)) :
    Pick.Live.Proper (rowMount rows) := by
  refine ⟨fun i => ?_, rfl⟩
  rw [rowMount, BitSparseLiveReserve.fromSupports, BitSparseIndexed.get_tabulate]
  exact Pick.Live.unique_supports Function.injective_id rows
    (fun row h => (sorted row h).imp Nat.ne_of_lt) i

def rowPattern (rows : List (List ℕ)) (sorted : ∀ row ∈ rows, row.Pairwise (· < ·)) :=
  Pick.Live.pattern (rowMount rows) (rowProper rows sorted)

theorem rowPattern_edges (rows : List (List ℕ)) (sorted : ∀ row ∈ rows, row.Pairwise (· < ·)) :
    (Rank.withRank (Emit.pairs rows 0)).map Prod.swap = edges (front (rowPattern rows sorted)).get := by
  rw [rowPattern, Pick.Live.forward, rowMount, BitSparseLiveReserve.fromSupports]
  exact (incidence_support rows).trans
    (congrArg edges (funext (BitSparseIndexed.get_tabulate _))).symm

theorem rowPattern_fit (rows : List (List ℕ)) :
    rows.length ≤ 2 ^ MaterializedRecordEncoder.width rows ∧
    (LatePublicSparseErasure.keys id rows).length ≤ 2 ^ MaterializedRecordEncoder.width rows := by
  have room := Emit.room rows
  have index := Packing.Matrix.index Function.injective_id rows
  simp [Packing.Matrix.incidences] at index
  have bound := Rank.order_le (Emit.fits rows)
  rw [index] at bound
  change rows.length ≤ 2 ^ Emit.space rows.length (Survey.largest rows) ∧
    (LatePublicSparseErasure.keys id rows).length ≤ 2 ^ Emit.space rows.length (Survey.largest rows)
  omega


/-- These are the two cells consumed by the reconstruction selector. -/
theorem reply_slots {R C : Type} [Fintype R] [Fintype C]
    {matrix : Matrix R C (ZMod 2)} (P : Pattern matrix) (mark : R) (w : ℕ)
    (coins : Law.Input (Fintype.card R) (Fintype.card C) (width (Fintype.card R))) :
    let t := Law.seeds (AutoField.seed mark) P coins
    let reply := (canonical (AutoField.seed mark) P mark t).reply
    let v := Pipeline.after (AutoField.seed mark) P mark t w
    v (.inl (.inr .ans)) = Validate.binary w reply ∧
      v (.inl (.inr .status)) = [.bit reply.isSome] := ⟨rfl, rfl⟩

/-- A return value in the solver's canonical answer slot is a dependency
of the supplied matrix and has a nonzero marked coordinate. -/
theorem reply_sound {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    {matrix : Matrix R C (ZMod 2)} (P : Pattern matrix) (mark : R)
    (coins : Law.Input (Fintype.card R) (Fintype.card C) (width (Fintype.card R)))
    {reply : List (ℕ × ZMod 2)}
    (hit : (canonical (AutoField.seed mark) P mark (Law.seeds (AutoField.seed mark) P coins)).reply = some reply) :
    ∃ dependency : R → ZMod 2, dependency mark = 1 ∧ matrix.transpose.mulVec dependency = 0 ∧
      coordinates (dependency ∘ P.rowOrder.symm) = reply :=
  MultiFieldSparseTrial.canonical_marked_dependency P (AutoField.seed mark)
    (SparseSolverField.width_pos (Fintype.card_pos_iff.mpr ⟨mark⟩)) mark _ hit


/-- On a fixed feasible mark, an exact fair physical packet gives the
printed failure count for the status cell of the same solver. -/
theorem physical_packet_failure {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    {matrix : Matrix R C (ZMod 2)} (P : Pattern matrix) (mark : R) (w : ℕ)
    (feasible : RetainedPivotMarkCore.Feasible matrix mark) :
    let n := Law.size (Fintype.card R) (Fintype.card C) (width (Fintype.card R))
    (16 * Fintype.card R) * (SparseFiniteSolver.events (fun t : LiteralSparseFair.Raw n =>
      Pipeline.after (AutoField.seed mark) P mark (Law.rawSeeds (AutoField.seed mark) P t) w
        (.inl (.inr .status)) = [.bit false])).card ≤ 2 ^ n := by
  intro n
  let s := AutoField.seed mark
  have event_eq : (SparseFiniteSolver.events (fun t : LiteralSparseFair.Raw n =>
      Pipeline.after s P mark (Law.rawSeeds s P t) w (.inl (.inr .status)) = [.bit false])) =
      SparseFiniteSolver.events (fun t : LiteralSparseFair.Raw n =>
        (canonical s P mark (Law.rawSeeds s P t)).reply = none) := by
    ext t
    simp only [SparseFiniteSolver.mem_events]
    let reply := (canonical s P mark (Law.rawSeeds s P t)).reply
    change ([Cell.bit reply.isSome] = [.bit false]) ↔ reply = none
    cases reply <;> simp
  rw [event_eq]
  exact Law.raw_failure s P mark feasible

end
end LedgerWiedemannCm

#print axioms LedgerWiedemannCm.exec
#print axioms LedgerWiedemannCm.rowPattern_edges
#print axioms LedgerWiedemannCm.reply_sound

#print axioms LedgerWiedemannCm.physical_packet_failure
