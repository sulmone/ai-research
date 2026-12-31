module

public import MaterializedLedgerDecode
public import MaterializedRecordEncoder
public import BitTapeOrderProduct
public import OrderedProductRecovery
public import BitTapeSubcall
import all BitTapeOrderProduct
import all BitTapeSubcall

public section

/-! Hand the physically decoded ledger to the sparse record encoder
or to the ordered-product consumer on its own tape. -/
namespace LedgerBatchFeed

open BitTape

private def codecLink {I : Type} [DecidableEq I] (sink : I) :
    Link MaterializedLedgerDecode.Tape (Option I) where
  toSlot | .source => some none | .output => some (some sink) | _ => none
  fromSlot
    | none => some .source
    | some i => if i = sink then some .output else none
  forward := by intro i j h; cases i <;> cases h <;> simp
  backward := by
    intro j i h
    cases j with
    | none => cases h; rfl
    | some j =>
      by_cases same : j = sink
      · subst j
        simp only [ite_true, Option.some.injEq] at h
        subst i
        rfl
      · simp [same] at h

private def consumeLink (I : Type) : Link I (Option I) where
  toSlot i := some (some i)
  fromSlot := id
  forward := by intro i j h; cases h; rfl
  backward := by
    intro j i h
    cases j with
    | none => cases h
    | some _ => cases h; rfl

@[expose] def store {I : Type} (ledger : List Cell) (localTapes : Store I Cell) : Store (Option I) Cell
  | none => ledger
  | some i => localTapes i

def feed {I : Type} [Fintype I] [DecidableEq I] (sink : I) (consume : Block I) :
    Block (Option I) :=
  ((codecLink sink).call MaterializedLedgerDecode.rule .start .done MaterializedLedgerDecode.stopped).seq
    ((consumeLink I).subcall consume)

theorem feed_exec {I : Type} [Fintype I] [DecidableEq I] (sink : I) (consume : Block I)
    (w : ℕ) (records : List (ℕ × List Cell)) {initial prepared finished : Store I Cell}
    (blank : initial sink = []) (payload : prepared sink = records.flatMap Prod.snd)
    (same : ∀ i, i ≠ sink → initial i = prepared i)
    {fee : ℕ} (used : consume.Exec prepared finished fee) :
    (feed sink consume).Exec (store (MaterializedLedgerDecode.frame w records) initial)
      (store [] finished) (MaterializedLedgerDecode.steps w records + 1 + fee) := by
  have read := (codecLink sink).invoke MaterializedLedgerDecode.stopped
    (MaterializedLedgerDecode.run w records)
    (m := store (MaterializedLedgerDecode.frame w records) initial) (s := store [] prepared)
    (by intro i; cases i <;> first | rfl | exact blank.symm)
    (by intro i; cases i <;> first | rfl | exact payload.symm)
    (by
      intro j h
      cases j with
      | none => cases h
      | some j =>
        apply same
        intro eq
        subst j
        simp [codecLink] at h)
  have use := (consumeLink I).subrun used
    (m := store [] prepared) (s := store [] finished)
    (by intro i; rfl) (by intro i; rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  exact read.seq use

noncomputable def sparse := feed (some SparseRecordEncoder.Tape.forward) MaterializedRecordEncoder.block

theorem sparse_exec (w : ℕ) (records : List (ℕ × List Cell)) (rows : List (List ℕ))
    (serialized : records.flatMap Prod.snd = Packing.Survey.records rows 0)
    (sorted : ∀ row ∈ rows, row.Pairwise (· < ·)) :
    let u := MaterializedRecordEncoder.width rows
    let es := Packing.Emit.pairs rows 0
    let header := TreeIO.tape (BitXCode.num u)
    sparse.Exec
      (store (MaterializedLedgerDecode.frame w records)
        (MaterializedRecordEncoder.bank header [] [] (Rank.zeros u)))
      (store [] (MaterializedRecordEncoder.bank header
        (SparseRecordEncoder.forward u es) (SparseRecordEncoder.backward u es)
        (Compact.bin (Rank.order es).length)))
      (MaterializedLedgerDecode.steps w records + 1 + MaterializedRecordEncoder.price rows) := by
  intro u es header
  apply feed_exec (some SparseRecordEncoder.Tape.forward) MaterializedRecordEncoder.block w records
    (prepared := MaterializedRecordEncoder.bank header (Packing.Survey.records rows 0) [] (Rank.zeros u))
  · rfl
  · exact serialized.symm
  · rintro (_ | i) unequal
    · rfl
    · cases i <;> first | rfl | exact absurd rfl unequal
  · exact MaterializedRecordEncoder.encode_records rows sorted


open LiteralPublicOrder BitPublicOrderClock
open Order.Stream (word words)

def fieldProduct : Block (Option Order.Add.Port) := feed .y Order.Stream.fold

/-- Decode a selected field ledger and multiply its coefficient words
on the production ordered-product tapes. -/
theorem fieldProduct_exec (addressWidth : ℕ) (records : List (ℕ × List Cell))
    (A : ℕ) (low seed : Word) (factors : List Word)
    (serialized : records.flatMap Prod.snd = words factors)
    (positive : 0 < low.length) (start : seed ≠ []) (nonempty : ∀ q ∈ factors, q ≠ []) :
    fieldProduct.Exec
      (store (MaterializedLedgerDecode.frame addressWidth records)
        (Order.Add.bank (word seed) [] (word low)))
      (store [] (Order.Add.bank (word (productRun A low factors seed).1) [] (word low)))
      (MaterializedLedgerDecode.steps addressWidth records + 1 + 36 * (productRun A low factors seed).2) := by
  apply feed_exec .y Order.Stream.fold addressWidth records
    (prepared := Order.Add.bank (word seed) (words factors) (word low))
  · rfl
  · exact serialized.symm
  · intro i unequal
    cases i <;> first | rfl | exact absurd rfl unequal
  · exact Order.Stream.product_exec A low seed factors positive start nonempty

end LedgerBatchFeed

#print axioms LedgerBatchFeed.feed_exec
#print axioms LedgerBatchFeed.sparse_exec
#print axioms LedgerBatchFeed.fieldProduct_exec
