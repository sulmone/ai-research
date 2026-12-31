module

public import InitialMainSignedReachedCm
public import CappedPrivateDescendantBatchCm
public import Batteries.Tactic.OpenPrivate
public import CappedPrivateDescendantSlotCm
import all CappedPrivateDescendantBatchCm
public import CappedPrivateDescendantWalkCm
import all CappedPrivateDescendantWalkCm

public section

/-! Walk the accepted private ledger in order, returning signed rows
with the original class row and exact reached descendant receipt. -/
noncomputable section
namespace InitialMainSignedLedgerCm

open BitTape BitXCode BitYCost
open BitTape.Packing (batch)
open BitTape.Packing.Queue (Reg place invoke callback)
open BitTape.TreeIO (width)
open CappedPrivateDescendantSlotCm (Row result)
open CappedPrivateDescendantWalkCm (Trace context source receipt)
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open BitDirectPrivateSlots (Trial primes)
open private advance advance_run write write_run tickPrice from CappedPrivateDescendantWalkCm
open private load copy rotate walkLink from CappedPrivateDescendantBatchCm

set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000

variable {N : ℕ}

structure ReachedRow (N : ℕ) where
  index : ℕ
  row : Row N
  answer : Outcome N Records
  work : ℕ

@[expose] def ReachedRow.receipt (lo hi : ℕ) (r : ReachedRow N) : T :=
  PrivateDescendantTagsCm.output lo hi r.index r.answer

@[expose] def ReachedRow.output (occurrence lo hi : ℕ) (r : ReachedRow N) : T :=
  InitialMainSignedRowCm.output occurrence lo hi r.index r.row r.answer

@[expose] def ReachedRow.sparse (occurrence : ℕ) (r : ReachedRow N) :
    Option InitialMainSignedRowCm.SignedRow :=
  match r.answer with
  | .row rs => some (InitialMainSignedRowCm.signedRow occurrence r.index rs)
  | _ => none

private def prepare (occurrence : ℕ) : T :=
  let c := T.arg.fst
  let slot := c.fst.mk (c.snd.fst.mk T.arg.snd)
  let initial := (T.literal (num occurrence)).mk (c.snd.snd.mk slot)
  .pair (initial.mk (.literal (.bit true))) .nil

private theorem prepare_run (occurrence lo hi : ℕ) (ctx : T) (i : ℕ) (row : Row N) :
    Call (prepare occurrence) (.pair (context N lo hi ctx i) row.archive)
      (.pair (InitialMainSignedReachedCm.input occurrence lo hi ctx i row) (.bit true)) 45 := by
  apply Call.body
  let block := T.pair (context N lo hi ctx i) row.archive
  have a : Within .arg (.pair block (prepare occurrence)) block 2 := Within.arg
  have c := a.left
  have slot := c.left.mk (c.right.left.mk a.right)
  exact (((Within.literal (y:=num occurrence)).mk (c.right.right.mk slot)).mk
    Within.literal).mono (by decide)

private def lap (occurrence : ℕ) (P : Draw.Block Pair.Port) (field : T) :=
  ((((BitTape.Packing.Queue.Read.block.draw.seq (callback.subcall (TreeIO.body (prepare occurrence))).draw).seq
    (callback.drawSub (InitialMainSignedReachedCm.block P field))).seq write.draw).seq advance.draw)

def walk (occurrence : ℕ) (P : Draw.Block Pair.Port) (field : T) :=
  (lap occurrence P field).again Reg.src

def lapPrice (occurrence : ℕ) (field ctx : T) (lo hi i Q r C W : ℕ)
    (row : Row N) (o : Outcome N Records) : ℕ :=
  let c := context N lo hi ctx i
  let printed := InitialMainSignedRowCm.output occurrence lo hi i row (result Q r row o)
  (2*width row.archive+2*width c+4) + 1 +
    TreeIO.bill (prepare occurrence) (.pair c row.archive)
      (InitialMainSignedReachedCm.input occurrence lo hi ctx i row) true 45 + 1 +
    InitialMainSignedReachedCm.price ctx field occurrence lo hi Q r C W i row o + 1 +
    (width printed+1) + 1 + tickPrice lo hi N i ctx

private theorem lap_run {P : Draw.Block Pair.Port} {src : Trial N}
    (occurrence : ℕ) (field ctx : T) (lo hi i Q r C W : ℕ)
    (row : Row N) (rest : List (Row N)) (ledger : List Cell)
    (pos : 0 < N) (fits : row.original.endpoint.a ≤ N)
    (fieldRead : Call field ctx (.pair (num Q) (num r)) C)
    (serve : Private.Entry.Served P ctx N W src)
    {coins tail : List Bool} {o : Outcome N Records}
    (reached : primes src row.factors coins = some (o, tail)) :
    ∃ used, coins=used++tail ∧
      (lap occurrence P field).Exec (place (context N lo hi ctx i) (source (row::rest)) ledger)
        (place (context N lo hi ctx (i+1)) (source rest)
          ((Packing.segment (InitialMainSignedRowCm.output occurrence lo hi i row (result Q r row o))).reverse ++ ledger))
        used (lapPrice occurrence field ctx lo hi i Q r C W row o) := by
  let c := context N lo hi ctx i
  let todo := source rest
  let request := InitialMainSignedReachedCm.input occurrence lo hi ctx i row
  let printed := InitialMainSignedRowCm.output occurrence lo hi i row (result Q r row o)
  let nextLedger := (Packing.segment printed).reverse ++ ledger
  have read := BitTape.Packing.Queue.Read.exec c row.archive todo ledger
  have formatted := callback.subrun (TreeIO.one (prepare_run occurrence lo hi ctx i row))
    (m := invoke c todo ledger (.pair c row.archive) true) (s := invoke c todo ledger request true)
    (by intro j; cases j <;> rfl) (by intro j; cases j <;> rfl)
    (by intro j h; cases j <;> first | rfl | cases h)
  obtain ⟨used, suffix, ran⟩ :=
    InitialMainSignedReachedCm.run field ctx occurrence lo hi Q r C W i row pos fits fieldRead serve reached
  have checked := callback.drawRun ran (m := invoke c todo ledger request true)
    (s := invoke c todo ledger printed false)
    (by intro j; cases j <;> rfl) (by intro j; cases j <;> rfl)
    (by intro j h; cases j <;> first | rfl | cases h)
  have saved := write_run c printed todo ledger
  have advanced := advance_run lo hi N i ctx todo nextLedger
  refine ⟨used, suffix, ?_⟩
  simpa only [lap, lapPrice, List.nil_append, List.append_nil, source, batch, List.flatMap_cons,
    c, todo, printed, nextLedger] using ((((read.draw.seq formatted.draw).seq checked).seq saved.draw).seq advanced.draw)

/-- The actual reached callback trace supplies both the signed ledger
and its original descendant receipt stream. -/
theorem walked {P : Draw.Block Pair.Port} {src : Trial N}
    (occurrence : ℕ) (field ctx : T) (lo hi Q r C W : ℕ) (pos : 0<N)
    (fieldRead : Call field ctx (.pair (num Q) (num r)) C)
    (serve : Private.Entry.Served P ctx N W src)
    {i : ℕ} {rows : List (Row N)} {receipts : List T} {coins tail : List Bool} {work : ℕ}
    (trace : Trace field ctx lo hi Q r C W src i rows receipts coins tail work) (ledger : List Cell) :
    ∃ (completed : List (ReachedRow N)) (used : List Bool),
      completed.map ReachedRow.row = rows ∧
      completed.map ReachedRow.index = List.range' i rows.length ∧
      completed.map (ReachedRow.receipt lo hi) = receipts ∧
      coins=used++tail ∧
      (walk occurrence P field).Exec (place (context N lo hi ctx i) (source rows) ledger)
        (place (context N lo hi ctx (i+rows.length)) []
          ((batch (ReachedRow.output occurrence lo hi) completed).reverse ++ ledger))
        used ((completed.map ReachedRow.work).sum+1) := by
  suffices runs : ∀ ledger, ∃ (completed : List (ReachedRow N)) (used : List Bool),
      completed.map ReachedRow.row = rows ∧
      completed.map ReachedRow.index = List.range' i rows.length ∧
      completed.map (ReachedRow.receipt lo hi) = receipts ∧
      coins=used++tail ∧
      (lap occurrence P field).Travel Reg.src (place (context N lo hi ctx i) (source rows) ledger)
        (place (context N lo hi ctx (i+rows.length)) []
          ((batch (ReachedRow.output occurrence lo hi) completed).reverse ++ ledger))
        used (completed.map ReachedRow.work).sum by
    obtain ⟨completed, used, rows, indices, rest, same, ran⟩ := runs ledger
    exact ⟨completed, used, rows, indices, rest, same, ran.exit rfl⟩
  induction trace with
  | done i tail =>
    intro ledger
    exact ⟨[], [], rfl, rfl, rfl, rfl, Draw.Runs.refl _ _⟩
  | @next i row rest receipts coins middle tail o later fits hit trace ih =>
    intro ledger
    let actual : ReachedRow N := ⟨i, row, result Q r row o,
      lapPrice occurrence field ctx lo hi i Q r C W row o + 2⟩
    obtain ⟨used, initial, first⟩ :=
      lap_run occurrence field ctx lo hi i Q r C W row rest ledger pos fits fieldRead serve hit
    obtain ⟨completed, after, found, order, paired, suffix, ran⟩ :=
      ih ((Packing.segment (actual.output occurrence lo hi)).reverse ++ ledger)
    have active : (place (context N lo hi ctx i) (source (row::rest)) ledger) Reg.src ≠ [] := by
      change Packing.segment row.archive ++ source rest ≠ []
      simp [Packing.segment]
    have joined := (first.travel (i:=Reg.src) active).trans ran
    refine ⟨actual::completed, used++after, ?_, ?_, ?_, by rw [initial, suffix, List.append_assoc], ?_⟩
    · simp only [List.map_cons, actual, found]
    · simp only [List.map_cons, actual, order, List.length_cons, List.range'_succ]
    · simp only [List.map_cons, actual, paired, ReachedRow.receipt, receipt]
    · simpa only [source, batch, List.flatMap_cons, List.reverse_append, List.append_assoc, List.length_cons,
        List.map_cons, List.sum_cons, actual, ReachedRow.output, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using joined

abbrev Port := CappedPrivateDescendantBatchCm.Port
abbrev Cap := CappedPrivateDescendantBatchCm.Cap

def block (occurrence : ℕ) (P : Draw.Block Pair.Port) (field : T) : Draw.Block Port :=
  (copy.seq rotate).draw.seq (walkLink.drawSub (walk occurrence P field))

theorem run {P : Draw.Block Pair.Port} {src : Trial N} (m : Store Cap Cell)
    (occurrence : ℕ) (field ctx : T) (lo hi Q r C W : ℕ) (pos : 0<N)
    (fieldRead : Call field ctx (.pair (num Q) (num r)) C)
    (serve : Private.Entry.Served P ctx N W src)
    {i : ℕ} {rows : List (Row N)} {receipts : List T} {coins tail : List Bool} {work : ℕ}
    (trace : Trace field ctx lo hi Q r C W src i rows receipts coins tail work) (ledger : List Cell)
    (saved : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rows.map fun row => FullPrivateParityCm.augmented row.retained)).reverse) :
    ∃ (completed : List (ReachedRow N)) (used : List Bool),
      completed.map ReachedRow.row = rows ∧
      completed.map ReachedRow.index = List.range' i rows.length ∧
      completed.map (ReachedRow.receipt lo hi) = receipts ∧
      coins=used++tail ∧
      (block occurrence P field).Exec (CappedPrivateDescendantBatchCm.input m N lo hi ctx i ledger)
        (CappedPrivateDescendantBatchCm.output m N lo hi ctx (i+rows.length)
          ((batch (ReachedRow.output occurrence lo hi) completed).reverse ++ ledger))
        used (CappedPrivateDescendantBatchCm.loadPrice rows + 1 + ((completed.map ReachedRow.work).sum+1)) := by
  have opened := load m lo hi ctx i rows ledger saved
  obtain ⟨completed, used, aligned, ordered, reported, suffix, walked⟩ :=
    walked occurrence field ctx lo hi Q r C W pos fieldRead serve trace ledger
  have run := walkLink.drawRun walked
    (m := CappedPrivateDescendantBatchCm.bank m (place (context N lo hi ctx i) (source rows) ledger) [])
    (s := CappedPrivateDescendantBatchCm.output m N lo hi ctx (i+rows.length)
      ((batch (ReachedRow.output occurrence lo hi) completed).reverse ++ ledger))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | u)) h
      · rfl
      · cases h
      · cases u; rfl)
  exact ⟨completed, used, aligned, ordered, reported, suffix,
    by simpa only [block, List.nil_append] using opened.draw.seq run⟩

end InitialMainSignedLedgerCm

#print axioms InitialMainSignedLedgerCm.walked
#print axioms InitialMainSignedLedgerCm.run
