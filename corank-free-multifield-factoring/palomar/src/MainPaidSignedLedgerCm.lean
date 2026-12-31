/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainPaidSignedRowCm
public import InitialMainSignedLedgerCm
public import Batteries.Tactic.OpenPrivate
import all InitialMainSignedLedgerCm
public import CappedPrivateDescendantWalkCm
import all CappedPrivateDescendantWalkCm
public import CappedPrivateDescendantBatchCm
import all CappedPrivateDescendantBatchCm

public section

/-! Preserve the actual signed-row ledger, original ordinals, and
reached factor replies while recording the new per-row paid work. -/
noncomputable section
namespace MainPaidSignedLedgerCm

open BitTape BitXCode BitYCost
open BitTape.Packing (batch)
open BitTape.Packing.Queue (Reg place invoke callback)
open TreeIO (width)
open CappedPrivateDescendantSlotCm (Row result)
open CappedPrivateDescendantWalkCm (Trace context source receipt)
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open BitDirectPrivateSlots (Trial primes)
open InitialMainSignedLedgerCm (ReachedRow Cap block walk)
open private prepare prepare_run lap from InitialMainSignedLedgerCm
open private advance advance_run write write_run tickPrice from CappedPrivateDescendantWalkCm
open private load walkLink from CappedPrivateDescendantBatchCm

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 6200000

variable {N : ℕ}

def lapPrice (occurrence : ℕ) (field ctx : T) (lo hi i Q r C W fare : ℕ)
    (row : Row N) (o : Outcome N Records) : ℕ :=
  let c := context N lo hi ctx i
  let printed := InitialMainSignedRowCm.output occurrence lo hi i row (result Q r row o)
  (2*width row.archive+2*width c+4) + 1 +
    TreeIO.bill (prepare occurrence) (.pair c row.archive)
      (InitialMainSignedReachedCm.input occurrence lo hi ctx i row) true 45 + 1 +
    MainPaidSignedRowCm.price ctx field occurrence lo hi Q r C W fare i row o + 1 +
    (width printed+1) + 1 + tickPrice lo hi N i ctx

private theorem lap_run {P : Draw.Block Pair.Port} {src : Trial N}
    (occurrence : ℕ) (field ctx : T) (lo hi i Q r C W fare : ℕ)
    (row : Row N) (rest : List (Row N)) (ledger : List Cell)
    (pos : 0 < N) (fits : row.original.endpoint.a ≤ N)
    (fieldRead : Call field ctx (.pair (num Q) (num r)) C)
    (serve : MainPaidFactorScanCm.Served P ctx N W fare src)
    {coins tail : List Bool} {o : Outcome N Records}
    (reached : primes src row.factors coins = some (o, tail)) :
    ∃ used, coins=used++tail ∧
      (lap occurrence P field).Exec (place (context N lo hi ctx i) (source (row::rest)) ledger)
        (place (context N lo hi ctx (i+1)) (source rest)
          ((Packing.segment (InitialMainSignedRowCm.output occurrence lo hi i row (result Q r row o))).reverse ++ ledger))
        used (lapPrice occurrence field ctx lo hi i Q r C W fare row o) := by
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
    MainPaidSignedRowCm.run field ctx occurrence lo hi Q r C W fare i row pos fits fieldRead serve reached
  have checked := callback.drawRun ran (m := invoke c todo ledger request true)
    (s := invoke c todo ledger printed false)
    (by intro j; cases j <;> rfl) (by intro j; cases j <;> rfl)
    (by intro j h; cases j <;> first | rfl | cases h)
  have saved := write_run c printed todo ledger
  have advanced := advance_run lo hi N i ctx todo nextLedger
  refine ⟨used, suffix, ?_⟩
  simpa only [lap, lapPrice, List.nil_append, List.append_nil, source, batch, List.flatMap_cons,
    c, todo, printed, nextLedger] using ((((read.draw.seq formatted.draw).seq checked).seq saved.draw).seq advanced.draw)

theorem lap_price_split (occurrence : ℕ) (field ctx : T) (lo hi i Q r C W fare : ℕ)
    (row : Row N) (answer : Outcome N Records) :
    lapPrice occurrence field ctx lo hi i Q r C W fare row answer =
      lapPrice occurrence field ctx lo hi i Q r C W 0 row answer + row.factors.length * fare := by
  dsimp only [lapPrice]
  rw [MainPaidSignedRowCm.price_split ctx field occurrence lo hi Q r C W fare i]
  omega

def PaidRow (occurrence : ℕ) (field ctx : T) (lo hi Q r C W fare : ℕ) (src : Trial N)
    (data : ReachedRow N) : Prop :=
  ∃ (answer : Outcome N Records) (coins tail : List Bool),
    primes src data.row.factors coins = some (answer,tail) ∧
    data.row.original.endpoint.a ≤ N ∧ data.answer = result Q r data.row answer ∧
    data.work = lapPrice occurrence field ctx lo hi data.index Q r C W fare data.row answer + 2

/-- The actual reached callback trace supplies both the signed ledger
and its original descendant receipt stream. -/
theorem walked {P : Draw.Block Pair.Port} {src : Trial N}
    (occurrence : ℕ) (field ctx : T) (lo hi Q r C W fare : ℕ) (pos : 0<N)
    (fieldRead : Call field ctx (.pair (num Q) (num r)) C)
    (serve : MainPaidFactorScanCm.Served P ctx N W fare src)
    {i : ℕ} {rows : List (Row N)} {receipts : List T} {coins tail : List Bool} {work : ℕ}
    (trace : Trace field ctx lo hi Q r C W src i rows receipts coins tail work) (ledger : List Cell) :
    ∃ (completed : List (ReachedRow N)) (used : List Bool),
      completed.map ReachedRow.row = rows ∧
      completed.map ReachedRow.index = List.range' i rows.length ∧
      completed.map (ReachedRow.receipt lo hi) = receipts ∧
      (∀ data ∈ completed, PaidRow occurrence field ctx lo hi Q r C W fare src data) ∧
      coins=used++tail ∧
      (walk occurrence P field).Exec (place (context N lo hi ctx i) (source rows) ledger)
        (place (context N lo hi ctx (i+rows.length)) []
          ((batch (ReachedRow.output occurrence lo hi) completed).reverse ++ ledger))
        used ((completed.map ReachedRow.work).sum+1) := by
  suffices runs : ∀ ledger, ∃ (completed : List (ReachedRow N)) (used : List Bool),
      completed.map ReachedRow.row = rows ∧
      completed.map ReachedRow.index = List.range' i rows.length ∧
      completed.map (ReachedRow.receipt lo hi) = receipts ∧
      (∀ data ∈ completed, PaidRow occurrence field ctx lo hi Q r C W fare src data) ∧
      coins=used++tail ∧
      (lap occurrence P field).Travel Reg.src (place (context N lo hi ctx i) (source rows) ledger)
        (place (context N lo hi ctx (i+rows.length)) []
          ((batch (ReachedRow.output occurrence lo hi) completed).reverse ++ ledger))
        used (completed.map ReachedRow.work).sum by
    obtain ⟨completed, used, rows, indices, rest, measured, same, ran⟩ := runs ledger
    exact ⟨completed, used, rows, indices, rest, measured, same, ran.exit rfl⟩
  induction trace with
  | done i tail =>
    intro ledger
    exact ⟨[], [], rfl, rfl, rfl, by simp, rfl, Draw.Runs.refl _ _⟩
  | @next i row rest receipts coins middle tail o later fits hit trace ih =>
    intro ledger
    let actual : ReachedRow N := ⟨i, row, result Q r row o,
      lapPrice occurrence field ctx lo hi i Q r C W fare row o + 2⟩
    obtain ⟨used, initial, first⟩ :=
      lap_run occurrence field ctx lo hi i Q r C W fare row rest ledger pos fits fieldRead serve hit
    obtain ⟨completed, after, found, order, paired, measured, suffix, ran⟩ :=
      ih ((Packing.segment (actual.output occurrence lo hi)).reverse ++ ledger)
    have active : (place (context N lo hi ctx i) (source (row::rest)) ledger) Reg.src ≠ [] := by
      change Packing.segment row.archive ++ source rest ≠ []
      simp [Packing.segment]
    have joined := (first.travel (i:=Reg.src) active).trans ran
    refine ⟨actual::completed, used++after, ?_, ?_, ?_, ?_, by rw [initial, suffix, List.append_assoc], ?_⟩
    · simp only [List.map_cons, actual, found]
    · simp only [List.map_cons, actual, order, List.length_cons, List.range'_succ]
    · simp only [List.map_cons, actual, paired, ReachedRow.receipt, receipt]
    · intro data member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨o,coins,middle,hit,fits,rfl,rfl⟩
      · exact measured data later
    · simpa only [source, batch, List.flatMap_cons, List.reverse_append, List.append_assoc, List.length_cons,
        List.map_cons, List.sum_cons, actual, ReachedRow.output, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using joined

theorem run {P : Draw.Block Pair.Port} {src : Trial N} (m : Store Cap Cell)
    (occurrence : ℕ) (field ctx : T) (lo hi Q r C W fare : ℕ) (pos : 0<N)
    (fieldRead : Call field ctx (.pair (num Q) (num r)) C)
    (serve : MainPaidFactorScanCm.Served P ctx N W fare src)
    {i : ℕ} {rows : List (Row N)} {receipts : List T} {coins tail : List Bool} {work : ℕ}
    (trace : Trace field ctx lo hi Q r C W src i rows receipts coins tail work) (ledger : List Cell)
    (saved : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rows.map fun row => FullPrivateParityCm.augmented row.retained)).reverse) :
    ∃ (completed : List (ReachedRow N)) (used : List Bool),
      completed.map ReachedRow.row = rows ∧
      completed.map ReachedRow.index = List.range' i rows.length ∧
      completed.map (ReachedRow.receipt lo hi) = receipts ∧
      (∀ data ∈ completed, PaidRow occurrence field ctx lo hi Q r C W fare src data) ∧
      coins=used++tail ∧
      (block occurrence P field).Exec (CappedPrivateDescendantBatchCm.input m N lo hi ctx i ledger)
        (CappedPrivateDescendantBatchCm.output m N lo hi ctx (i+rows.length)
          ((batch (ReachedRow.output occurrence lo hi) completed).reverse ++ ledger))
        used (CappedPrivateDescendantBatchCm.loadPrice rows + 1 + ((completed.map ReachedRow.work).sum+1)) := by
  have opened := load m lo hi ctx i rows ledger saved
  obtain ⟨completed, used, aligned, ordered, reported, measured, suffix, walked⟩ :=
    walked occurrence field ctx lo hi Q r C W fare pos fieldRead serve trace ledger
  have run := walkLink.drawRun walked
    (m := CappedPrivateDescendantBatchCm.bank m (place (context N lo hi ctx i) (source rows) ledger) [])
    (s := CappedPrivateDescendantBatchCm.output m N lo hi ctx (i+rows.length)
      ((batch (ReachedRow.output occurrence lo hi) completed).reverse ++ ledger))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | u)) h
      · rfl
      · cases h
      · cases u; rfl)
  exact ⟨completed, used, aligned, ordered, reported, measured, suffix,
    by simpa only [InitialMainSignedLedgerCm.block, List.nil_append] using opened.draw.seq run⟩

private theorem sum_per_row (xs : List (ReachedRow N)) (budget : ℕ)
    (fits : ∀ row ∈ xs,row.work ≤ budget) :
    (xs.map ReachedRow.work).sum ≤ xs.length * budget := by
  induction xs with
  | nil => simp
  | cons row rest ih =>
    have first := fits row List.mem_cons_self
    have tail := ih (fun y member => fits y (List.mem_cons_of_mem _ member))
    change row.work+(rest.map ReachedRow.work).sum ≤ (rest.length+1)*budget
    rw [Nat.add_mul,Nat.one_mul]
    exact (Nat.add_le_add first tail).trans_eq (Nat.add_comm _ _)

theorem work_bound (occurrence : ℕ) (field ctx : T) (lo hi Q r C W fare overhead : ℕ)
    (src : Trial N) (completed : List (ReachedRow N))
    (logged : ∀ data ∈ completed, PaidRow occurrence field ctx lo hi Q r C W fare src data)
    (localFits : ∀ data ∈ completed, ∀ {answer coins tail},
      primes src data.row.factors coins = some (answer,tail) →
      lapPrice occurrence field ctx lo hi data.index Q r C W 0 data.row answer + 2 ≤ overhead) :
    (completed.map ReachedRow.work).sum ≤ completed.length * (overhead + N.size*fare) := by
  apply sum_per_row
  intro data member
  obtain ⟨answer,coins,tail,read,fits,_,bill⟩ := logged data member
  have norm : SmallPart.value data.row.factors ≤ N := data.row.norm.symm ▸ fits
  have count : data.row.factors.length ≤ N.size := by
    simpa only [List.length_nil, Nat.add_zero] using (BitTape.Private.FactorScan.first data.row.legal norm W).size
  have paid := Nat.mul_le_mul_right fare count
  have static := localFits data member read
  rw [bill,lap_price_split]
  omega

section Rates
open Filter BitYBackend

def envelope (load count overhead width fare : ℕ) :=
  load + count*(overhead+width*fare) + 2

theorem envelope_rate {X : ℕ → Type} {a b : ℝ} {load count overhead width fare : Cost X}
    (loaded : Rate a load) (rows : Rate a count) (localWork : Rate 0 overhead)
    (factorCount : Rate 0 width) (callbackWork : Rate b fare) :
    Rate (a+b) (fun N x => envelope (load N x) (count N x) (overhead N x) (width N x) (fare N x)) := by
  have perRow := (localWork.widen callbackWork.sign).add (factorCount.left callbackWork)
  have setup := loaded.widen (le_add_of_nonneg_right callbackWork.sign)
  exact ((setup.add (rows.mul perRow)).add ((Rate.c 2).widen (add_nonneg rows.sign callbackWork.sign)))

end Rates

end MainPaidSignedLedgerCm

#print axioms MainPaidSignedLedgerCm.lap_price_split
#print axioms MainPaidSignedLedgerCm.walked
#print axioms MainPaidSignedLedgerCm.run
#print axioms MainPaidSignedLedgerCm.work_bound
#print axioms MainPaidSignedLedgerCm.envelope_rate
