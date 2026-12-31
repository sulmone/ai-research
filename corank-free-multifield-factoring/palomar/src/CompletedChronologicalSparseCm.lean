module

public import CompletedPrivateQuotaGateCm
public import CompletedPrivateProvenanceCm
public import ChronologicalSparseCm

public section

/-! Filter the resident private ledger and launch the existing sparse
solver only after its actual retained count reaches the quota. -/
noncomputable section
namespace CompletedChronologicalSparseCm

open BitTape BitTape.PreHit.Main BitTape.Packing
open CompletedPrivatePrefixCm (Entry)
open CorrectedPrivateSurveyCm (Public table rows input row cost sortedRows)
open SparseSolverField (width)
open BitSparseCost (canonical)

set_option maxRecDepth 34000
set_option maxHeartbeats 750000

inductive Aux where
  | archive | decisions | carry | quota | ready
  deriving DecidableEq

@[expose] instance : Fintype Aux :=
  ⟨{.archive, .decisions, .carry, .quota, .ready}, by intro i; cases i <;> simp⟩

abbrev Tape := ChronologicalSparseCm.Tape ⊕ Aux

@[expose] def bank (m : Store ChronologicalSparseCm.Tape Cell)
    (archive decisions carry quota ready : List Cell) : Store Tape Cell
  | .inl i => m i
  | .inr .archive => archive
  | .inr .decisions => decisions
  | .inr .carry => carry
  | .inr .quota => quota
  | .inr .ready => ready

@[expose] def ledger : Tape := .inl (.inr ())
@[expose] def count : Tape := .inl (.inl (.inl (.inr false)))

private def gateLink : Link CompletedPrivateQuotaGateCm.Tape Tape where
  toSlot
    | .inl .resident => some ledger
    | .inl .archive => some (.inr .archive)
    | .inl .completion => some (.inr .decisions)
    | .inl .count => some count
    | .inl .carry => some (.inr .carry)
    | .inr false => some (.inr .quota)
    | .inr true => some (.inr .ready)
  fromSlot
    | .inl (.inr ()) => some (.inl .resident)
    | .inl (.inl (.inl (.inr false))) => some (.inl .count)
    | .inr .archive => some (.inl .archive)
    | .inr .decisions => some (.inl .completion)
    | .inr .carry => some (.inl .carry)
    | .inr .quota => some (.inr false)
    | .inr .ready => some (.inr true)
    | _ => none
  forward := by rintro (i|b) j h <;> first | cases i <;> cases h <;> rfl | cases b <;> cases h <;> rfl
  backward := by
    rintro ((((_|b)|_)|u)|a) j h
    · cases h
    · cases b <;> cases h
      rfl
    · cases h
    · cases u
      cases h
      rfl
    · cases a <;> cases h <;> rfl

private def sparseLink : Link ChronologicalSparseCm.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

@[expose] def waiting (privateRows : List CompletedPrivatePrefixCm.Row) (publicRows : List Public)
    (decisions quota : List Cell) :=
  bank (ChronologicalSparseCm.bank (ChronologicalSparseCm.inputBase (publicRows.map Sum.inr) 0) []
    (ChronologicalPrivateSlotCm.privateStream privateRows).reverse) [] decisions [] quota []

@[expose] def start (entries : List Entry) (publicRows : List Public) (q : ℕ) :=
  waiting (CompletedPrivatePrefixCm.allRows entries) publicRows
    (CompletedPrivatePrefixCm.decisionBits entries) (Compact.bin q)

@[expose] def prepared (privateRows : List CompletedPrivatePrefixCm.Row) (publicRows : List Public) (q : ℕ) :=
  bank (ChronologicalSparseCm.start privateRows publicRows) [] [] [] []
    (Compact.bin (decide (q ≤ privateRows.length)).toNat)

@[expose] def done (m : Store ChronologicalSparseCm.Tape Cell) := bank m [] [] [] [] [.bit true]

@[expose] def answer : Tape := .inl (.inl (.inl CorrectedPrefixSolveCm.answer))
@[expose] def status : Tape := .inl (.inl (.inl CorrectedPrefixSolveCm.status))

@[expose] def reachesQuota (v : View Tape Cell) := v (.inr .ready) == some (.bit true)
private def wait : Draw.Block Tape := (Order.Control.one (fun (_ : View Tape Cell) _ => .stay)).draw

def prepare := gateLink.drawSub CompletedPrivateQuotaGateCm.block
def solve := sparseLink.drawSub ChronologicalSparseCm.block
def select := Draw.Block.choose reachesQuota solve wait
def block := prepare.seq select

@[expose] def preparePrice (entries : List Entry) (q : ℕ) :=
  CompletedPrivatePrefixCm.price entries + 1 +
    CompletedPrivateQuotaGateCm.price (CompletedPrivatePrefixCm.retained entries).length q

@[expose] def price (entries : List Entry) (qs : List Public) (limit q : ℕ) :=
  preparePrice entries q + 1 + (ChronologicalSparseCm.price (CompletedPrivatePrefixCm.retained entries) qs limit + 2)

theorem prepare_exec (entries : List Entry) (qs : List Public) (q : ℕ) :
    prepare.Exec (start entries qs q) (prepared (CompletedPrivatePrefixCm.retained entries) qs q)
      [] (preparePrice entries q) := by
  apply gateLink.drawRun (CompletedPrivateQuotaGateCm.exec entries q)
  · rintro (i|b)
    · cases i <;> rfl
    · cases b <;> rfl
  · rintro (i|b)
    · cases i <;> rfl
    · cases b <;> rfl
  · rintro ((((p|b)|_)|u)|a) h
    · cases p <;> rfl
    · cases b <;> first | rfl | cases h
    · rfl
    · cases u
      cases h
    · cases a <;> cases h

theorem prepared_count (ps : List CompletedPrivatePrefixCm.Row) (qs : List Public) (q : ℕ) :
    prepared ps qs q count = Compact.bin ps.length := by rfl

theorem prepared_ledger (ps : List CompletedPrivatePrefixCm.Row) (qs : List Public) (q : ℕ) :
    prepared ps qs q ledger = (ChronologicalPrivateSlotCm.privateStream ps).reverse := by rfl

theorem reached_quota (ps : List CompletedPrivatePrefixCm.Row) (qs : List Public) (q : ℕ) :
    reachesQuota (peek (prepared ps qs q)) = decide (q ≤ ps.length) := by
  by_cases h : q ≤ ps.length
  · simp only [prepared, decide_eq_true h]
    rfl
  · simp only [prepared, decide_eq_false h]
    rfl

theorem select_exec {ps : List CompletedPrivatePrefixCm.Row} {qs : List Public} {q : ℕ}
    {after : Store ChronologicalSparseCm.Tape Cell} {coins : List Bool} {work : ℕ}
    (enough : q ≤ ps.length)
    (ran : ChronologicalSparseCm.block.Exec (ChronologicalSparseCm.start ps qs) after coins work) :
    select.Exec (prepared ps qs q) (done after) coins (work + 2) := by
  have observed : reachesQuota (peek (prepared ps qs q)) = true := by
    rw [reached_quota, decide_eq_true enough]
  have mounted := sparseLink.drawRun ran (m := prepared ps qs q) (s := done after)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|a) absent
      · cases absent
      · cases a <;> simp only [prepared, done, bank, decide_eq_true enough]
        rfl)
  exact Draw.Block.choose_yes (cond := reachesQuota) (D := wait) observed mounted

theorem reject (entries : List Entry) (qs : List Public) (q : ℕ)
    (short : (CompletedPrivatePrefixCm.retained entries).length < q) :
    block.Exec (start entries qs q) (prepared (CompletedPrivatePrefixCm.retained entries) qs q)
      [] (preparePrice entries q + 1 + (1 + 2)) := by
  let parsed := prepared (CompletedPrivatePrefixCm.retained entries) qs q
  have off : reachesQuota (peek parsed) = false := by rw [reached_quota, decide_eq_false (Nat.not_le_of_lt short)]
  have idle : wait.Exec parsed parsed [] 1 := (Order.Control.exec _ _ _ (fun _ => rfl)).draw
  have bypass := Draw.Block.choose_no (P := solve) (cond := reachesQuota) off idle
  exact (prepare_exec entries qs q).seq bypass

theorem prefix_fit (ps : List CompletedPrivatePrefixCm.Row) (qs : List Public) :
    ps.length ≤ (rows (table ps qs)).length := by
  simp [rows, table]

/-- The measured private count selects the same width, mark and reply
as the literal sparse solver on the completed prefix and all public rows. -/
theorem run (entries : List Entry) (qs : List Public) (limit q : ℕ)
    (positive : 0 < q) (enough : q ≤ (CompletedPrivatePrefixCm.retained entries).length)
    (context : 0 < limit) (countFit : (table (CompletedPrivatePrefixCm.retained entries) qs).length.size ≤ limit)
    (localFits : ∀ req ∈ table (CompletedPrivatePrefixCm.retained entries) qs,
      TreeIO.width (input req) ≤ limit ∧ Survey.wr (row req) ≤ limit ∧ cost req ≤ limit)
    (stream : Stream) (cursor : ℕ) :
    let ps := CompletedPrivatePrefixCm.retained entries
    let matrix := rows (table ps qs)
    let w := MaterializedRecordEncoder.width matrix
    let n := Fintype.card (Fin matrix.length)
    let cols := Fintype.card (Fin (LatePublicSparseErasure.keys id matrix).length)
    let packet := Packet.sample ps.length.log2 n cols (width n) stream cursor
    let P := LedgerWiedemannCm.rowPattern matrix (sortedRows (table ps qs))
    let mark := PrivatePrefixSparseCm.mark P (positive.trans_le enough) (prefix_fit ps qs) packet.1
    let seed := AutoField.seed mark
    let vs := Law.seeds seed P ((), packet.2)
    let ans := (canonical seed P mark vs).reply
    ∃ after, block.Exec (start entries qs q) (done after) (LiteralSparsePacket.write packet) (price entries qs limit q) ∧
      Draw.Covers stream cursor (LiteralSparsePacket.write packet) ∧
      (P.rowOrder mark).val = KalaiExactCoin.value _ packet.1 ∧
      (P.rowOrder mark).val < ps.length ∧
      done after answer = Validate.binary w ans ∧ done after status = [.bit ans.isSome] := by
  intro ps matrix w n cols packet P mark seed vs ans
  obtain ⟨after, ran, covers, reply, flag⟩ := ChronologicalSparseCm.run ps qs limit
    (positive.trans_le enough) (prefix_fit ps qs) context countFit localFits stream cursor
  have selected := select_exec (q := q) enough ran
  have reached := (prepare_exec entries qs q).seq selected
  refine ⟨after, ?_, covers, PrivatePrefixSparseCm.mark_address P _ _ packet.1,
    PrivatePrefixSparseCm.mark_private P _ _ packet.1, reply, flag⟩
  simpa only [block, price, List.nil_append] using reached

end CompletedChronologicalSparseCm

#print axioms CompletedChronologicalSparseCm.prepare_exec
#print axioms CompletedChronologicalSparseCm.reject
#print axioms CompletedChronologicalSparseCm.run
