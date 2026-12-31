module

public import LedgerWiedemannCm
public import BitTapeFairPacket
public import BitTapeFairPrefix
public import BitTapeCountdownMath
public import BitXCodeNatBits
import all BitTapeFairPacket
import all BitTapeFairPrefix
import all BitTapeCountdownMath
import all BitXCodeNatBits

public section

/-! The retained private prefix supplies the mark budget. The mounted
matrix and its four random solver vectors still use every row. -/
namespace PrivatePrefixSparseCm

open BitTape BitTape.PreHit.Main MeasureTheory
open SparsePrintedIteration (Pattern)
open SparseFiniteSolver (events)
open SparseSolverField (width Seed)
open SparseSequentialProducts (edges)
open BitSparseCost (front canonical)
open BitTape.Packing

variable {n : ℕ} {C : Type} [Fintype C] {A : Matrix (Fin n) C (ZMod 2)}

@[expose] def mark (P : Pattern A) {retained : ℕ} (positive : 0 < retained) (fit : retained ≤ n)
    (b : KalaiExactCoin.Word retained.log2) : Fin n :=
  P.rowOrder.symm ⟨KalaiExactCoin.value _ b, by
    have lt := (KalaiExactCoin.value_lt _ b).trans_le ((Nat.log2_self_le positive.ne').trans fit)
    simpa using lt⟩

theorem mark_address (P : Pattern A) {retained : ℕ} (positive : 0 < retained) (fit : retained ≤ n)
    (b : KalaiExactCoin.Word retained.log2) :
    (P.rowOrder (mark P positive fit b)).val = KalaiExactCoin.value _ b := by simp [mark]

theorem mark_private (P : Pattern A) {retained : ℕ} (positive : 0 < retained) (fit : retained ≤ n)
    (b : KalaiExactCoin.Word retained.log2) : (P.rowOrder (mark P positive fit b)).val < retained := by
  rw [mark_address]
  exact (KalaiExactCoin.value_lt _ b).trans_le (Nat.log2_self_le positive.ne')

private inductive ReadPC where
  | skip | count | done
  deriving DecidableEq

private instance : Fintype ReadPC := ⟨{.skip,.count,.done}, by intro i; cases i <;> simp⟩

private def readStore (count tally : List Cell) : Store Bool Cell
  | false => count
  | true => tally

private def readRule : Rule Bool Cell ReadPC
  | .skip, _ => (.count, fun b => if b then .stay else .pop)
  | .count, v =>
    match v false with
    | none => (.done, fun _ => .stay)
    | some _ => (.count, fun b => if b then .push .mark else .pop)
  | .done, _ => (.done, fun _ => .stay)

private theorem readStop : Stopped readRule .done := fun _ => rfl

private theorem countRun (xs : List Cell) (a : ℕ) :
    Runs readRule .count (readStore xs (Mark.tally a)) .done
      (readStore [] (Mark.tally (xs.length+a))) (xs.length+1) := by
  induction xs generalizing a with
  | nil =>
    rw [List.length_nil, Nat.zero_add]
    exact Runs.one rfl (by intro b; cases b <;> rfl)
  | cons x xs ih =>
    have tick : Runs readRule .count (readStore (x::xs) (Mark.tally a)) .count
        (readStore xs (Mark.tally (a+1))) 1 := Runs.one rfl (by intro b; cases b <;> rfl)
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using tick.trans (ih (a+1))

private theorem readRun {retained : ℕ} (positive : 0 < retained) :
    Runs readRule .skip (readStore (Compact.bin retained) []) .done
      (readStore [] (Mark.tally retained.log2)) (retained.size+1) := by
  have shape : Compact.bin retained = .bit (decide (retained%2=1)) :: Compact.bin (retained/2) := by
    change bits (Countdown.code retained) = _
    rw [Countdown.code_pos positive]
    rfl
  rw [shape]
  have tick : Runs readRule .skip (readStore (.bit (decide (retained%2=1))::Compact.bin (retained/2)) [])
      .count (readStore (Compact.bin (retained/2)) []) 1 :=
    Runs.one rfl (by intro b; cases b <;> rfl)
  have tail := countRun (Compact.bin (retained/2)) 0
  have len : (Compact.bin (retained/2)).length = retained.log2 := by
    rw [BitXCode.log2_half]
    simp [Compact.bin, bits, BitXHeap.encode_length]
  rw [len, Nat.add_zero] at tail
  have size := Countdown.half_size positive
  rw [← BitXCode.log2_half] at size
  exact (tick.trans tail).mono (by omega)

abbrev Tape := Option LedgerWiedemannCm.Tape

private def indexTape : LedgerWiedemannCm.Tape := .inr (.inr .index)

private def reader : Link Bool Tape where
  toSlot b := if b then some (some indexTape) else some none
  fromSlot
    | none => some false
    | some (.inr (.inr .index)) => some true
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_|(_|(_|j))) i h
    · cases h; rfl
    · cases h
    · cases h
    · cases j <;> cases h; rfl

private def backend : Link LedgerWiedemannCm.Tape Tape where
  toSlot i := some (some i)
  fromSlot := id
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

@[expose] def bank (count : List Cell) (m : Store LedgerWiedemannCm.Tape Cell) : Store Tape Cell
  | none => count
  | some i => m i

noncomputable def block : Draw.Block Tape := (reader.call readRule .skip .done readStop).draw.seq
  (backend.drawSub LedgerWiedemannCm.block)

abbrev SolverBits (n c : ℕ) := Seed.Tape (width (Fintype.card (Fin n))) (Fin (Fintype.card (Fin n))) (Fin c)

/-- Consume the binary private prefix count, the prefix mark, and then the
four full-size random vectors. The same draw continues on the fair stream. -/
theorem exec (P : Pattern A) {retained : ℕ} (positive : 0 < retained) (fit : retained ≤ n)
    (addressWidth : ℕ) (records : List (ℕ × List Cell)) (rows : List (List ℕ))
    (serialized : records.flatMap Prod.snd = Survey.records rows 0)
    (sorted : ∀ row ∈ rows, row.Pairwise (· < ·))
    (incidences : (Rank.withRank (Emit.pairs rows 0)).map Prod.swap = edges (front P).get)
    (hm : Fintype.card (Fin n) ≤ 2 ^ MaterializedRecordEncoder.width rows)
    (hn : Fintype.card C ≤ 2 ^ MaterializedRecordEncoder.width rows)
    (stream : Stream) (cursor : ℕ) :
    let w := MaterializedRecordEncoder.width rows
    let es := Emit.pairs rows 0
    let header := TreeIO.tape (BitXCode.num w)
    let ready := MaterializedRecordEncoder.bank header
      (SparseRecordEncoder.forward w es) (SparseRecordEncoder.backward w es)
      (Compact.bin (Rank.order es).length)
    let t := Packet.sample retained.log2 (Fintype.card (Fin n)) (Fintype.card C)
      (width (Fintype.card (Fin n))) stream cursor
    let i := mark P positive fit t.1
    block.Exec
      (bank (Compact.bin retained) (LedgerWiedemannCm.bank (MaterializedLedgerDecode.frame addressWidth records)
        (MaterializedRecordEncoder.bank header [] [] (Rank.zeros w))
        (Mark.raw (Fintype.card (Fin n)) (Fintype.card C) w 0 [])))
      (bank [] (LedgerWiedemannCm.bank [] ready (Pipeline.after (AutoField.seed i) P i
        (Law.seeds (AutoField.seed i) P ((),t.2)) w)))
      (LiteralSparsePacket.write t)
      (retained.size + 1 + 1 + (MaterializedLedgerDecode.steps addressWidth records + 1 +
        MaterializedRecordEncoder.price rows + 1 + ((Rank.withRank es).length * (7*w+11)+3) + 1 +
        Mark.ticks (Pass.weight (front P)) (Fintype.card (Fin n)) (Fintype.card C) w retained.log2)) ∧
      Draw.Covers stream cursor (LiteralSparsePacket.write t) := by
  intro w es header ready t i
  let staged := fun j => LedgerWiedemannCm.bank (MaterializedLedgerDecode.frame addressWidth records)
      (MaterializedRecordEncoder.bank header [] [] (Rank.zeros w))
      (Mark.raw (Fintype.card (Fin n)) (Fintype.card C) w j [])
  let result := LedgerWiedemannCm.bank [] ready (Pipeline.after (AutoField.seed i) P i
    (Law.seeds (AutoField.seed i) P ((), t.2)) w)
  have tally := reader.invoke readStop (readRun positive)
    (m := bank (Compact.bin retained) (staged 0)) (s := bank [] (staged retained.log2))
    (by intro j; cases j <;> rfl) (by intro j; cases j <;> rfl)
    (by
      rintro (_|j) h
      · cases h
      · rcases j with j|(_|j)
        · rfl
        · rfl
        · cases j <;> first | rfl | cases h)
  have run := backend.drawRun
    (LedgerWiedemannCm.exec P i addressWidth retained.log2 records rows serialized sorted incidences hm hn
      t.1 (mark_address P positive fit t.1) ((), t.2))
    (m := bank [] (staged retained.log2)) (s := bank [] result)
    (by intro j; rfl) (by intro j; rfl) (by rintro (_|_) h <;> first | rfl | cases h)
  have same : KalaiExactCoin.encode retained.log2 t.1 ++ LiteralSparsePacket.write (j := 0) ((),t.2) =
      LiteralSparsePacket.write t := by
    simp [LiteralSparsePacket.write, KalaiExactCoin.encode, List.append_assoc]
  have full := tally.draw.seq run
  rw [List.nil_append, same] at full
  exact ⟨full, (Packet.covers_write stream cursor t).mpr rfl⟩

noncomputable section
variable [DecidableEq C]

private def attach (m c k : ℕ) : Seed.Tape k (Fin m) (Fin c) ≃ Law.Input m c k where
  toFun t := ((),t)
  invFun t := t.2
  left_inv _ := rfl
  right_inv t := by rcases t with ⟨⟨⟩,t⟩; rfl

@[expose] def missed (P : Pattern A) {retained : ℕ} (positive : 0 < retained) (fit : retained ≤ n) (w : ℕ)
    (b : KalaiExactCoin.Word retained.log2) (coins : SolverBits n (Fintype.card C)) : Prop :=
  let i := mark P positive fit b
  let s := AutoField.seed i
  Pipeline.after s P i (Law.seeds s P ((),coins)) w (.inl (.inr .status)) = [.bit false]

omit [DecidableEq C] in
theorem bad_count (P : Pattern A) {retained : ℕ} (positive : 0 < retained) (fit : retained ≤ n)
    (enough : 32 * Fintype.card C ≤ retained) :
    16 * (events (fun b => ¬ RetainedPivotMarkCore.Feasible A (mark P positive fit b))).card ≤ 2^retained.log2 := by
  classical
  let fails := fun b => ¬RetainedPivotMarkCore.Feasible A (mark P positive fit b)
  let ids : Finset (Fin n) := Finset.univ
  let noPivot : (∅ : Finset C) → Fin n := fun i => False.elim (Finset.notMem_empty i.val i.property)
  have cap := RetainedPivotMarkCore.bad_card A ids ∅ noPivot
    (fun i => False.elim (Finset.notMem_empty i.val i.property))
    (fun i _ => False.elim (Finset.notMem_empty i.val i.property))
  let convert : events fails → RetainedPivotMarkCore.bad A ids := fun b => ⟨mark P positive fit b.val,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SparseFiniteSolver.mem_events fails _).mp b.property⟩⟩
  have injective : Function.Injective convert := by
    intro a b eq
    apply Subtype.ext
    apply KalaiExactCoin.value_injective retained.log2
    have equal := congrArg (fun j : RetainedPivotMarkCore.bad A ids => (P.rowOrder j.val).val) eq
    simpa only [convert, mark_address] using equal
  have count := Fintype.card_le_of_injective convert injective
  rw [Fintype.card_coe, Fintype.card_coe] at count
  simp only [Finset.sdiff_empty, Finset.card_univ] at cap
  have half : retained < 2^(retained.log2+1) := Nat.lt_log2_self
  rw [pow_succ] at half
  change 16 * (events fails).card ≤ _
  omega

theorem packet_count (P : Pattern A) {retained : ℕ} (positive : 0 < retained) (fit : retained ≤ n) (w : ℕ)
    (enough : 32 * Fintype.card C ≤ retained) :
    (events (fun t : KalaiExactCoin.Word retained.log2 × SolverBits n (Fintype.card C) =>
      missed P positive fit w t.1 t.2)).card * (16*n) ≤
      (n+1) * Fintype.card (KalaiExactCoin.Word retained.log2 × SolverBits n (Fintype.card C)) := by
  classical
  let denies := fun b => ¬ RetainedPivotMarkCore.Feasible A (mark P positive fit b)
  let bad := events denies
  apply SparseFiniteSolver.successive (missed P positive fit w) bad (16*n) n 1
  · have cap := bad_count P positive fit enough
    rw [KalaiExactCoin.word_card]
    calc
      _ = n * (16 * bad.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left n cap
  · intro b good
    let i := mark P positive fit b
    let seed := AutoField.seed i
    have feasible : RetainedPivotMarkCore.Feasible A i := by
      by_contra denied
      exact good ((SparseFiniteSolver.mem_events denies b).mpr denied)
    let e := (attach (Fintype.card (Fin n)) (Fintype.card C) (width (Fintype.card (Fin n)))).trans
      (Law.seeds seed P)
    have h := Law.transfer seed P i feasible e
    have dim : 16 * Fintype.card (Fin n) = 16*n := by simp
    rw [dim] at h
    rw [one_mul, mul_comm]
    have same : events (missed P positive fit w b) =
        events (fun t => (canonical seed P i (e t)).reply = none) := by
      ext t
      simp only [SparseFiniteSolver.mem_events]
      let out := (canonical seed P i (e t)).reply
      change ([Cell.bit out.isSome] = [.bit false]) ↔ out = none
      cases out <;> simp
    rw [same]
    exact h

theorem at_most_tenth (P : Pattern A) {retained : ℕ} (positive : 0 < retained) (fit : retained ≤ n)
    (size : 2 ≤ n) (w cursor : ℕ) (enough : 32 * Fintype.card C ≤ retained) :
    BitZFair.law.real (Fair.event cursor (fun t : Packet.Data retained.log2 (Fintype.card (Fin n))
      (Fintype.card C) (width (Fintype.card (Fin n))) => missed P positive fit w t.1 t.2)) ≤ 1/10 := by
  let E := fun t : Packet.Data retained.log2 (Fintype.card (Fin n)) (Fintype.card C)
    (width (Fintype.card (Fin n))) => missed P positive fit w t.1 t.2
  change BitZFair.law.real (Fair.event cursor E) ≤ _
  rw [Fair.probability]
  let len := retained.log2+(3*Fintype.card (Fin n)+Fintype.card C)*width (Fintype.card (Fin n))
  have card : Fintype.card (Packet.Data retained.log2 (Fintype.card (Fin n)) (Fintype.card C)
      (width (Fintype.card (Fin n)))) = 2^len := by
    rw [Fintype.card_congr (LiteralSparseFair.fair retained.log2 (Fintype.card (Fin n)) (Fintype.card C)
      (width (Fintype.card (Fin n)))), ← Fintype.card_congr (LiteralSparseFair.rawEquiv len), KalaiExactCoin.word_card]
  have h := packet_count P positive fit w enough
  change (events E).card * (16*n) ≤ _ at h
  rw [card] at h
  have real : ((events E).card : ℝ) * (16*n) ≤ (n+1)*(2:ℝ)^len := by exact_mod_cast h
  have scale : (10:ℝ)*(n+1) ≤ 16*n := by exact_mod_cast (show 10*(n+1) ≤ 16*n by omega)
  change ((events E).card : ℝ) / (2:ℝ)^len ≤ 1/10
  apply (div_le_iff₀ (by positivity)).mpr
  have product := mul_le_mul_of_nonneg_right scale (show (0:ℝ) ≤ (events E).card by positivity)
  have charge : (n+1 : ℝ) * (10 * (events E).card) ≤ (n+1)*(2:ℝ)^len := by
    calc
      _ = (10*(n+1 : ℝ))*(events E).card := by ring
      _ ≤ (16*n : ℝ)*(events E).card := product
      _ = ((events E).card : ℝ)*(16*n) := by ring
      _ ≤ _ := real
  have cancel := le_of_mul_le_mul_left charge (show (0:ℝ) < n+1 by positivity)
  linarith only [cancel]

theorem charged_prefix (P : Pattern A) {retained : ℕ} (positive : 0 < retained) (fit : retained ≤ n)
    (size : 2 ≤ n) (w cursor : ℕ) (H : Set Stream)
    (history : Fair.Determined cursor H) (enough : 32 * Fintype.card C ≤ retained) :
    let E := Fair.event 0 (fun t : Packet.Data retained.log2 (Fintype.card (Fin n))
      (Fintype.card C) (width (Fintype.card (Fin n))) => missed P positive fit w t.1 t.2)
    BitZFair.law.real (H ∩ Fair.drop cursor ⁻¹' E) ≤ BitZFair.law.real H * (1/10) := by
  intro E
  have measured : MeasurableSet E := Fair.measurable_event _ _
  rw [history.independent measured]
  exact mul_le_mul_of_nonneg_left (at_most_tenth P positive fit size w 0 enough) measureReal_nonneg

end
end PrivatePrefixSparseCm

#print axioms PrivatePrefixSparseCm.exec
#print axioms PrivatePrefixSparseCm.bad_count

#print axioms PrivatePrefixSparseCm.packet_count
#print axioms PrivatePrefixSparseCm.at_most_tenth
#print axioms PrivatePrefixSparseCm.charged_prefix
