module

public import PrivatePrefixSparseCm
public import Batteries.Tactic.OpenPrivate
import all PrivatePrefixSparseCm
public import LedgerWiedemannCm
import all LedgerWiedemannCm

public section

/-! Reuse the encoded matrix already on tape. The private mark reads
its own prefix bits; the solver receives the full prepared matrix. -/
noncomputable section
namespace PreparedPrefixSolverCm

open BitTape BitTape.PreHit.Main
open SparsePrintedIteration (Pattern)
open SparseSequentialProducts (edges)
open BitSparseCost (front)
open SparseSolverField (width)
open BitTape.Packing
open private ReadPC reader readRule readStop readRun backend from PrivatePrefixSparseCm
open private orientLink trialLink from LedgerWiedemannCm

set_option maxRecDepth 34000
set_option maxHeartbeats 4800000

private def middle :=
  (orientLink.call Orient.Swap.rule .start .done Orient.Swap.stopped).draw.seq
    (trialLink.drawSub Mark.program)

def block := (reader.call readRule ReadPC.skip ReadPC.done readStop).draw.seq (backend.drawSub middle)

theorem run {n : ℕ} {C : Type} [Fintype C] {matrix : Matrix (Fin n) C (ZMod 2)}
    (P : Pattern matrix) {retained : ℕ} (positive : 0 < retained) (fits : retained ≤ n)
    (rows : List (List ℕ))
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
    let i := PrivatePrefixSparseCm.mark P positive fits t.1
    block.Exec
      (PrivatePrefixSparseCm.bank (Compact.bin retained)
        (LedgerWiedemannCm.bank [] ready (Mark.raw (Fintype.card (Fin n)) (Fintype.card C) w 0 [])))
      (PrivatePrefixSparseCm.bank [] (LedgerWiedemannCm.bank [] ready
        (Pipeline.after (AutoField.seed i) P i (Law.seeds (AutoField.seed i) P ((),t.2)) w)))
      (LiteralSparsePacket.write t)
      (retained.size + 1 + 1 + ((Rank.withRank es).length * (7*w+11)+3 + 1 +
        Mark.ticks (Pass.weight (front P)) (Fintype.card (Fin n)) (Fintype.card C) w retained.log2)) ∧
      Draw.Covers stream cursor (LiteralSparsePacket.write t) := by
  intro w es header ready t i
  let raw := fun k => LedgerWiedemannCm.bank [] ready (Mark.raw (Fintype.card (Fin n)) (Fintype.card C) w k [])
  let initialized := LedgerWiedemannCm.bank [] ready (Mark.initial P w retained.log2)
  let final := LedgerWiedemannCm.bank [] ready (Pipeline.after (AutoField.seed i) P i
    (Law.seeds (AutoField.seed i) P ((),t.2)) w)
  have tally := reader.invoke readStop (readRun positive)
    (m := PrivatePrefixSparseCm.bank (Compact.bin retained) (raw 0))
    (s := PrivatePrefixSparseCm.bank [] (raw retained.log2))
    (by intro j; cases j <;> rfl) (by intro j; cases j <;> rfl) (by
      rintro (_ | j) h
      · cases h
      · rcases j with j | (_ | j)
        · rfl
        · rfl
        · cases j <;> first | rfl | cases h)
  have layout : Orient.raw w ((Rank.withRank es).map Prod.swap) = Trial.matrix (front P) w :=
    congrArg (Orient.raw w) incidences
  have transposed := orientLink.invoke Orient.Swap.stopped (Orient.Swap.run w (Rank.withRank es))
    (m := raw retained.log2) (s := initialized)
    (by intro j; cases j <;> rfl)
    (by intro j; cases j <;> first | rfl | exact layout)
    (by
      rintro (j | ((p | q) | s)) h
      · rfl
      · rfl
      · cases q <;> first | rfl | cases h
      · cases s <;> rfl)
  have solved := trialLink.drawRun
    (Mark.exec P i hm hn t.1 (PrivatePrefixSparseCm.mark_address P positive fits t.1) ((),t.2))
    (m := initialized) (s := final) (fun _ => rfl) (fun _ => rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  have both := transposed.draw.seq solved
  have same : KalaiExactCoin.encode retained.log2 t.1 ++ LiteralSparsePacket.write (j := 0) ((),t.2) =
      LiteralSparsePacket.write t := by
    simp [LiteralSparsePacket.write, KalaiExactCoin.encode, List.append_assoc]
  rw [List.nil_append, same] at both
  have mounted := backend.drawRun both (m := PrivatePrefixSparseCm.bank [] (raw retained.log2))
    (s := PrivatePrefixSparseCm.bank [] final) (fun _ => rfl) (fun _ => rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  exact ⟨by simpa only [block, middle, List.nil_append] using tally.draw.seq mounted,
    (Packet.covers_write stream cursor t).mpr rfl⟩

end PreparedPrefixSolverCm

#print axioms PreparedPrefixSolverCm.run
