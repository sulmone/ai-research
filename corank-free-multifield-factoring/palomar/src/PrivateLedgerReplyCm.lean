module

public import PrivateLedgerColumnCm
public import PreparedPrefixSolverCm
import all LedgerWiedemannCm

@[expose] public section

/-! Read the even-private certificate from the validated dependency
of the same dense matrix that the physical ledger solver consumes. -/
noncomputable section
namespace PrivateLedgerReplyCm

open BitTape BitTape.PreHit.Main
open BitSparseCost (canonical)
open SparseSequentialProducts (coordinates)
open PrivateLedgerColumnCm (columns)
open SparseSolverField (width)

set_option maxRecDepth 34000
set_option maxHeartbeats 3400000

theorem matrix_eq (table : List (List ℕ)) :
    Pick.Live.matrix (LedgerWiedemannCm.rowMount table) = PrivateLedgerColumnCm.matrix table := by
  ext i j
  simp only [Pick.Live.matrix, Matrix.of_apply, LedgerWiedemannCm.rowMount,
    BitSparseLiveReserve.fromSupports, BitSparseIndexed.get_tabulate, PrivateLedgerColumnCm.matrix]

set_option linter.constructorNameAsVariable false in
theorem reply_even (table : List (List ℕ)) (sorted : ∀ row ∈ table, row.Pairwise (· < ·))
    (privateRow : Fin table.length → Bool) (before : Fin table.length → List ℕ)
    (written : ∀ i, table.get i = PrivateParityColumnCm.tags (privateRow i) (before i))
    (column : columns table) (zero : (LatePublicSparseErasure.keys id table).get column = 0)
    {retained : ℕ} (positive : 0 < retained) (fit : retained ≤ table.length)
    (origin : ∀ i, privateRow i = true ↔ i.val < retained)
    (markBits : KalaiExactCoin.Word retained.log2)
    (coins : Law.Input (Fintype.card (Fin table.length)) (Fintype.card (columns table))
      (width (Fintype.card (Fin table.length))))
    {reply : List (ℕ × ZMod 2)}
    (hit : let P := LedgerWiedemannCm.rowPattern table sorted
      let mark := PrivatePrefixSparseCm.mark P positive fit markBits
      (canonical (AutoField.seed mark) P mark (Law.seeds (AutoField.seed mark) P coins)).reply = some reply) :
    let P := LedgerWiedemannCm.rowPattern table sorted
    let mark := PrivatePrefixSparseCm.mark P positive fit markBits
    ∃ dependency : Fin table.length → ZMod 2,
      privateRow mark = true ∧ dependency mark = 1 ∧
      coordinates (dependency ∘ P.rowOrder.symm) = reply ∧
      Even ((Finset.univ.filter (fun i => dependency i = 1 ∧ privateRow i = true)) : Finset (Fin table.length)).card := by
  intro P mark
  obtain ⟨dep, marked, kernel, exactReply⟩ := LedgerWiedemannCm.reply_sound P mark coins hit
  have inside := PrivatePrefixSparseCm.mark_private P positive fit markBits
  have concrete : (P.rowOrder mark).val = mark.val := rfl
  have privateMark := (origin mark).mpr (concrete ▸ inside)
  let selected := Finset.univ.filter (fun i => dep i = 1)
  have vector : (fun i => if i ∈ selected then (1 : ZMod 2) else 0) = dep := by
    funext i
    rcases BitYSparseCode.bits_cases (dep i) with off | on
    · simp [selected, off]
    · simp [selected, on]
  have closed : (PrivateLedgerColumnCm.matrix table).transpose.mulVec
      (fun i => if i ∈ selected then (1 : ZMod 2) else 0) = 0 := by
    rw [vector, ← matrix_eq]
    exact kernel
  have even := PrivateLedgerColumnCm.kernel_even table privateRow before written column zero selected closed
  refine ⟨dep, privateMark, marked, exactReply, ?_⟩
  simpa only [selected, Finset.filter_filter] using even

end PrivateLedgerReplyCm

#print axioms PrivateLedgerReplyCm.reply_even
