module

public import BitTapeMerge
public import BitTapeOrder
public import BitTapeRadix
public import InterleavedPivotDAG
public import SparseFiniteSolver
public import UpperTriangularPigeonhole
import all BitTapeMerge
import all BitTapeOrder
import all BitTapeRadix
import all SparseFiniteSolver

@[expose] public section

/-! The demand set, merge run and pivot ordering for one band.
The natural keys encode ideal addresses (field, pool, prime, root).
Callers supply the minimum-gpf witness table and materialize its selected rows. -/

namespace Link4LazyPeelingTMGlue

open BitTape

def demandKeys (references : List (ℕ × ℕ)) : Finset ℕ :=
  (references.map Prod.fst).toFinset

def activeAnchors {Witness : Type} (references : List (ℕ × ℕ))
    (table : List (ℕ × Witness)) (materialize : Witness → List Bool) : List Row :=
  (table.filter fun entry => entry.1 ∈ demandKeys references).map
    fun entry => (entry.1, materialize entry.2)

theorem active_anchor_keys {Witness : Type} (references : List (ℕ × ℕ))
    (table : List (ℕ × Witness)) (materialize : Witness → List Bool)
    (covered : ∀ key ∈ demandKeys references, ∃ witness, (key, witness) ∈ table) :
    ((activeAnchors references table materialize).map Prod.fst).toFinset = demandKeys references := by
  ext key
  simp only [activeAnchors, List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨_, ⟨entry, ⟨_, requested⟩, rfl⟩, rfl⟩
    simpa using requested
  · intro requested
    obtain ⟨witness, present⟩ := covered key requested
    exact ⟨(key, materialize witness), ⟨(key, witness), ⟨present, by simpa using requested⟩, rfl⟩, rfl⟩

theorem active_anchor_keys_nodup {Witness : Type} (references : List (ℕ × ℕ))
    (table : List (ℕ × Witness)) (materialize : Witness → List Bool)
    (unique : (table.map Prod.fst).Nodup) :
    ((activeAnchors references table materialize).map Prod.fst).Nodup := by
  simpa only [activeAnchors, List.map_map, Function.comp_def] using
    unique.sublist ((List.filter_sublist (l := table)).map Prod.fst)

theorem active_anchor_count_le_references {Witness : Type} (references : List (ℕ × ℕ))
    (table : List (ℕ × Witness)) (materialize : Witness → List Bool)
    (covered : ∀ key ∈ demandKeys references, ∃ witness, (key, witness) ∈ table)
    (unique : (table.map Prod.fst).Nodup) :
    (activeAnchors references table materialize).length ≤ references.length := by
  calc
    (activeAnchors references table materialize).length =
        ((activeAnchors references table materialize).map Prod.fst).toFinset.card := by
      rw [List.toFinset_card_of_nodup (active_anchor_keys_nodup references table materialize unique),
        List.length_map]
    _ = (demandKeys references).card := by rw [active_anchor_keys references table materialize covered]
    _ ≤ references.length := by
      simpa only [demandKeys, List.length_map] using (List.toFinset_card_le (references.map Prod.fst))

theorem active_anchor_valuation_one {Witness : Type} {references : List (ℕ × ℕ)}
    {table : List (ℕ × Witness)} {materialize : Witness → List Bool}
    (prime : ℕ → ℕ) (norm cofactor : Witness → ℕ)
    (certified : ∀ entry ∈ table,
      (prime entry.1).Prime ∧ norm entry.2 = prime entry.1 * cofactor entry.2 ∧
        ¬prime entry.1 ∣ cofactor entry.2)
    {row : Row} (selected : row ∈ activeAnchors references table materialize) :
    ∃ witness, (row.1, witness) ∈ table ∧ materialize witness = row.2 ∧
      (norm witness).factorization (prime row.1) = 1 := by
  obtain ⟨⟨key, witness⟩, member, rfl⟩ := List.mem_map.mp selected
  have stored := (List.mem_filter.mp member).1
  obtain ⟨isPrime, factors, coprime⟩ := certified (key, witness) stored
  change norm witness = prime key * cofactor witness at factors
  change ¬prime key ∣ cofactor witness at coprime
  have nonzero : cofactor witness ≠ 0 := fun zero => coprime (zero ▸ dvd_zero _)
  refine ⟨witness, stored, rfl, ?_⟩
  change (norm witness).factorization (prime key) = 1
  rw [factors, Nat.factorization_mul isPrime.ne_zero nonzero, Finsupp.add_apply,
    isPrime.factorization_self, Nat.factorization_eq_zero_of_not_dvd coprime, add_zero]

theorem sort_anchor_requests (w : ℕ) (requests : List Row)
    (keyWidths : ∀ row ∈ requests, row.1 < 2^w) (cursor : ℕ) (coin : Stream) :
    (compile StableRadix.rule .done).Halts coin
      (enter .start (StableRadix.store (input w requests) [] []) cursor)
      (enter .done (StableRadix.store
        (output w (requests.mergeSort (fun a b => decide (a.1 ≤ b.1)))) [] []) cursor)
      (2 * (w * (3 * (input w requests).length + 3) + 1)) := by
  rw [← radix_eq_mergeSort keyWidths]
  exact StableRadix.halts w requests cursor coin

/-- The physical merge pass consumes the sorted join inputs already on tape.
The transition bound includes restoration of both input tapes. -/
theorem merge_active_anchors {w b : ℕ} {edges : List (ℕ × ℕ)} {rows : List Row}
    (edgeKeys : ∀ e ∈ edges, e.1 < 2^w)
    (rowWidths : ∀ entry ∈ rows, entry.1 < 2^w ∧ entry.2.length ≤ b)
    (edgeOrder : SparseSequentialJoin.Ordered edges)
    (rowOrder : SparseSequentialJoin.Ordered rows)
    (cursor : ℕ) (coin : Stream) :
    (compile Merge.rule .done).Halts coin
      (enter .start (Merge.setup (Merge.support w edges) (output w rows) []) cursor)
      (enter .done (Merge.setup (Merge.support w edges) (output w rows)
        (input w (SparseSequentialJoin.attach edges rows))) cursor)
      (2 * ((edges.length + rows.length + 1) * (10 * (w + b) + 30))) := by
  rw [← SparseSequentialJoin.merge_correct _ _ _ edgeOrder rowOrder le_rfl]
  exact Merge.halts edgeKeys rowWidths cursor coin

/-- Tier and kind may coincide for distinct pivots. A secondary address can
order rows within a tier because all off-diagonal supports point to lower keys. -/
theorem interleaved_pivots {W : Type} {H : ℕ} (key : Fin H → ℕ × Fin 3)
    (ordered : ∀ r q, r < q → ¬InterleavedPivotDAG.LexKey (key q) (key r))
    (pivot : Fin H → W × (Fin H → ZMod 2)) (unit : ∀ r, (pivot r).2 r = 1)
    (pointsLeft : ∀ r c, c ≠ r → (pivot r).2 c ≠ 0 →
      InterleavedPivotDAG.LexKey (key c) (key r)) :
    UpperTriangularPigeonhole.IsUpperTriangularPivots pivot := by
  intro r
  refine ⟨unit r, fun q hrq => ?_⟩
  by_contra nonzero
  exact ordered r q hrq (pointsLeft r q (ne_of_gt hrq) nonzero)


/-- The full relation matrix keeps the high columns and adds one parity
column. The parity column is one for private rows and zero for pivots. -/
def markedRelations {C : Type} {R H : ℕ}
    (privateRows : Fin R → (C → ZMod 2) × (Fin H → ZMod 2))
    (pivots : Fin H → (C → ZMod 2) × (Fin H → ZMod 2)) :
    Matrix (Fin R ⊕ Fin H) (Option (C ⊕ Fin H)) (ZMod 2)
  | .inl _, none => 1
  | .inr _, none => 0
  | .inl r, some (.inl c) => (privateRows r).1 c
  | .inl r, some (.inr c) => (privateRows r).2 c
  | .inr r, some (.inl c) => (pivots r).1 c
  | .inr r, some (.inr c) => (pivots r).2 c

theorem marked_relations_feasible {C : Type} [Fintype C] {R H : ℕ}
    {privateRows : Fin R → (C → ZMod 2) × (Fin H → ZMod 2)}
    {pivots : Fin H → (C → ZMod 2) × (Fin H → ZMod 2)} {mark : Fin R}
    (feasible : UpperTriangularPigeonhole.IsFeasibleMark pivots privateRows mark) :
    RetainedPivotMarkCore.Feasible (markedRelations privateRows pivots) (.inl mark) := by
  obtain ⟨chosen, support, inside, parity, balance⟩ := feasible
  let vector : Fin R ⊕ Fin H → ZMod 2 := fun
    | .inl r => if r ∈ chosen then 1 else 0
    | .inr r => if r ∈ support then 1 else 0
  refine ⟨vector, by simp [vector, inside], ?_⟩
  ext col
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fintype.sum_sum_type, Pi.zero_apply]
  cases col with
  | none =>
    simp only [markedRelations, vector, one_mul, zero_mul, Finset.sum_const_zero, add_zero,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ZMod.natCast_eq_zero_iff_even.mpr parity
  | some col =>
    cases col with
    | inl c =>
      simp only [markedRelations, vector, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      simpa only [Prod.fst_sum, Prod.fst_add, Prod.fst_zero, Finset.sum_apply, Pi.add_apply,
        Pi.zero_apply] using congrArg (fun row => row.1 c) balance
    | inr c =>
      simp only [markedRelations, vector, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      simpa only [Prod.snd_sum, Prod.snd_add, Prod.snd_zero, Finset.sum_apply, Pi.add_apply,
        Pi.zero_apply] using congrArg (fun row => row.2 c) balance

/-- Apply the verified marked Wiedemann seed bound to the full relation
matrix over the binary field, using a sufficiently large extension field. -/
theorem marked_solver_failure_bound {C F : Type} [Fintype C] [DecidableEq C]
    [Field F] [Fintype F] [Algebra (ZMod 2) F] {R H k : ℕ}
    {privateRows : Fin R → (C → ZMod 2) × (Fin H → ZMod 2)}
    {pivots : Fin H → (C → ZMod 2) × (Fin H → ZMod 2)}
    (basis : Module.Basis (Fin k) (ZMod 2) F) {mark : Fin R}
    (feasible : UpperTriangularPigeonhole.IsFeasibleMark pivots privateRows mark)
    (large : 64 * (Fintype.card (Fin R ⊕ Fin H)) ^ 2 ≤ Fintype.card F) :
    (16 * Fintype.card (Fin R ⊕ Fin H)) *
        (SparseFiniteSolver.failure (markedRelations privateRows pivots) basis (.inl mark)).card ≤
      Fintype.card (SparseFiniteSolver.Seeds (Fin R ⊕ Fin H) (Option (C ⊕ Fin H)) F) :=
  SparseFiniteSolver.printed_price _ basis _ (marked_relations_feasible feasible) large

end Link4LazyPeelingTMGlue

#print axioms Link4LazyPeelingTMGlue.active_anchor_keys
#print axioms Link4LazyPeelingTMGlue.active_anchor_keys_nodup
#print axioms Link4LazyPeelingTMGlue.active_anchor_count_le_references
#print axioms Link4LazyPeelingTMGlue.active_anchor_valuation_one
#print axioms Link4LazyPeelingTMGlue.sort_anchor_requests
#print axioms Link4LazyPeelingTMGlue.merge_active_anchors
#print axioms Link4LazyPeelingTMGlue.interleaved_pivots
#print axioms Link4LazyPeelingTMGlue.marked_relations_feasible
#print axioms Link4LazyPeelingTMGlue.marked_solver_failure_bound
