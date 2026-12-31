module

public import BitTapeOrientSwap
public import BitTapePackMatrix
public import BitTapeSubcall
import all BitTapeOrientSwap
import all BitTapePackMatrix
import all BitTapeSubcall

public section

namespace SparseRecordEncoder

open BitTape

inductive Tape where
  | forward | backward | count
  deriving DecidableEq

@[expose] instance : Fintype Tape := ⟨{.forward, .backward, .count}, by intro i; cases i <;> simp⟩

@[expose] def bank {A : Type} (forward backward count : A) : Tape → A
  | .forward => forward
  | .backward => backward
  | .count => count

private def rankLink : Link Rank.Port Tape where
  toSlot | .src => some .forward | .count => some .count | _ => none
  fromSlot | .forward => some .src | .count => some .count | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

private def radixLink (t : Tape) : Link StableRadix.Stack Tape where
  toSlot | .src => some t | _ => none
  fromSlot i := if i = t then some .src else none
  forward := by intro i j h; cases i <;> cases h; simp
  backward := by
    intro j i h
    by_cases e : j = t
    · subst j
      simp only [ite_true, Option.some.injEq] at h
      subst i
      rfl
    · simp [e] at h

private def swapLink : Link Orient.Stack Tape where
  toSlot | .src => some .forward | .dest => some .backward | _ => none
  fromSlot | .forward => some .src | .backward => some .dest | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

private def sortTape (t : Tape) :=
  (radixLink t).call StableRadix.rule .start .done StableRadix.stopped

/-- Dense-index the columns and provide the physical forward and transpose
streams on separate tapes, preserving empty rows through their row IDs. -/
def encoder : Block Tape :=
  (((rankLink.subcall Rank.block).seq (sortTape .forward)).seq
    (swapLink.call Orient.Swap.rule .start .done Orient.Swap.stopped)).seq
    (sortTape .backward)

@[expose] def edgeRows (w : ℕ) (es : List (ℕ × ℕ)) : List Row :=
  es.map fun e => (e.1, low e.2 w)

@[expose] def forward (w : ℕ) (es : List Rank.Edge) := Merge.support w (Rank.withRank es)
@[expose] def backward (w : ℕ) (es : List Rank.Edge) :=
  output w (radix w (edgeRows w ((Rank.withRank es).map Prod.swap)))

@[expose] def sortFee (w : ℕ) (rows : List Row) : ℕ := w * (3 * (input w rows).length + 3) + 1

theorem encoder_exec {w : ℕ} {es : List Rank.Edge}
    (fit : Rank.Fit w es) (room : es.length < 2^w) (ordered : Rank.Ordered es) :
    encoder.Exec (bank (Orient.raw w (es.map Prod.swap)) [] (Rank.zeros w))
      (bank (forward w es) (backward w es) (Compact.bin (Rank.order es).length))
      (Rank.price w es.length + 1 + sortFee w (edgeRows w (Rank.withRank es)) + 1 +
        ((Rank.withRank es).length * (7 * w + 11) + 3) + 1 +
        sortFee w (edgeRows w ((Rank.withRank es).map Prod.swap))) := by
  let f := Rank.withRank es
  let b := f.map Prod.swap
  let rawF := Orient.raw w f
  let rawB := Orient.raw w b
  let count := Compact.bin (Rank.order es).length
  have rankRun := rankLink.subrun (Rank.run fit room ordered)
    (m := bank (Orient.raw w (es.map Prod.swap)) [] (Rank.zeros w))
    (s := bank rawF [] count)
    (by
      intro i
      cases i <;> first | rfl | simp only [rankLink, Link.get, Rank.setup, Rank.mem, Rank.bank, bank,
        Orient.raw, List.map_map, Function.comp_def, Prod.fst_swap, Prod.snd_swap])
    (by
      intro i
      cases i <;> first | rfl | simp only [rankLink, Link.get, Rank.setup, Rank.mem, Rank.bank, bank,
        rawF, Orient.raw, f, Rank.withRank, List.map_map, Function.comp_def])
    (by intro i h; cases i <;> first | rfl | cases h)
  have widths : ∀ r ∈ edgeRows w f, r.1 < 2^w := by
    intro r hr
    obtain ⟨tagged, found, rfl⟩ := List.mem_map.mp hr
    change tagged ∈ es.map (fun e => (e.1, (Rank.order es).idxOf e.2)) at found
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp found
    exact (fit e he).1
  have forwardOrdered : (edgeRows w f).Pairwise (fun a b => a.1 ≤ b.1) := by
    unfold edgeRows f Rank.withRank
    rw [List.pairwise_map, List.pairwise_map]
    exact ordered.imp (fun h => h.1)
  have forwardSort : radix w (edgeRows w f) = edgeRows w f :=
    eq_of_sorted_fibers (radix_perm w _) (radix_pairwise widths) forwardOrdered
      (fun k => radix_filter w k _)
  have runFront := StableRadix.runs_sharp w (edgeRows w f)
  rw [forwardSort] at runFront
  have sortFront := (radixLink .forward).invoke StableRadix.stopped runFront
    (m := bank rawF [] count) (s := bank (forward w es) [] count)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have transpose := swapLink.invoke Orient.Swap.stopped (Orient.Swap.run w f)
    (m := bank (forward w es) [] count) (s := bank (forward w es) rawB count)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have sortBack := (radixLink .backward).invoke StableRadix.stopped
    (StableRadix.runs_sharp w (edgeRows w b))
    (m := bank (forward w es) rawB count) (s := bank (forward w es) (backward w es) count)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  exact ((rankRun.seq sortFront).seq transpose).seq sortBack

/-- The ranked edges represent the solver's support table, including
any original rows whose support list was empty. -/
theorem encoder_matrix {A : Type} {code : A → ℕ} (injective : Function.Injective code)
    (rows : List (List A)) :
    let es := Packing.Matrix.incidences code rows
    (Rank.withRank es).map Prod.swap =
      SparseSequentialProducts.edges (LatePublicSparseErasure.supports code rows rows.length) :=
  Packing.Matrix.agree injective rows rfl


/-- A retained column is present in the packed row exactly when its
original flag is present in the materialized row. -/
theorem dense_column_membership {A : Type} {code : A → ℕ} (injective : Function.Injective code)
    (rows : List (List A)) (i : Fin rows.length)
    (j : Fin (LatePublicSparseErasure.keys code rows).length) :
    j ∈ LatePublicSparseErasure.supports code rows rows.length i ↔
      (LatePublicSparseErasure.keys code rows).get j ∈ rows.get i := by
  have rowEq : LatePublicSparseErasure.supports code rows rows.length i =
      (rows.get i).filterMap (fun x => SparseOrderedColumns.lookup (Packing.Matrix.stream code rows) (code x)) := by
    simp only [LatePublicSparseErasure.supports, List.getElem?_toArray,
      List.getElem?_eq_getElem i.isLt, Option.getD_some, List.getElem_toArray,
      List.getElem_map, List.get_eq_getElem]
    rfl
  rw [rowEq, List.mem_filterMap]
  constructor
  · rintro ⟨key, member, found⟩
    have same := injective (SparseOrderedColumns.lookup_sound _ _ found)
    exact same.symm ▸ member
  · intro member
    refine ⟨(LatePublicSparseErasure.keys code rows).get j, member, ?_⟩
    exact SparseOrderedColumns.lookup_exact _ (SparseOrderedColumns.ordered_strict code rows.flatten) j

end SparseRecordEncoder

#print axioms SparseRecordEncoder.encoder_exec
#print axioms SparseRecordEncoder.encoder_matrix
#print axioms SparseRecordEncoder.dense_column_membership
