module

public import LedgerWiedemannCm
public import LedgerSelectedRowsCm

@[expose] public section

/-! One ordered row inventory supplies parity and all coefficient views.
The sparse answer selects the same row positions in every view. -/
namespace MultiFieldAlignmentCm

open BitTape
open SparseSequentialProducts (coordinates)

inductive Column where
  | rational (prime : ℕ)
  | ideal (field label : ℕ)
  | character (field label : ℕ)
  deriving DecidableEq

def Column.code : Column → ℕ
  | .rational p => Nat.pair 0 p
  | .ideal j p => Nat.pair 1 (Nat.pair j p)
  | .character j c => Nat.pair 2 (Nat.pair j c)

theorem Column.code_injective : Function.Injective Column.code := by
  intro a b eq
  cases a <;> cases b <;> simp only [code, Nat.pair_eq_pair] at eq
  all_goals first | congr 1 <;> first | exact eq.2 | exact eq.2.1 | exact eq.2.2 | omega

structure Row where
  parity : List Column
  sorted : (parity.map Column.code).Pairwise (· < ·)
  coefficients : ℕ → List Cell

def parityRows (rows : List Row) := rows.map (fun r => r.parity.map Column.code)

def coefficientRows (rows : List Row) (field : ℕ) := rows.map (fun r => r.coefficients field)

theorem parity_sorted (rows : List Row) : ∀ row ∈ parityRows rows, row.Pairwise (· < ·) := by
  intro row mem
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp mem
  exact r.sorted

theorem view_length (rows : List Row) (field : ℕ) :
    (coefficientRows rows field).length = (parityRows rows).length := by
  simp [coefficientRows, parityRows]

private theorem chosen_map {X Y : Type} (f : X → Y) (rows : List X) (marks : List (ℕ × ZMod 2)) :
    Pick.chosen (rows.map f) marks = (Pick.chosen rows marks).map f := by
  induction rows generalizing marks with
  | nil => rfl
  | cons a rows ih =>
    cases marks with
    | nil => rfl
    | cons m marks =>
      by_cases hit : m.2 = 1 <;> simp [Pick.chosen, hit] at ih ⊢
      all_goals rw [ih]

theorem chosen_coefficients (rows : List Row) (field : ℕ) (r : Pick.Answer) :
    LedgerSelectedRowsCm.chosen (coefficientRows rows field) r =
      (Pick.chosen rows (r.getD [])).map (fun row => row.coefficients field) :=
  chosen_map _ _ _

theorem chosen_coordinates {X : Type} (rows : List X) (v : Fin rows.length → ZMod 2) :
    Pick.chosen rows (coordinates v) =
      (List.finRange rows.length).filterMap (fun i => if v i = 1 then some (rows.get i) else none) := by
  have index : rows.zip (coordinates v) =
      (List.finRange rows.length).map (fun i => (rows.get i, (i.val, v i))) := by
    apply List.ext_getElem
    · simp [coordinates]
    · intro i _ _
      simp [coordinates]
  rw [Pick.chosen, index, List.filterMap_map]
  rfl

/-- The 32-fold surplus controls the fraction of infeasible marks on a
uniform draw from the realized rows. It needs no CRT-root law. -/
theorem surplus {R C : Type} [Fintype R] [Fintype C] (A : Matrix R C (ZMod 2))
    (enough : 32 * Fintype.card C ≤ Fintype.card R) :
    32 * (RetainedPivotMarkCore.bad A Finset.univ).card ≤ Fintype.card R := by
  let none : (∅ : Finset C) → R := fun i => False.elim (Finset.notMem_empty i.val i.property)
  have cap := RetainedPivotMarkCore.bad_card A Finset.univ ∅ none
    (fun i => False.elim (Finset.notMem_empty i.val i.property))
    (fun i _ => False.elim (Finset.notMem_empty i.val i.property))
  have size : (RetainedPivotMarkCore.bad A Finset.univ).card ≤ Fintype.card C := by simpa using cap
  exact (Nat.mul_le_mul_left 32 size).trans enough


/-- A binary mark can use the largest power-of-two prefix of the rows.
Every sampled index exists, and the 32-fold surplus still leaves at most
one sixteenth infeasible marks in that prefix. -/
theorem powerOfTwoMarks {C : Type} [Fintype C] {n : ℕ} (positive : 0 < n)
    (A : Matrix (Fin n) C (ZMod 2)) (enough : 32 * Fintype.card C ≤ n) :
    2^n.log2 ≤ n ∧
    16 * (RetainedPivotMarkCore.bad A (Finset.univ.filter (fun i : Fin n => i.val < 2^n.log2))).card ≤ 2^n.log2 := by
  let ids := Finset.univ.filter (fun i : Fin n => i.val < 2^n.log2)
  let none : (∅ : Finset C) → Fin n := fun i => False.elim (Finset.notMem_empty i.val i.property)
  have card := RetainedPivotMarkCore.bad_card A ids ∅ none
    (fun i => False.elim (Finset.notMem_empty i.val i.property))
    (fun i _ => False.elim (Finset.notMem_empty i.val i.property))
  have low : 2^n.log2 ≤ n := Nat.log2_self_le positive.ne'
  have hi : n < 2^(n.log2+1) := Nat.lt_log2_self
  rw [pow_succ] at hi
  simp only [ids, Finset.sdiff_empty, Finset.card_univ] at card
  exact ⟨low, by omega⟩


/-- The index actually read by the marked trial on a power-of-two prefix. -/
def sampledMark {n : ℕ} (positive : 0 < n) (b : KalaiExactCoin.Word n.log2) : Fin n :=
  ⟨KalaiExactCoin.value _ b, (KalaiExactCoin.value_lt _ b).trans_le (Nat.log2_self_le positive.ne')⟩

theorem sampledMark_bad_count {C : Type} [Fintype C] {n : ℕ} (positive : 0 < n)
    (A : Matrix (Fin n) C (ZMod 2)) (enough : 32 * Fintype.card C ≤ n) :
    16 * (SparseFiniteSolver.events (fun b : KalaiExactCoin.Word n.log2 =>
      ¬ RetainedPivotMarkCore.Feasible A (sampledMark positive b))).card ≤ 2^n.log2 := by
  classical
  let events := SparseFiniteSolver.events (fun b : KalaiExactCoin.Word n.log2 =>
    ¬ RetainedPivotMarkCore.Feasible A (sampledMark positive b))
  let bad := RetainedPivotMarkCore.bad A (Finset.univ.filter (fun i : Fin n => i.val < 2^n.log2))
  let post : events → bad := fun b => ⟨sampledMark positive b.val, Finset.mem_filter.mpr ⟨
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, KalaiExactCoin.value_lt _ b.val⟩,
    (SparseFiniteSolver.mem_events (fun word : KalaiExactCoin.Word n.log2 =>
      ¬ RetainedPivotMarkCore.Feasible A (sampledMark positive word)) b.val).mp b.property⟩⟩
  have inj : Function.Injective post := fun a b eq => Subtype.ext
    (KalaiExactCoin.value_injective _ (congrArg (fun t : bad => t.val.val) eq))
  have count := Fintype.card_le_of_injective post inj
  rw [Fintype.card_coe, Fintype.card_coe] at count
  exact (Nat.mul_le_mul_left 16 count).trans (powerOfTwoMarks positive A enough).2

end MultiFieldAlignmentCm

#print axioms MultiFieldAlignmentCm.chosen_coefficients
#print axioms MultiFieldAlignmentCm.chosen_coordinates
#print axioms MultiFieldAlignmentCm.surplus

#print axioms MultiFieldAlignmentCm.powerOfTwoMarks

#print axioms MultiFieldAlignmentCm.sampledMark_bad_count
