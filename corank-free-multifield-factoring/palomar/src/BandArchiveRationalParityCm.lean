/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandCandidateArchiveCm
public import MultiFieldAlignmentCm
public import BitYFlagReduce
import all BitYFlagReduce

public section

/-! Read the archived rational report, restore the one removed source
parent, and use Brown's counted parity reducer on common column codes. -/
noncomputable section
namespace BandArchiveRationalParityCm

open BitTape BitXCode BitYCost
open BitYFeasible (Fast Num Small)
open BitYFlag (Factors)
open FifthPrintedGateWiring (Report)
open MultiFieldAlignmentCm (Column)
open SparseParityRuns (Entry)

set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

structure Archive where
  field : ℕ
  point : ℕ × ℕ
  bulk : Bool
  parent : ℕ
  slope : ℕ
  rational : Report
  algebraic : Report

@[expose] noncomputable def Archive.metadata (a : Archive) : T :=
  .pair (num a.field) (.pair (BitYPublic.Floor.Rank.encode a.point)
    (.pair (.bit a.bulk) (.pair (num a.parent) (num a.slope))))

@[expose] noncomputable def Archive.tree (a : Archive) : T :=
  BandCandidateArchiveCm.row a.metadata a.rational a.algebraic

@[expose] noncomputable def fromCandidate {N : ℕ} (bulk : Bool) (field : ℕ)
    (R : BitYSource.Rank.Request N) (i : ℕ) (rat alg : Report) : Archive :=
  ⟨field, (R.job i).v, bulk, R.s.q, R.s.slope, rat, alg⟩

theorem fromCandidate_tree {N : ℕ} (bulk : Bool) (field : ℕ)
    (R : BitYSource.Rank.Request N) (i : ℕ) (rat alg : Report) :
    (fromCandidate bulk field R i rat alg).tree =
      BandCandidateArchiveCm.row (BandCandidateCm.metadata bulk field R i) rat alg := by rfl

@[expose] def rationalFactors (a : Archive) : SmallPart.Factors :=
  if a.bulk then a.rational.factors else (a.parent, 1) :: a.rational.factors

@[expose] def rationalEntries (a : Archive) : List (Entry Column) :=
  (rationalFactors a).map fun (p, e) => (.rational p, (e : ZMod 2))

structure Request where
  archive : Archive
  other : List (Entry Column)

@[expose] noncomputable def input (r : Request) : T :=
  .pair r.archive.tree (BitYFlag.pack Column.code r.other)

@[expose] noncomputable def room (r : Request) : ℕ :=
  (BitFlagScan.walk BitFlagScan.pair r.archive.rational.factors).bits +
    r.archive.parent.size + r.other.length + (r.other.map (fun p => (p.1.code).size)).sum + 1

@[expose] def entries (r : Request) : List (Entry Column) := rationalEntries r.archive ++ r.other

@[expose] noncomputable def flags (r : Request) : List Column := SparseParityRuns.flags Column.code (entries r)

@[expose] noncomputable def codes (r : Request) : List ℕ := (flags r).map Column.code

private theorem archiveFast : Fast input room (fun r => r.archive.tree) :=
  (Fast.input (e := input) (w := room)).left

private theorem ratFast : Factors input room (fun r => r.archive.rational.factors) := by
  refine ⟨fun r => ?_, _, archiveFast.right.left, fun r => BitYPrivate.factors_repr r.archive.rational.factors⟩
  unfold room
  omega

private theorem bulkFast : Fast input room (fun r => .bit r.archive.bulk) :=
  archiveFast.left.right.right.left

private theorem parentFast : Num input room (fun r => r.archive.parent) :=
  ⟨Small.scale.mono (fun r => by unfold room; omega),
    archiveFast.left.right.right.right.left⟩

private theorem rationalFast :
    BitYFlag.Block input room
      (fun r => r.archive.rational.factors.map fun f =>
        BitYFlag.entry (Column.rational f.1).code (f.2 : ZMod 2)) := by
  have nums := BitYFlag.factors ratFast
  exact BitYFlag.Block.map ratFast.seq _
    (BitYFlag.item (BitYFlag.pairing (.const 0) nums.1) (BitYFlag.castBit nums.2))

private theorem rationalPacked :
    BitYFlag.Block input room
      (fun r => (rationalEntries r.archive).map fun p => BitYFlag.entry p.1.code p.2) := by
  have parent := BitYFlag.item (BitYFlag.pairing (.const 0) parentFast) BitYFlag.one
  obtain ⟨baseLen, base⟩ := rationalFast
  obtain ⟨_, withParent⟩ := BitYFlag.Block.cons parent rationalFast
  refine ⟨(baseLen.add (.const 1)).mono ?_, ?_⟩
  · intro r
    cases b : r.archive.bulk <;> simp [rationalEntries, rationalFactors, b]
  · apply (BitYProbeCount.chooseBit bulkFast base withParent).output_eq
    intro r
    cases b : r.archive.bulk <;> simp [rationalEntries, rationalFactors, b, Column.code, Function.comp_def]

private theorem otherPacked :
    BitYFlag.Block input room
      (fun r => r.other.map fun p => BitYFlag.entry p.1.code p.2) := by
  have len : Small room (fun r : Request => r.other.length) :=
    Small.scale.mono (fun r => by unfold room; omega)
  refine ⟨len.mono (fun r => by simp), ?_⟩
  exact (Fast.input (e := input) (w := room)).right

private theorem packedFast : Fast input room (fun r => BitYFlag.pack Column.code (entries r)) := by
  simpa only [entries, BitYFlag.pack, List.map_append] using
    (rationalPacked.append otherPacked).fast

private theorem code_size (r : Request) {p : Entry Column} (present : p ∈ entries r) :
    p.1.code.size ≤ 2 * room r := by
  rw [entries, List.mem_append] at present
  rcases present with hit | hit
  · obtain ⟨⟨q, e⟩, factor, same⟩ := List.mem_map.mp hit
    subst p
    have width : q.size ≤ room r := by
      have le (m) (h : (q, e) ∈ r.archive.rational.factors) :
          q.size ≤ (BitFlagScan.walk BitFlagScan.pair r.archive.rational.factors).bits :=
        (Nat.le_succ _).trans (BitFlagScan.parts (BitFlagScan.hit (f := BitFlagScan.pair) m h)).1
      cases b : r.archive.bulk
      · simp only [rationalFactors, b, Bool.false_eq_true, ite_false, List.mem_cons, Prod.mk.injEq] at factor
        rcases factor with h | h
        · rw [h.1]
          unfold room
          omega
        · have bound := le le_rfl h
          unfold room
          omega
      · simp only [rationalFactors, b, ite_true] at factor
        have bound := le le_rfl factor
        unfold room
        omega
    have same : (Column.rational q).code = q * q := by
      cases q <;> simp [Column.code, Nat.pair]
    rw [same]
    exact (BitYArithmetic.size_mul q q).trans (by omega)
  · have member := List.mem_map_of_mem (f := fun z : Entry Column => z.1.code.size) hit
    have bound := List.single_le_sum (fun n _ => Nat.zero_le n) _ member
    unfold room
    omega

theorem sorted (r : Request) : (codes r).Pairwise (· < ·) :=
  (BitYFlag.sorted Column.code (entries r)).map _ (fun _ _ h => h)

noncomputable def treeProgram : T :=
  .app (.lam BitYFlag.reduceBody) (BitYSeed.body packedFast)

def visits (r : Request) :=
  (room r + 2) ^ BitYSeed.exp packedFast + BitYFlag.reduceCost (entries r).length (2 * room r) + 2

private theorem data_eq (xs : List Column) :
    BitYSparseMount.data Column.code xs = BitYPrivate.listTree num (xs.map Column.code) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (.pair (num x.code) (BitYSparseMount.data Column.code xs) : T) =
      .pair (num x.code) (BitYPrivate.listTree num (List.map Column.code xs))
    rw [ih]

theorem counted (r : Request) (ctx : T) :
    Within treeProgram (.pair (input r) ctx) (BitYPrivate.listTree num (codes r)) (visits r) := by
  have encoded := BitYSeed.priced packedFast r ctx
  have reduced := BitYFlag.reduce_run Column.code Column.code_injective (entries r)
    (fun _ hit => code_size r hit) (.pair (input r) ctx)
  rw [data_eq] at reduced
  exact (Within.app Within.lam encoded reduced).mono (by unfold visits; omega)

noncomputable def producer : T := .pair (.mk treeProgram (.literal (.bit false))) .nil

noncomputable def block := TreeIO.body producer

noncomputable def price (r : Request) :=
  TreeIO.bill producer (input r) (BitYPrivate.listTree num (codes r)) false (visits r + 2)

/-- The entered archive and the explicitly mounted non-rational
contributions become exactly one strictly ordered sparse row. -/
theorem physical (r : Request) :
    block.Exec (TreeIO.state (input r) true)
      (TreeIO.state (BitYPrivate.listTree num (codes r)) false) (price r) :=
  TreeIO.one (Call.body (((counted r _).mk Within.literal).mono (by omega)))

@[expose] def rationalExponent (p : ℕ) (fs : SmallPart.Factors) : ℕ :=
  (fs.map fun f => if f.1 = p then f.2 else 0).sum

private theorem rational_weight (p : ℕ) (fs : SmallPart.Factors) :
    SparseParityRuns.weight Column.code (.rational p)
      (fs.map fun (q, e) => (.rational q, (e : ZMod 2))) =
      (rationalExponent p fs : ZMod 2) := by
  induction fs with
  | nil => simp [SparseParityRuns.weight, rationalExponent]
  | cons f fs ih =>
    obtain ⟨q, e⟩ := f
    have same : (Column.rational q).code = (Column.rational p).code ↔ q = p := by
      constructor
      · intro h
        exact Column.rational.inj (Column.code_injective h)
      · intro h; rw [h]
    simp only [SparseParityRuns.weight, List.map_cons, List.sum_cons, rationalExponent, Nat.cast_add] at ih ⊢
    rw [ih]
    by_cases h : q = p <;> simp [same, h]

private theorem other_weight (p : ℕ) (xs : List (Entry Column))
    (apart : ∀ a ∈ xs, a.1 ≠ .rational p) :
    SparseParityRuns.weight Column.code (.rational p) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have neq := apart a List.mem_cons_self
    have tail := ih (fun b hb => apart b (List.mem_cons_of_mem _ hb))
    simp only [SparseParityRuns.weight, List.map_cons, List.sum_cons,
      ite_eq_right (fun same => neq (Column.code_injective same)), zero_add] at tail ⊢
    exact tail

/-- Duplicate factors contribute their combined parity. In a source
row the removed rational parent contributes one additional occurrence. -/
theorem rational_exact (r : Request) (p : ℕ) (apart : ∀ a ∈ r.other, a.1 ≠ .rational p) :
    .rational p ∈ flags r ↔
      ((rationalExponent p r.archive.rational.factors +
        (if r.archive.bulk then 0 else if r.archive.parent = p then 1 else 0) : ℕ) : ZMod 2) ≠ 0 := by
  rw [flags, SparseParityRuns.mem_flags Column.code Column.code_injective]
  have combine :
      SparseParityRuns.weight Column.code (.rational p) (entries r) =
        SparseParityRuns.weight Column.code (.rational p) (rationalEntries r.archive) := by
    have zero := other_weight p r.other apart
    simp only [SparseParityRuns.weight] at zero ⊢
    rw [entries, List.map_append, List.sum_append, zero, add_zero]
  rw [combine, rationalEntries, rational_weight]
  cases h : r.archive.bulk <;>
    simp [rationalFactors, rationalExponent, h, add_comm]

theorem rational_checked (a : Archive) (cutoff magnitude : ℕ)
    (markedPrime : a.parent.Prime) (parentDivides : a.bulk = false → a.parent ∣ magnitude)
    (checked : FifthPrintedGateWiring.accepts cutoff
      (if a.bulk then magnitude else magnitude / a.parent) a.rational.factors) :
    FifthPrintedGateWiring.accepts (max cutoff a.parent) magnitude (rationalFactors a) := by
  cases bulk : a.bulk
  · simp only [bulk, Bool.false_eq_true, ite_false] at checked
    have dvd := parentDivides bulk
    refine ⟨checked.1.trans_le (Nat.div_le_self _ _), ?_, ?_⟩
    · intro f member
      simp only [rationalFactors, bulk, Bool.false_eq_true, ite_false, List.mem_cons] at member
      rcases member with rfl | tail
      · exact ⟨markedPrime, le_max_right _ _, Nat.zero_lt_one⟩
      · obtain ⟨prime, bound, positive⟩ := checked.2.1 _ tail
        exact ⟨prime, bound.trans (le_max_left _ _), positive⟩
    · simp only [rationalFactors, bulk, Bool.false_eq_true, ite_false, SmallPart.value, pow_one]
      rw [checked.2.2, Nat.mul_div_cancel' dvd]
  · simp only [bulk, ite_true] at checked
    refine ⟨checked.1, ?_, ?_⟩
    · intro f member
      simp only [rationalFactors, bulk, ite_true] at member
      obtain ⟨prime, bound, positive⟩ := checked.2.1 _ member
      exact ⟨prime, bound.trans (le_max_left _ _), positive⟩
    · simpa only [rationalFactors, bulk, ite_true] using checked.2.2

/-- For an accepted complete rational report and a valid marked
quotient, the live common column equals the parity of the full norm. -/
theorem rational_norm (r : Request) (cutoff magnitude p : ℕ)
    (apart : ∀ a ∈ r.other, a.1 ≠ .rational p)
    (markedPrime : r.archive.parent.Prime)
    (parentDivides : r.archive.bulk = false → r.archive.parent ∣ magnitude)
    (checked : FifthPrintedGateWiring.accepts cutoff
      (if r.archive.bulk then magnitude else magnitude / r.archive.parent) r.archive.rational.factors) :
    .rational p ∈ flags r ↔ (magnitude.factorization p : ZMod 2) ≠ 0 := by
  have complete := rational_checked r.archive cutoff magnitude markedPrime parentDivides checked
  have exp := MainInternalRecognizedSearch.checkedExponent p (max cutoff r.archive.parent)
    magnitude _ complete
  rw [rational_exact r p apart, ← exp]
  cases bulk : r.archive.bulk <;>
    simp [MainInternalRecognizedSearch.ledgerExponent, rationalExponent, rationalFactors, bulk, add_comm]


end BandArchiveRationalParityCm

#print axioms BandArchiveRationalParityCm.physical
#print axioms BandArchiveRationalParityCm.rational_exact
#print axioms BandArchiveRationalParityCm.rational_norm
