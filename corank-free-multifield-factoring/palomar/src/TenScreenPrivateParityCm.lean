module

public import TenScreenPrivateSlotCm
public import PrivateParityColumnCm
public import BandArchiveRationalParityCm

public section

/-! A reached Stage 1 ten-screen row contributes its rational norm
parity and the reserved private bit. Keep the chronological row for
the private scalar view, separate from the exposed sparse row. -/
noncomputable section
namespace TenScreenPrivateParityCm

open BitTape BitXCode BitYCost
open BitYFeasible (Fast Small)
open MultiFieldAlignmentCm (Column)
open SparseParityRuns (Entry)
open BitYPrivate (rowTree factorsTree listTree)

set_option maxRecDepth 24000
set_option maxHeartbeats 3400000

structure Row where
  original : T
  factors : SmallPart.Factors

@[expose] def input (r : Row) := T.pair r.original (factorsTree r.factors)

@[expose] def room (r : Row) := (BitFlagScan.walk BitFlagScan.pair r.factors).bits + 1

@[expose] def entries (factors : SmallPart.Factors) : List (Entry Column) :=
  factors.map fun pe => (Column.rational pe.1, (pe.2 : ZMod 2))

@[expose] def codes (factors : SmallPart.Factors) :=
  (SparseParityRuns.flags Column.code (entries factors)).map Column.code

@[expose] def publicRow (factors : SmallPart.Factors) := PrivateParityColumnCm.tags true (codes factors)

@[expose] def result (r : Row) := T.pair r.original (listTree num (publicRow r.factors))

private theorem from_factors : BitYFlag.Factors input room (fun r => r.factors) :=
  ⟨fun r => by unfold room; omega, _, (Fast.input (e := input) (w := room)).right,
    fun r => BitYPrivate.factors_repr r.factors⟩

private theorem packed :
    Fast input room (fun r => BitYFlag.pack Column.code (entries r.factors)) := by
  have nums := BitYFlag.factors from_factors
  have words := BitYFlag.item (BitYFlag.pairing (.const 0) nums.1) (BitYFlag.castBit nums.2)
  simpa only [BitYFlag.pack, entries, List.map_map, Function.comp_def] using (BitYFlag.Block.map from_factors.seq
    (fun _ f => BitYFlag.entry (Column.rational f.1).code (f.2 : ZMod 2)) words).fast

private def reduce := T.app (.lam BitYFlag.reduceBody) (BitYSeed.body packed)

private def finish : T :=
  let original := T.outer.fst.fst
  .mk (.mk original T.arg.fst) (.literal (.bit true))

private def body : T :=
  let addPrivate := T.app (.literal PrivateParityColumnCm.program)
    (.mk (.literal (.bit true)) reduce)
  .app (.lam finish) addPrivate

def program := T.pair body .nil

def width (r : Row) (d : ℕ) :=
  (room r + 2) ^ BitYSeed.exp packed + BitYFlag.reduceCost (entries r.factors).length d +
    PrivateParityColumnCm.fee (codes r.factors) + 60

theorem reserved (fs : SmallPart.Factors) : 0 ∈ publicRow fs :=
  (PrivateParityColumnCm.private_entry true _).mpr rfl

theorem sparse_same_word (r s : Row) (factors : r.factors = s.factors) :
    publicRow r.factors = publicRow s.factors := congrArg publicRow factors

private theorem data_eq (xs : List Column) :
    BitYSparseMount.data Column.code xs =
      PrivateParityColumnCm.row (xs.map Column.code) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change T.pair (num x.code) (BitYSparseMount.data Column.code xs) =
      T.pair (num x.code) (PrivateParityColumnCm.row (xs.map Column.code))
    rw [ih]

private theorem list_eq (xs : List ℕ) : PrivateParityColumnCm.row xs = listTree num xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change T.pair (num x) (PrivateParityColumnCm.row xs) = T.pair (num x) (listTree num xs)
    rw [ih]

theorem counted (r : Row) (d : ℕ) (fits : ∀ e ∈ entries r.factors, e.1.code.size ≤ d) :
    Call program (input r) (.pair (result r) (.bit true)) (width r d) := by
  apply Call.body
  let ctx := TreeIO.frame body (input r) .nil
  have start := BitYSeed.priced packed r ctx.right
  have raw := BitYFlag.reduce_run Column.code Column.code_injective (entries r.factors) fits ctx
  rw [data_eq] at raw
  have norm := Within.app Within.lam start raw
  have checked := (PrivateParityColumnCm.counted true (codes r.factors)).run Within.literal
    (Within.literal.mk norm)
  let next := TreeIO.frame finish (.pair (PrivateParityColumnCm.row (publicRow r.factors)) (.bit true)) ctx
  have saved : Within T.outer.fst.fst next r.original 5 := Within.outer.left.left
  have done : Within finish next (.pair (result r) (.bit true)) 12 := by
    unfold result
    rw [← list_eq]
    exact ((saved.mk Within.arg.left).mk Within.literal).mono (by decide)
  exact (Within.app Within.lam checked done).mono (by unfold width; omega)

def block := TreeIO.body program

theorem run (r : Row) (d : ℕ) (fits : ∀ e ∈ entries r.factors, e.1.code.size ≤ d) :
    block.Exec (TreeIO.state (input r) true) (TreeIO.state (result r) true)
      (TreeIO.bill program (input r) (result r) true (width r d)) :=
  TreeIO.one (counted r d fits)

end TenScreenPrivateParityCm

#print axioms TenScreenPrivateParityCm.run
#print axioms TenScreenPrivateParityCm.sparse_same_word
