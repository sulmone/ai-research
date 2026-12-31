/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalColumnVolumeCm
public import DescendantSparseProbabilityCm
public import PrivateMixedDriverTailCm

@[expose] public section

/-! The probability debit uses the ranked columns and measured
retained count of the same physically formed sparse input. -/

noncomputable section
namespace CofinalFormedSparseQuotaCm

open BitTape Filter
open BitYBackend (Rate Cost)
open ExpandedLedgerSurveyCm (Record rows)
open LatePrivateCutoffs (units)
open DescendantSparseUseCm (Order)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 7400000
set_option synthInstance.maxSize 165000

def ranked (rs : List Record) := (LatePublicSparseErasure.keys id (rows rs)).length

/-- The terminal covers include only columns that may survive the
binary sum. The remaining cover also includes the reserved marker. -/
structure Cover (rs : List Record) where
  main : Finset ℕ
  wide : Finset ℕ
  residual : Finset ℕ
  marker : 0∈residual
  flags : ∀ r∈rs,∀ k,
    SparseParityRuns.weight id k r.expanded.terms≠0 → k∈main ∨ k∈wide ∨ k∈residual

theorem ranked_bound (rs : List Record) (c : Cover rs) :
    ranked rs ≤ c.main.card+c.wide.card+c.residual.card := by
  let K := LatePublicSparseErasure.keys id (rows rs)
  have unique : K.Nodup := SparseOrderedColumns.nodup_ordered _ _
  have covered : K.toFinset⊆c.main ∪ (c.wide ∪ c.residual) := by
    intro k hk
    have key : k∈K := List.mem_toFinset.mp hk
    have inRows := (SparseOrderedColumns.mem_ordered id Function.injective_id _ k).mp key
    obtain ⟨row,atRows,inRow⟩ := List.mem_flatten.mp inRows
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp atRows
    have flag (p : ℕ) (found : p∈ExpandedRelationParityCm.keys r.expanded) :
        p∈c.main ∪ (c.wide ∪ c.residual) := by
      have bit := (SparseParityRuns.mem_flags id Function.injective_id _ p).mp found
      simpa only [Finset.mem_union] using c.flags r mem p bit
    change k∈ExpandedRelationParityCm.codes r.expanded at inRow
    cases privateBit : r.expanded.retained
    · rw [ExpandedRelationParityCm.codes,privateBit] at inRow
      exact flag k inRow
    · rw [ExpandedRelationParityCm.codes,privateBit] at inRow
      rcases List.mem_cons.mp inRow with own|seen
      · subst k
        simp only [Finset.mem_union]
        exact Or.inr (Or.inr c.marker)
      · exact flag k seen
  have caps := (Finset.card_le_card covered).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  change K.length ≤ _
  rw [←List.toFinset_card_of_nodup unique]
  simpa only [Nat.add_assoc] using caps

structure Quota (rs : List Record) (retained : ℕ) : Prop where
  positive : 0<retained
  fits : retained≤(rows rs).length
  two : 2≤(rows rs).length
  surplus : 32*ranked rs ≤ retained

private theorem enough {N n : ℕ} {B : ℚ} {rs : List Record}
    (fits : n≤(rows rs).length) (columns : ranked rs ≤ units B N)
    (kept : 32*units B N ≤ n) : Quota rs n := by
  have one : 1 ≤ units B N := Nat.pow_pos (by decide)
  exact ⟨by omega,fits,by omega,(Nat.mul_le_mul_left 32 columns).trans kept⟩

theorem ordered {N : ℕ} {B : ℚ} {original : List BitXCode.T} {decisions : List Bool}
    (o : Order original decisions) (aligned : original.length=decisions.length)
    (columns : ranked o.frames ≤ units B N) (kept : 32*units B N ≤ decisions.count true) :
    Quota o.frames (decisions.count true) :=
  enough (DescendantSparseUseCm.count_fit o aligned) columns kept

theorem native {N : ℕ} {B : ℚ} (l : PrivateMixedDriverTailCm.Ledger N)
    (columns : ranked l.records ≤ units B N) (kept : 32*units B N ≤ l.count) :
    Quota l.records l.count :=
  enough l.countFits columns kept

theorem exact_native_rows {N : ℕ} (l : PrivateMixedDriverTailCm.Ledger N) :
    (rows l.records).length=l.count :=
  (PrivateMixedRowOrderCm.exact_count l.original l.mask l.retained l.shape l.selected).2

theorem actual_volume {X : ℕ→Type} {B : ℚ} {δ wide restRate : ℝ} {others : Cost X}
    (frames : ∀ N,X N→List Record) (c : ∀ N x,Cover (frames N x))
    (Bpos : 0<(B:ℝ)) (mainDegree : 0<δ) (wideDegree : 0<wide)
    (envelope : Rate restRate others) (reserve : restRate<(B:ℝ))
    (terminal : ∀ᶠ N : ℕ in atTop,∀ x,
      (c N x).main.card ≤ CofinalColumnVolumeCm.terminal δ B N ∧
      (c N x).wide.card ≤ CofinalColumnVolumeCm.terminal wide B N ∧
      (c N x).residual.card ≤ others N x) :
    ∀ᶠ N : ℕ in atTop,∀ x,ranked (frames N x) ≤ units B N := by
  apply CofinalColumnVolumeCm.count Bpos mainDegree wideDegree envelope reserve
  filter_upwards [terminal] with N ready
  intro x
  obtain ⟨a,b,d⟩ := ready x
  exact (ranked_bound (frames N x) (c N x)).trans (by omega)

theorem native_eventual {X : ℕ→Type} {B : ℚ} {δ wide restRate : ℝ} {others : Cost X}
    (ledgers : ∀ N,X N→PrivateMixedDriverTailCm.Ledger N)
    (cover : ∀ N x,Cover (ledgers N x).records)
    (Bpos : 0<(B:ℝ)) (mainDegree : 0<δ) (wideDegree : 0<wide)
    (envelope : Rate restRate others) (reserve : restRate<(B:ℝ))
    (terminal : ∀ᶠ N : ℕ in atTop,∀ x,
      (cover N x).main.card ≤ CofinalColumnVolumeCm.terminal δ B N ∧
      (cover N x).wide.card ≤ CofinalColumnVolumeCm.terminal wide B N ∧
      (cover N x).residual.card ≤ others N x)
    (retained : ∀ᶠ N : ℕ in atTop,∀ x,32*units B N≤(ledgers N x).count) :
    ∀ᶠ N : ℕ in atTop,∀ x,Quota (ledgers N x).records (ledgers N x).count := by
  filter_upwards [actual_volume (fun N x=>(ledgers N x).records) cover Bpos mainDegree wideDegree
    envelope reserve terminal,retained] with N columns rows
  exact fun x=>native (ledgers N x) (columns x) (rows x)

theorem charged {rs : List Record} {n : ℕ} (quota : Quota rs n) (cursor : ℕ)
    (H : Set Stream) (history : Fair.Determined cursor H) :
    BitZFair.law.real (H ∩ DescendantSparseProbabilityCm.failure rs quota.positive quota.fits cursor)≤
      BitZFair.law.real H*(1/10:ℝ) :=
  DescendantSparseProbabilityCm.charged_prefix rs quota.positive quota.fits quota.two cursor H history quota.surplus

end CofinalFormedSparseQuotaCm

#print axioms CofinalFormedSparseQuotaCm.ranked_bound
#print axioms CofinalFormedSparseQuotaCm.exact_native_rows
#print axioms CofinalFormedSparseQuotaCm.native_eventual
#print axioms CofinalFormedSparseQuotaCm.charged
