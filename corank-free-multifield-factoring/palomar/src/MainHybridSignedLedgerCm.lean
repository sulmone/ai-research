/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridRunCm
public import MainActualResidentDispatchCm
public import InitialMainSignedLedgerCm

@[expose] public section

/-! Run the actual retimed Main callback on every retained private
row. Preserve the reached signed word and the absolute private ordinal. -/
noncomputable section
namespace MainHybridSignedLedgerCm

open BitTape BitXCode BitYCost
open BitTape.Packing (batch)
open BitTape.Private.Entry (Setting Served)
open MainSettledSettingCm (coordinates)
open RetimedMainCallbackCm (Plan)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantWalkCm (Trace)
open InitialMainSignedLedgerCm (ReachedRow)
open MainHybridRunCm (Ready Paid desk fuel)
open MainResidentFloorWorkCm (engine fixed)
open BitReachedDescentCharge (perLaunchBudget)

set_option maxRecDepth 28500
set_option maxHeartbeats 4300000

variable {k N S U W top : ℕ} {c : Plan N} {a : Setting k N} {cost : ℕ → ℕ → ℕ}
variable {tag levels probes : T}

def block := InitialMainSignedLedgerCm.block 0 engine coordinates

theorem coordinates_read (ready : MainActualResidentDispatchCm.Bound c a tag levels probes) :
    Call coordinates a.key (.pair (num a.s.Q) (num a.s.r)) 20 := by
  rw [ready]
  apply Call.body
  exact (Within.arg.right.left.right.left.mk Within.arg.right.left.right.right.left).mono (by decide)

theorem served (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : N.size+1≤W) (outputFits : Private.Source.output N (desk N U) (fuel N)≤W)
    (budget : top+fixed W (fuel N)≤perLaunchBudget N) :
    Served engine a.key N W (MainHybridReaderCm.source c a) := by
  intro p prime small bits tail o returned
  obtain ⟨used,yes,fits,ran⟩ := MainHybridRunCm.run ready paid prime small inputFits outputFits returned
  exact ⟨used,yes,fits,ran.mono budget⟩

theorem reached (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : N.size+1≤W) (outputFits : Private.Source.output N (desk N U) (fuel N)≤W)
    (budget : top+fixed W (fuel N)≤perLaunchBudget N)
    (m : Store InitialMainSignedLedgerCm.Cap Cell) (lo hi : ℕ) (pos : 0<N)
    {i : ℕ} {rows : List (Row N)} {receipts : List T} {coins tail : List Bool} {work : ℕ}
    (trace : Trace coordinates a.key lo hi a.s.Q a.s.r 20 W (MainHybridReaderCm.source c a)
      i rows receipts coins tail work) (ledger : List Cell)
    (saved : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rows.map fun row => FullPrivateParityCm.augmented row.retained)).reverse) :
    ∃ (completed : List (ReachedRow N)) (used : List Bool),
      completed.map ReachedRow.row = rows ∧ completed.map ReachedRow.index = List.range' i rows.length ∧
      completed.map (ReachedRow.receipt lo hi) = receipts ∧ coins=used++tail ∧
      block.Exec (CappedPrivateDescendantBatchCm.input m N lo hi a.key i ledger)
        (CappedPrivateDescendantBatchCm.output m N lo hi a.key (i+rows.length)
          ((batch (ReachedRow.output 0 lo hi) completed).reverse ++ ledger))
        used (CappedPrivateDescendantBatchCm.loadPrice rows+1+((completed.map ReachedRow.work).sum+1)) :=
  InitialMainSignedLedgerCm.run m 0 coordinates a.key lo hi a.s.Q a.s.r 20 W pos
    (coordinates_read mounted) (served ready paid inputFits outputFits budget) trace ledger saved

end MainHybridSignedLedgerCm

#print axioms MainHybridSignedLedgerCm.reached
