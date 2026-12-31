/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainCappedPrefixDebitCm
public import CofinalIdealWinningFloorCm

@[expose] public section

/-! A failure among eligible rows of the actual capped list has the
same absolute price as the Main cascade estimate. -/
noncomputable section
namespace CofinalMainCappedPrefixChanceCm

open BitTape BitXCode Filter Real IntegerInputScales
open BitTape.Private.Entry (Setting)
open FairStoppedSuffix FairStoppedSuffix.Reader
open RetimedMainCallbackCm (Plan)
open CappedPrivateDescendantSlotCm (Row)
open MainHybridFairReaderCm (root)
open MainStreamedDebitCm (SoundSource)
open MainJoinedSignedDriverCm (readRows failedReceipt)
open CofinalMainCappedPrefixDebitCm (charged expected)
open CofinalIdealWinningFloorCm (Word readEvent read_mass)
open MainInternalDepthFirst (budgetScale)
open FifthOwnRationalPopulation (rationalCutoff)
open PrivateVirtualUniform (prob indicator)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 8100000

private theorem integral {N : ℕ} (eligible : Row N→Prop) (rows : List (Row N)) (xs : List T) :
    ∃ d : ℕ,charged eligible rows xs=d := by
  induction rows generalizing xs with
  | nil => exact ⟨0, by simp [charged]⟩
  | cons row rows ih =>
    cases xs with
    | nil => exact ⟨0, by simp [charged]⟩
    | cons r rs =>
      obtain ⟨d,sum⟩ := ih rs
      by_cases yes : eligible row
      · by_cases failed : r.left.right.left=T.tag 0
        · refine ⟨1+d,?_⟩
          simp only [charged,ite_eq_left yes,failedReceipt,ite_eq_left failed,sum,Nat.cast_add,Nat.cast_one]
        · exact ⟨d,by simp only [charged,ite_eq_left yes,failedReceipt,ite_eq_right failed,zero_add,sum]⟩
      · exact ⟨d,by simp only [charged,ite_eq_right yes,zero_add,sum]⟩

private theorem missed {N : ℕ} (eligible : Row N→Prop) (rows : List (Row N)) (receipts : List T) :
    indicator (0<charged eligible rows receipts) ≤ charged eligible rows receipts := by
  obtain ⟨d,sum⟩ := integral eligible rows receipts
  rw [indicator,sum]
  split
  · rename_i positive
    exact Nat.one_le_cast.mpr (Nat.cast_pos.mp positive)
  · exact Nat.cast_nonneg d

theorem finite :
    ∀ᶠ N : ℕ in atTop,∀ {k : ℕ} (c : Plan N) (a : Setting k N) (lo hi i : ℕ) (rows : List (Row N))
      (eligible : Row N→Prop) (budget : ℕ),
      rows.length ≤ rationalCutoff N →
      (∀ row∈rows,row.original.endpoint.a ≤ N) →
      (∀ row∈rows,SoundSource a.s.Q a.s.r (MainHybridReaderCm.source c a) row.factors) →
      (∀ row∈rows,eligible row → ∀ pe∈row.factors,
        (root c a pe.1).mean MainStreamedDebitCm.failed≤1/(budgetScale N:ℝ)) →
      (readRows c a lo hi i rows).depth ≤ budget →
      prob (fun w : Word budget=>readEvent (readRows c a lo hi i rows)
        (fun rs=>0<charged eligible rows rs) (List.ofFn w)) ≤ exp (-H N) := by
  filter_upwards [CofinalMainCascadeDebitCm.capacity] with N cap
  intro k c a lo hi i rows eligible budget card fit sound good depth
  rw [read_mass _ _ budget depth]
  exact ((RoughFieldProbeComposition.mean_mono_reached _ _ _ (fun xs _=>missed eligible rows xs)).trans
    (expected c a lo hi eligible (by positivity) rows fit sound good i)).trans (cap rows.length card)

end CofinalMainCappedPrefixChanceCm

#print axioms CofinalMainCappedPrefixChanceCm.finite
