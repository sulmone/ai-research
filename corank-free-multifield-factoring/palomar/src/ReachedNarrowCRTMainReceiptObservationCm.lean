/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTMainTranscriptCm

@[expose] public section

/-! Common literal numbered Main replies imply exactly the public
ordinal and typed outcome agreement needed by the retained CRT ledger. -/
noncomputable section
namespace ReachedNarrowCRTMainReceiptObservationCm

open BitTape BitXCode
open BitYPrivate (listTree)
open BitTape.Private.Log (atomTree pointTree factorsTree wordTree recordTree recordsTree)
open BitTape.Private.FactorScan (tree)
open MainInternalChildLoop (Outcome)
open InitialMainSignedLedgerCm (ReachedRow)
open ReachedNarrowCRTMainTranscriptCm (observed)

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4800000

private theorem list_inj {X : Type} {encode : X → T} (injective : Function.Injective encode) :
    Function.Injective (listTree encode) := by
  intro xs ys same
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => cases same
  | cons x rest ih =>
    cases ys with
    | nil => cases same
    | cons y more =>
      have eq : T.pair (encode x) (listTree encode rest) = T.pair (encode y) (listTree encode more) := same
      exact congrArg₂ List.cons (injective (T.pair.inj eq).1) (ih (T.pair.inj eq).2)

private theorem point_inj : Function.Injective pointTree := by
  intro x y same
  have wire : T.pair (num x.1) (num x.2) = T.pair (num y.1) (num y.2) := same
  exact Prod.ext (BitYLocal.num_inj (T.pair.inj wire).1) (BitYLocal.num_inj (T.pair.inj wire).2)

private theorem atom_inj : Function.Injective atomTree := by
  intro x y same
  have parent : x.parent = y.parent := BitYLocal.num_inj (congrArg T.left same)
  have point : x.point = y.point := point_inj (congrArg (fun t => t.right.left) same)
  have rational : x.rational = y.rational := list_inj point_inj
    (congrArg (fun t => t.right.right.left) same)
  have algebraic : x.algebraic = y.algebraic := list_inj point_inj
    (congrArg (fun t => t.right.right.right.left) same)
  cases x
  cases y
  cases parent
  cases point
  cases rational
  cases algebraic
  rfl

private theorem record_inj : Function.Injective recordTree := by
  intro x y same
  have wire : T.pair (pointTree x.1) (wordTree x.2) =
      T.pair (pointTree y.1) (wordTree y.2) := same
  exact Prod.ext (point_inj (T.pair.inj wire).1) (list_inj atom_inj (T.pair.inj wire).2)

theorem outcome_inj {N : ℕ} : Function.Injective (tree (N := N)) := by
  intro x y same
  cases x with
  | failed =>
    cases y with
    | failed => rfl
    | row _ => cases same
    | factor _ _ => cases same
  | row a =>
    cases y with
    | failed => cases same
    | row b =>
      have eq : recordsTree a = recordsTree b := congrArg T.right same
      exact congrArg Outcome.row (list_inj record_inj eq)
    | factor _ _ => cases same
  | factor a ha =>
    cases y with
    | failed => cases same
    | row _ => cases same
    | factor b hb =>
      have eq : a = b := BitYLocal.num_inj (congrArg T.right same)
      subst b
      rfl

theorem one {N lo hi : ℕ} {l r : ReachedRow N} (same : l.receipt lo hi = r.receipt lo hi) :
    l.index = r.index ∧ l.answer = r.answer := by
  have numbering : num l.index = num r.index := congrArg (fun t => t.left.left) same
  have result : tree l.answer = tree r.answer := congrArg (fun t => t.left.right) same
  exact ⟨BitYLocal.num_inj numbering, outcome_inj result⟩

theorem native {N lo hi : ℕ} {left right : List (ReachedRow N)}
    (same : left.map (ReachedRow.receipt lo hi) = right.map (ReachedRow.receipt lo hi)) :
    observed left = observed right := by
  apply ReachedNarrowCRTMainTranscriptCm.same_observed
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => exact .nil
    | cons _ _ => cases same
  | cons l ls ih =>
    cases right with
    | nil => cases same
    | cons r rs =>
      obtain ⟨head, tail⟩ := List.cons.inj same
      exact .cons (one head) (ih tail)

end ReachedNarrowCRTMainReceiptObservationCm

#print axioms ReachedNarrowCRTMainReceiptObservationCm.outcome_inj
#print axioms ReachedNarrowCRTMainReceiptObservationCm.native
