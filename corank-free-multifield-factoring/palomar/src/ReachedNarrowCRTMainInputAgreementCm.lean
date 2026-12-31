/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTPrivatePrefixCm
public import ReachedNarrowCRTMainTranscriptCm
public import MainJoinedSignedDriverCm
import all FullPrivateParityCm

@[expose] public section

/-! The capped native private history supplies the exact public row
inputs of the retimed signed Main reader on the same stopped suffix. -/
noncomputable section
namespace ReachedNarrowCRTMainInputAgreementCm

open BitTape BitXCode
open FairStoppedSuffix FairStoppedSuffix.Reader
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantWalkCm (receipt)
open ReachedNarrowCRTPrivatePrefixCm (observed)
open ReachedNarrowCRTMainTranscriptCm (PublicRow)
open CofinalPrivateHistoryPlanCm (History)
open RetimedMainCallbackCm (Plan)
open BitTape.Private.Entry (Setting)
open MainJoinedSignedDriverCm (readRows)
open MainHybridFairReaderCm (root)
open MainStreamedDebitCm (parse)
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 5500000

def rowPublic {N : ℕ} (r : Row N) : T × SmallPart.Factors :=
  ReachedNarrowCRTPrivatePrefixCm.row (FullPrivateParityCm.augmented r.retained)

private theorem each {N : ℕ} {x y : Row N} (same : rowPublic x = rowPublic y) : PublicRow x y := by
  have form := congrArg Prod.fst same
  have magnitude : num x.original.endpoint.a = num y.original.endpoint.a :=
    congrArg T.left form
  exact ⟨BitYLocal.num_inj magnitude, congrArg Prod.snd same⟩

private theorem paired {N : ℕ} {xs ys : List (Row N)} (same : xs.map rowPublic = ys.map rowPublic) :
    List.Forall₂ PublicRow xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons _ _ => cases same
  | cons x rest ih =>
    cases ys with
    | nil => cases same
    | cons y more =>
      obtain ⟨one, tail⟩ := List.cons.inj same
      exact .cons (each one) (ih tail)

/-- The physical chronological cap only trims the shared projection.
Each literal capped record retains its original private scalar. -/
theorem capped_rows {N : ℕ} {a b : History} (same : observed a = observed b) (cap : ℕ)
    {xs ys : List (Row N)}
    (left : xs.map (fun r => FullPrivateParityCm.augmented r.retained) = a.rows.take cap)
    (right : ys.map (fun r => FullPrivateParityCm.augmented r.retained) = b.rows.take cap) :
    List.Forall₂ PublicRow xs ys := by
  have view := (ReachedNarrowCRTPrivatePrefixCm.capped same cap).1
  rw [← left, ← right, List.map_map, List.map_map] at view
  exact paired view

private theorem same_reply {N : ℕ} {x y : Row N} (same : PublicRow x y)
    (lo hi i Q r : ℕ) (out : Outcome N Records) :
    receipt lo hi i Q r x out = receipt lo hi i Q r y out := by
  unfold receipt
  cases out with
  | failed => rfl
  | factor _ _ => rfl
  | row records =>
    have gate : CappedPrivateDescendantSlotCm.accepted Q r x records =
        CappedPrivateDescendantSlotCm.accepted Q r y records := by
      unfold CappedPrivateDescendantSlotCm.accepted
      rw [same.1, same.2]
    simp only [CappedPrivateDescendantSlotCm.result, gate]

theorem native {N k : ℕ} (c : Plan N) (a : Setting k N) (lo hi : ℕ)
    {xs ys : List (Row N)} (same : List.Forall₂ PublicRow xs ys) (i : ℕ) :
    readRows c a lo hi i xs = readRows c a lo hi i ys := by
  induction same generalizing i with
  | nil => rfl
  | @cons x y xs ys head tail ih =>
    simp only [readRows, head.2]
    apply congrArg (Reader.bind (parse (root c a) y.factors))
    funext reply
    rw [ih (i+1)]
    apply congrArg (Reader.bind (readRows c a lo hi (i+1) ys))
    funext rest
    rw [same_reply head lo hi i a.s.Q a.s.r reply]

end ReachedNarrowCRTMainInputAgreementCm

#print axioms ReachedNarrowCRTMainInputAgreementCm.capped_rows
#print axioms ReachedNarrowCRTMainInputAgreementCm.native
