/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTPublicCm

@[expose] public section

/-! The full reached Main descendant transcript depends on ordered
endpoint norms, reached factor lists and the public callback bits. -/
noncomputable section
namespace ReachedNarrowCRTMainTranscriptCm

open BitTape BitXCode
open BitDirectPrivateSlots (Trial)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantWalkCm (Trace receipt)
open InitialMainSignedLedgerCm (ReachedRow)
open HistoryDemandNumberedCm (requests)
open ReachedNarrowCRTPublicCm (same_descendant)

set_option maxRecDepth 38000
set_option maxHeartbeats 6600000
set_option synthInstance.maxSize 120000

def PublicRow {N : ℕ} (a b : Row N) : Prop :=
  a.original.endpoint.a=b.original.endpoint.a ∧ a.factors=b.factors

theorem main {N : ℕ} {src : Trial N} {field ctx : T} {lo hi Q r C W i : ℕ}
    {left right : List (Row N)} {xs ys : List T} {before afterA afterB : List Bool}
    {workA workB : ℕ}
    (a : Trace field ctx lo hi Q r C W src i left xs before afterA workA)
    (b : Trace field ctx lo hi Q r C W src i right ys before afterB workB)
    (same : List.Forall₂ PublicRow left right) :
    xs=ys ∧ afterA=afterB := by
  induction a generalizing right ys afterB workB with
  | done i bits =>
    cases same
    cases b
    exact ⟨rfl,rfl⟩
  | @next i row rest records bits middle tail out later fits reached tailTrace ih =>
    cases same with
    | @cons x y ls rs common restSame =>
      cases b with
      | @next i' y' rs other bits' middle' tail' out' later' fits' seen' rest' =>
        have h := same_descendant src Q r row y common.1 common.2 bits out out' middle middle' reached seen'
        have suffix : middle=middle' := h.2
        subst middle'
        obtain ⟨pending,endBits⟩ := ih rest' restSame
        have head : receipt lo hi i Q r row out=receipt lo hi i Q r y out' :=
          congrArg (PrivateDescendantTagsCm.output lo hi i) h.1
        exact ⟨congrArg₂ List.cons head pending,endBits⟩

def observed {N : ℕ} (rs : List (ReachedRow N)) :=
  rs.map (fun r=>(r.index,r.answer))

theorem same_observed {N : ℕ} {left right : List (ReachedRow N)}
    (same : List.Forall₂ (fun a b=>a.index=b.index ∧ a.answer=b.answer) left right) :
    observed left=observed right := by
  induction same with
  | nil => rfl
  | @cons a b ls rs first tail ih =>
    exact congrArg₂ List.cons (Prod.ext first.1 first.2) ih

theorem same_demand {N : ℕ} {left right : List (ReachedRow N)}
    (same : List.Forall₂ (fun a b=>a.index=b.index ∧ a.answer=b.answer) left right)
    (lo hi : ℕ) (past : List CorrectedPrivateSurveyCm.Public) :
    (observed left).map (CappedPrivateDescendantDemandCm.frame lo hi) =
      (observed right).map (CappedPrivateDescendantDemandCm.frame lo hi) ∧
    CappedPrivateDescendantDemandCm.requests lo hi (observed left) =
      CappedPrivateDescendantDemandCm.requests lo hi (observed right) ∧
    requests lo hi (observed left) past=requests lo hi (observed right) past := by
  rw [same_observed same]
  exact ⟨rfl,rfl,rfl⟩

end ReachedNarrowCRTMainTranscriptCm

#print axioms ReachedNarrowCRTMainTranscriptCm.main
#print axioms ReachedNarrowCRTMainTranscriptCm.same_demand
