/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalIdealPrivatePrefixCm
public import ReachedNarrowCRTSelectionCm
import all FullPrivateParityCm

@[expose] public section

/-! On the same public word, completed private screen prefixes expose
one public history and stop at the same cut across an endpoint fibre. -/
noncomputable section
namespace ReachedNarrowCRTPrivatePrefixCm

open BitTape BitXCode
open FairStoppedSuffix FairStoppedSuffix.Reader
open KalaiClassLaw (Reduced)
open KalaiCompositeRow (Classes canonical classEquiv)
open KalaiCompositeHalving RamifiedTranslation
open Wave3GCRTEndpointCertificate (Fibre)
open ReachedCRTCompactCm (Captured)
open CofinalIdealPrivatePrefixCm (screens Result)
open CofinalPrivateHistoryPlanCm (History empty)
open NumericPrivatePlanLawCm (screen)
open MainPrivateScreenReports (State)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6500000

def row (r : TenScreenPrivateParityCm.Row) : T × SmallPart.Factors :=
  (r.original.left.left, r.factors)

def observed (h : History) : List (T × SmallPart.Factors) × Bool :=
  (h.rows.map row, h.last)

theorem capped {a b : History} (same : observed a = observed b) (cap : ℕ) :
    (a.rows.take cap).map row = (b.rows.take cap).map row ∧ a.last = b.last := by
  obtain ⟨rows, status⟩ := Prod.mk.inj same
  exact ⟨by simpa only [List.map_take] using congrArg (fun rs => rs.take cap) rows, status⟩

private theorem record_same {N : ℕ} {a b : History} (input : observed a = observed b)
    (endpoint : PrivateCanonicalProduct.PairCode) (x y : ZMod N) (result : Option (State endpoint.a)) :
    observed (a.record ⟨endpoint,x⟩ result) = observed (b.record ⟨endpoint,y⟩ result) := by
  have same : a.rows.map row = b.rows.map row := congrArg Prod.fst input
  cases result with
  | none => simp [observed, History.record, same]
  | some s =>
    have item : row (ScheduledFullPrivateSlotCm.row (N := N) ⟨endpoint,x⟩ s) =
        row (ScheduledFullPrivateSlotCm.row (N := N) ⟨endpoint,y⟩ s) := rfl
    simp [observed, History.record, same, item]

/-- The hypotheses compare canonical endpoint codes only when both
raw draws continue. A proper-factor branch needs no common history. -/
theorem completed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {N n : ℕ}
    (seed : Reduced N) (left right : Fin n → Reduced N)
    (common : ∀ i {x y : PrivateChronological.Row N},
      BitTape.Private.Endpoint.result seed (left i) = .accepted x →
      BitTape.Private.Endpoint.result seed (right i) = .accepted y → x.endpoint = y.endpoint)
    {startA startB doneA doneB : History} (history : observed startA = observed startB)
    {bits restA restB : List Bool}
    (a : (screens rh grh seed left startA).read bits = some (.complete doneA,restA))
    (b : (screens rh grh seed right startB).read bits = some (.complete doneB,restB)) :
    observed doneA = observed doneB ∧ restA = restB := by
  induction n generalizing startA startB doneA doneB bits restA restB with
  | zero =>
    have first : Result.complete startA = Result.complete doneA ∧ bits = restA :=
      Prod.mk.inj (Option.some.inj a)
    have second : Result.complete startB = Result.complete doneB ∧ bits = restB :=
      Prod.mk.inj (Option.some.inj b)
    exact ⟨(congrArg observed (Result.complete.inj first.1)).symm.trans
      (history.trans (congrArg observed (Result.complete.inj second.1))),
      first.2.symm.trans second.2⟩
  | succ n ih =>
    cases l : BitTape.Private.Endpoint.result seed (left 0) with
    | factor d => simp [screens, l, Reader.read] at a
    | accepted x =>
      cases r : BitTape.Private.Endpoint.result seed (right 0) with
      | factor d => simp [screens, r, Reader.read] at b
      | accepted y =>
        have same := common 0 l r
        rcases x with ⟨ep, sx⟩
        rcases y with ⟨ep', sy⟩
        change ep = ep' at same
        subst ep'
        by_cases positive : 0 < ep.a
        · simp only [screens, l, dite_eq_left positive, Reader.execute_bind] at a
          simp only [screens, r, dite_eq_left positive, Reader.execute_bind] at b
          have sameReader : screen rh grh (N := N) ⟨ep,sx⟩ positive =
              screen rh grh (N := N) ⟨ep,sy⟩ positive := rfl
          rw [← sameReader] at b
          cases read : (screen rh grh (N := N) ⟨ep,sx⟩ positive).read bits with
          | none =>
            rw [read] at a
            cases a
          | some found =>
            obtain ⟨report,tail⟩ := found
            rw [read] at a b
            exact ih (fun i => left i.succ) (fun i => right i.succ)
              (fun i {_ _} hx hy => common i.succ hx hy) (record_same history ep sx sy report) a b
        · simp [screens, l, dite_eq_right positive, Reader.read] at a

theorem fibre (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {u v raw : ℕ} [Fact (2<u)] [Fact (2<v)]
    (startClass : Classes u v) {ends : Fin raw → Classes u v}
    (unit : IsUnit ((canonical startClass).norm : A u v)) (left right : Fibre startClass ends)
    {bits restA restB : List Bool} {doneA doneB : History}
    (a : (screens rh grh (classEquiv.symm startClass)
      (fun i => classEquiv.symm (left i).val) empty).read bits = some (.complete doneA,restA))
    (b : (screens rh grh (classEquiv.symm startClass)
      (fun i => classEquiv.symm (right i).val) empty).read bits = some (.complete doneB,restB)) :
    observed doneA = observed doneB ∧ restA = restB := by
  apply completed rh grh (classEquiv.symm startClass)
    (fun i => classEquiv.symm (left i).val) (fun i => classEquiv.symm (right i).val) _ rfl a b
  intro i x y seenX seenY
  let xAt : Captured startClass left :=
    ⟨i, classEquiv.symm (left i).val, classEquiv.apply_symm_apply _, x, seenX⟩
  let yAt : Captured startClass right :=
    ⟨i, classEquiv.symm (right i).val, classEquiv.apply_symm_apply _, y, seenY⟩
  exact ReachedNarrowCRTSelectionCm.endpoints_equal startClass unit xAt yAt rfl

end ReachedNarrowCRTPrivatePrefixCm

#print axioms ReachedNarrowCRTPrivatePrefixCm.completed
#print axioms ReachedNarrowCRTPrivatePrefixCm.fibre
