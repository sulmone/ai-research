/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedNarrowCRTPrivatePrefixCm
public import Wave3GConcreteEndpointFactorCm
import all FullPrivateParityCm

@[expose] public section

/-! Completeness of the concrete fibre: if the anchor family's screens read
`.complete hA`, and every accepted anchor endpoint is matched by an accepted
target endpoint with the same endpoint, then the target family's screens read
`.complete hT` with the same observed prefix and identical remaining bits. -/
noncomputable section
namespace Wave3GConcreteFibreAllCompleteCm

open BitTape
open KalaiClassLaw (Reduced)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalPrivateHistoryPlanCm (History)
open ReachedNarrowCRTPrivatePrefixCm (observed row)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 1200000

private theorem record_same_obs {N : ℕ} {a b : History} (input : observed a = observed b)
    (endpoint : PrivateCanonicalProduct.PairCode) (x y : ZMod N)
    (result : Option (MainPrivateScreenReports.State endpoint.a)) :
    observed (a.record ⟨endpoint, x⟩ result) = observed (b.record ⟨endpoint, y⟩ result) := by
  have same : a.rows.map row = b.rows.map row := congrArg Prod.fst input
  cases result with
  | none => simp [observed, History.record, same]
  | some s =>
    have item : row (ScheduledFullPrivateSlotCm.row (N := N) ⟨endpoint, x⟩ s) =
        row (ScheduledFullPrivateSlotCm.row (N := N) ⟨endpoint, y⟩ s) := rfl
    simp [observed, History.record, same, item]

theorem screens_complete_of_units
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {N : ℕ} (seed : Reduced N) :
    ∀ (n : ℕ) (drawsA drawsT : Fin n → Reduced N)
      (initA initT : History) (bits afterA : List Bool) (hA : History),
      observed initT = observed initA →
      (screens rh cg seed drawsA initA).read bits = some (.complete hA, afterA) →
      (∀ i : Fin n, ∀ rA,
        BitTape.Private.Endpoint.result seed (drawsA i) = .accepted rA →
          ∃ rT, BitTape.Private.Endpoint.result seed (drawsT i) = .accepted rT ∧
            rT.endpoint = rA.endpoint) →
      ∃ hT, (screens rh cg seed drawsT initT).read bits = some (.complete hT, afterA) ∧
        observed hT = observed hA := by
  intro n
  induction n with
  | zero =>
    intro drawsA drawsT initA initT bits afterA hA hobs0 hread _
    simp only [screens, FairStoppedSuffix.Reader.read, Option.some.injEq, Prod.mk.injEq,
      CofinalIdealPrivatePrefixCm.Result.complete.injEq] at hread
    rcases hread with ⟨rfl, rfl⟩
    exact ⟨initT, by simp [screens, FairStoppedSuffix.Reader.read], hobs0⟩
  | succ n ih =>
    intro drawsA drawsT initA initT bits afterA hA hobs0 hread hmatch
    cases hrA : BitTape.Private.Endpoint.result seed (drawsA 0) with
    | factor d =>
      simp [screens, hrA, FairStoppedSuffix.Reader.read] at hread
    | accepted x =>
      obtain ⟨rT, hrT, hend⟩ := hmatch 0 x hrA
      rcases x with ⟨ep, sx⟩
      rcases rT with ⟨ep', sy⟩
      change ep' = ep at hend
      subst ep'
      by_cases ha : 0 < ep.a
      · simp only [screens, hrA, dite_eq_left ha, FairStoppedSuffix.Reader.execute_bind] at hread
        cases hsc : (NumericPrivatePlanLawCm.screen rh cg (N := N) ⟨ep, sx⟩ ha).read bits with
        | none =>
          rw [hsc] at hread
          cases hread
        | some p =>
          rcases p with ⟨rep, tail⟩
          rw [hsc] at hread
          have hsame : NumericPrivatePlanLawCm.screen rh cg (N := N) ⟨ep, sy⟩ ha =
              NumericPrivatePlanLawCm.screen rh cg (N := N) ⟨ep, sx⟩ ha := rfl
          obtain ⟨hT, hreadT, hobs⟩ :=
            ih (fun j => drawsA j.succ) (fun j => drawsT j.succ)
              (initA.record ⟨ep, sx⟩ rep) (initT.record ⟨ep, sy⟩ rep) tail afterA hA
              (record_same_obs hobs0 ep sy sx rep) hread
              (fun j rA hj => hmatch j.succ rA hj)
          refine ⟨hT, ?_, hobs⟩
          simp only [screens, hrT, dite_eq_left ha, FairStoppedSuffix.Reader.execute_bind, hsame, hsc]
          exact hreadT
      · simp [screens, hrA, dite_eq_right ha, FairStoppedSuffix.Reader.read] at hread

end Wave3GConcreteFibreAllCompleteCm

#print axioms Wave3GConcreteFibreAllCompleteCm.screens_complete_of_units
