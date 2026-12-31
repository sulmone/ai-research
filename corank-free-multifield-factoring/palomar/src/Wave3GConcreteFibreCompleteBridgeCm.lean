/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteFibreAllCompleteCm
public import ReachedCRTCompactCm
public import KalaiCompositeAmbient
import all KalaiCompositeAmbient

@[expose] public section

/-! Bridge: combine the concrete-fibre completeness theorem with the spill
reduction to obtain, for every fibre point, a complete target screen reading
with the same observed prefix, and a captured slot for every index. -/

noncomputable section
namespace Wave3GConcreteFibreCompleteBridgeCm

open BitTape
open KalaiClassLaw (Reduced)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalPrivateHistoryPlanCm (History)
open ReachedNarrowCRTPrivatePrefixCm (observed)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 1200000

/-- If the anchor screens read `.complete h`, then every draw is accepted. -/
theorem screens_complete_all_accepted
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {N : ℕ} (seed : Reduced N) :
    ∀ (n : ℕ) (draws : Fin n → Reduced N) (init : History)
      (bits after : List Bool) (h : History),
      (screens rh cg seed draws init).read bits = some (.complete h, after) →
      ∀ i : Fin n, ∃ r, BitTape.Private.Endpoint.result seed (draws i) = .accepted r := by
  intro n
  induction n with
  | zero =>
    intro draws init bits after h _ i
    exact Fin.elim0 i
  | succ n ih =>
    intro draws init bits after h hread i
    cases hr : BitTape.Private.Endpoint.result seed (draws 0) with
    | factor d =>
      simp [screens, hr, FairStoppedSuffix.Reader.read] at hread
    | accepted x =>
      rcases x with ⟨ep, sx⟩
      by_cases ha : 0 < ep.a
      · simp only [screens, hr, dite_eq_left ha, FairStoppedSuffix.Reader.execute_bind] at hread
        cases hsc : (NumericPrivatePlanLawCm.screen rh cg (N := N) ⟨ep, sx⟩ ha).read bits with
        | none =>
          rw [hsc] at hread
          cases hread
        | some p =>
          rcases p with ⟨rep, tail⟩
          rw [hsc] at hread
          refine Fin.cases ?_ ?_ i
          · exact ⟨⟨ep, sx⟩, hr⟩
          · intro j
            exact ih (fun k => draws k.succ) (init.record ⟨ep, sx⟩ rep) tail after h hread j
      · simp [screens, hr, dite_eq_right ha, FairStoppedSuffix.Reader.read] at hread

/-- The main bridge: every fibre point yields a complete target reading with
the same observed prefix, and every slot is captured. -/
theorem fibre_all_complete_and_captured
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {u v raw : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (start : KalaiCompositeRow.Classes u v)
    (draws : Fin raw → KalaiCompositeRow.Classes u v)
    (a afterA : List Bool)
    (hA : CofinalPrivateHistoryPlanCm.History)
    (hreadA : (CofinalIdealPrivatePrefixCm.screens rh cg
        (KalaiCompositeRow.classEquiv.symm start)
        (fun i => KalaiCompositeRow.classEquiv.symm (draws i))
        CofinalPrivateHistoryPlanCm.empty).read a = some (.complete hA, afterA))
    (hmatch : ∀ (t : Wave3GCRTEndpointCertificate.Fibre start
        (KalaiCompositeAmbient.endpointClasses start draws)) (i : Fin raw) rA,
        BitTape.Private.Endpoint.result (KalaiCompositeRow.classEquiv.symm start)
          (KalaiCompositeRow.classEquiv.symm (draws i)) = .accepted rA →
        ∃ rT, BitTape.Private.Endpoint.result (KalaiCompositeRow.classEquiv.symm start)
          (KalaiCompositeRow.classEquiv.symm (t i).val) = .accepted rT ∧
          rT.endpoint = rA.endpoint) :
    ∀ t : Wave3GCRTEndpointCertificate.Fibre start
        (KalaiCompositeAmbient.endpointClasses start draws),
      (∃ hT, (CofinalIdealPrivatePrefixCm.screens rh cg
          (KalaiCompositeRow.classEquiv.symm start)
          (fun i => KalaiCompositeRow.classEquiv.symm (t i).val)
          CofinalPrivateHistoryPlanCm.empty).read a = some (.complete hT, afterA) ∧
        ReachedNarrowCRTPrivatePrefixCm.observed hT =
          ReachedNarrowCRTPrivatePrefixCm.observed hA) ∧
      (∀ i : Fin raw, ∃ r : ReachedCRTCompactCm.Captured start t, r.slot = i) := by
  intro t
  have hobs0 : ReachedNarrowCRTPrivatePrefixCm.observed
      (CofinalPrivateHistoryPlanCm.empty : CofinalPrivateHistoryPlanCm.History) =
      ReachedNarrowCRTPrivatePrefixCm.observed
        (CofinalPrivateHistoryPlanCm.empty : CofinalPrivateHistoryPlanCm.History) := rfl
  obtain ⟨hT, hreadT, hobs⟩ :=
    Wave3GConcreteFibreAllCompleteCm.screens_complete_of_units rh cg
      (KalaiCompositeRow.classEquiv.symm start) raw
      (fun i => KalaiCompositeRow.classEquiv.symm (draws i))
      (fun i => KalaiCompositeRow.classEquiv.symm (t i).val)
      CofinalPrivateHistoryPlanCm.empty CofinalPrivateHistoryPlanCm.empty
      a afterA hA hobs0 hreadA (hmatch t)
  refine ⟨⟨hT, hreadT, hobs⟩, ?_⟩
  intro i
  obtain ⟨r, hr⟩ :=
    screens_complete_all_accepted rh cg (KalaiCompositeRow.classEquiv.symm start) raw
      (fun j => KalaiCompositeRow.classEquiv.symm (t j).val)
      CofinalPrivateHistoryPlanCm.empty a afterA hT hreadT i
  exact ⟨⟨i, KalaiCompositeRow.classEquiv.symm (t i).val,
    KalaiCompositeRow.classEquiv.apply_symm_apply _, r, hr⟩, rfl⟩

end Wave3GConcreteFibreCompleteBridgeCm

#print axioms Wave3GConcreteFibreCompleteBridgeCm.fibre_all_complete_and_captured
