module

public import ScheduledPrivateFibreCm
public import ScheduledPrivateFactorCm

@[expose] public section

/-! A visited raw coordinate that reaches the ordinary row branch
cannot be blocked in Brown's CRT fibre. A blocked class encountered
after a unit start reaches a proper divisor on the early branch. -/
noncomputable section
namespace ScheduledPrivateClassGuardCm

open BitTape BitXCode
open KalaiClassLaw (Reduced)
open KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open PrivateCanonicalProduct (PairCode)
open PrivateChronological (canonPair canonPair_norm canonPair_class)
open PrivateChronologicalAdaptive (Verified endPair Bad)
open ScheduledPrivateTraceCm (Visit)
open Wave3GCRTEndpointCertificate (Fibre)

variable {u v raw : ℕ} [Fact (2 < u)] [Fact (2 < v)]
variable {ends : Fin raw → Classes u v}

private theorem represented_end (start : Classes u v) (t : Fibre start ends) (i : Fin raw) :
    endPair (canonPair start) (canonPair (t i).val) = canonPair (ends i) := by
  unfold endPair
  rw [canonPair_class, canonPair_class]
  exact congrArg canonPair (by
    simpa only [Function.comp_apply, canonical_represents] using (t i).property)

theorem visited_unblocked (start : Classes u v) (t : Fibre start ends)
    (I : Reduced (u*v)) (initial : classEquiv I = start)
    (unit : IsUnit ((canonical start).norm : A u v))
    (visited : Finset (Fin raw)) (draw : Fin raw → Reduced (u*v))
    (classes : ∀ i, classEquiv (draw i) = (t i).val)
    (accepted : ∀ i ∈ visited, ∃ r, BitTape.Private.Endpoint.result I (draw i) = .accepted r) :
    ¬ blocked start ends visited t := by
  rintro (startBlocked | ⟨i,seen,drawBlocked | endBlocked⟩)
  · exact startBlocked unit
  · obtain ⟨row, hit⟩ := accepted i seen
    have verified := ReachedCRTCompactCm.endpoint_verified start (t i).val I (draw i)
      initial (classes i) unit row hit
    exact verified.2.1 (Or.inl (by rwa [canonPair_norm]))
  · obtain ⟨row, hit⟩ := accepted i seen
    have verified := ReachedCRTCompactCm.endpoint_verified start (t i).val I (draw i)
      initial (classes i) unit row hit
    exact verified.2.1 (Or.inr (by rwa [represented_end start t i, canonPair_norm]))

theorem visits_unblocked (I : Reduced (u*v)) (vs : List (Visit I))
    {ends : Fin vs.length → Classes u v} (start : Classes u v) (t : Fibre start ends)
    (initial : classEquiv I = start) (unit : IsUnit ((canonical start).norm : A u v))
    (visited : Finset (Fin vs.length)) (classes : ∀ i, classEquiv (vs.get i).draw = (t i).val) :
    ¬ blocked start ends visited t :=
  visited_unblocked start t I initial unit visited (fun i => (vs.get i).draw) classes
    (fun i _ => ⟨(vs.get i).row, (vs.get i).endpoint⟩)

theorem early_factor_proper (I J : Reduced (u*v))
    (unit : IsUnit ((canonical (classEquiv I)).norm : A u v))
    (d : ℕ) (hit : BitTape.Private.Endpoint.result I J = .factor d) :
    proper (u*v) d ∧ Bad (canonPair (classEquiv I)) (canonPair (classEquiv J)) := by
  have spec := PrivateChronologicalAdaptive.step_spec (canonPair (classEquiv I)) (canonPair (classEquiv J))
    (by rwa [canonPair_norm])
  rw [ReachedCRTCompactCm.canonical_code, ReachedCRTCompactCm.canonical_code] at spec
  change PrivateChronological.step (u*v) (PairCode.ofAccepted I) (PairCode.ofAccepted J) = .factor d at hit
  rw [hit] at spec
  exact spec

theorem blocked_visit_factor (start : Classes u v) (t : Fibre start ends) (i : Fin raw)
    (I J : Reduced (u*v)) (initial : classEquiv I = start) (hidden : classEquiv J = (t i).val)
    (unit : IsUnit ((canonical start).norm : A u v))
    (bad : ¬IsUnit ((canonical (t i).val).norm : A u v) ∨
      ¬IsUnit ((canonical (ends i)).norm : A u v)) :
    ∃ d, BitTape.Private.Endpoint.result I J = .factor d ∧ proper (u*v) d := by
  cases e : BitTape.Private.Endpoint.result I J with
  | factor d => exact ⟨d, rfl, (early_factor_proper I J (initial.symm ▸ unit) d e).1⟩
  | accepted r =>
    have verified := ReachedCRTCompactCm.endpoint_verified start (t i).val I J initial hidden unit r e
    exfalso
    apply verified.2.1
    simpa only [Bad, canonPair_norm, represented_end start t i] using bad

/-- A blocked start reaches the existing physical start guard before
any raw slot runs. Its numeric payload is a proper divisor. -/
theorem blocked_start_guard (I : Reduced (u*v))
    (bad : ¬IsUnit ((canonical (classEquiv I)).norm : A u v)) :
    ∃ d, proper (u*v) d ∧
      BitYCost.Call BitTape.Private.Endpoint.guardCode (BitTape.Private.Endpoint.guardRequest I)
        (.pair (.pair (num d) .nil) (.bit false)) (BitYGuarded.allCost (u*v)) := by
  have pairNorm := congrArg PairCode.a (ReachedCRTCompactCm.canonical_code I)
  change (canonPair (classEquiv I)).a = I.a at pairNorm
  have failure : ¬IsUnit (I.a : A u v) := by
    rw [← pairNorm, canonPair_norm]
    exact bad
  cases outcome : PrivateChronological.guard (u*v) I.a with
  | none => exact (failure (PrivateChronological.guard_succeeds.mp outcome)).elim
  | some d =>
    have safe : proper (u*v) d := PrivateChronological.guard_proper (canonPair (classEquiv I))
      (by rwa [pairNorm])
    exact ⟨d, safe, by simpa only [BitTape.Private.Endpoint.guardResult, outcome] using
      BitTape.Private.Endpoint.guard_run I⟩

end ScheduledPrivateClassGuardCm

#print axioms ScheduledPrivateClassGuardCm.visits_unblocked
#print axioms ScheduledPrivateClassGuardCm.early_factor_proper
#print axioms ScheduledPrivateClassGuardCm.blocked_visit_factor
#print axioms ScheduledPrivateClassGuardCm.blocked_start_guard
