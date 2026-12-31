/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateChronologicalAdaptive
public import BitTapePrivateEndpoint
public import ReachedNarrowCRTSelectionCm
public import Wave3GConcreteFibreCompleteBridgeCm
import all PrivateChronologicalAdaptive
import all BitTapePrivateEndpoint

@[expose] public section

/-! On any fibre member whose coordinate norm is a unit, every accepted anchor
endpoint is matched by an accepted target endpoint with the identical `PairCode`. -/
noncomputable section
namespace Wave3GConcreteFibreEndpointMatchCm

open BitTape KalaiClassLaw KalaiCompositeRow KalaiCompositeHalving RamifiedTranslation
open PrivateChronological (canonPair canonPair_class canonPair_norm)
open PrivateChronologicalAdaptive (endPair Bad Verified step_spec)
open Wave3GCRTEndpointCertificate (Fibre)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 1500000

variable {u v raw : ℕ} [Fact (2 < u)] [Fact (2 < v)]

private theorem ofAccepted_canonPair_eq (c : Classes u v) :
    PrivateCanonicalProduct.PairCode.ofAccepted (canonPair c) =
      PrivateCanonicalProduct.PairCode.ofAccepted (classEquiv.symm c) := by
  have h := ReachedCRTCompactCm.canonical_code (u := u) (v := v) (classEquiv.symm c)
  rwa [classEquiv.apply_symm_apply] at h

theorem fibre_endpoint_match_of_units
    (start : Classes u v) (ends : Fin raw → Classes u v)
    (anchor t : Fibre start ends)
    (hunit : IsUnit ((canonical start).norm : A u v))
    (i : Fin raw)
    (hTi : IsUnit ((canonical (t i).val).norm : A u v))
    (rA : PrivateChronological.Row (u * v))
    (hrA : BitTape.Private.Endpoint.result (classEquiv.symm start)
      (classEquiv.symm (anchor i).val) = .accepted rA) :
    ∃ rT, BitTape.Private.Endpoint.result (classEquiv.symm start)
      (classEquiv.symm (t i).val) = .accepted rT ∧ rT.endpoint = rA.endpoint := by
  let I := canonPair start
  let JA := canonPair (anchor i).val
  let JT := canonPair (t i).val
  have hIu : IsUnit (I.a : A u v) := by rwa [canonPair_norm]
  have hJTu : IsUnit (JT.a : A u v) := by rwa [canonPair_norm]
  have hstepA : PrivateChronological.step (u * v)
      (PrivateCanonicalProduct.PairCode.ofAccepted I)
      (PrivateCanonicalProduct.PairCode.ofAccepted JA) = .accepted rA := by
    rw [ofAccepted_canonPair_eq start, ofAccepted_canonPair_eq (anchor i).val]
    exact hrA
  have hspecA := step_spec I JA hIu
  rw [hstepA] at hspecA
  have hend_eq : endPair I JT = endPair I JA := by
    unfold endPair
    rw [canonPair_class, canonPair_class, canonPair_class]
    have h1 : start * (t i).val ^ 2 = ends i := by
      simpa only [canonical_represents, Function.comp_apply] using (t i).property
    have h2 : start * (anchor i).val ^ 2 = ends i := by
      simpa only [canonical_represents, Function.comp_apply] using (anchor i).property
    rw [h1, h2]
  have hspecT := step_spec I JT hIu
  cases hrT : PrivateChronological.step (u * v)
      (PrivateCanonicalProduct.PairCode.ofAccepted I)
      (PrivateCanonicalProduct.PairCode.ofAccepted JT) with
  | factor d =>
    rw [hrT] at hspecT
    rcases hspecT.2 with hbadT | hbadEnd
    · exact False.elim (hbadT hJTu)
    · rw [hend_eq] at hbadEnd
      exact False.elim (hspecA.2.1 (Or.inr hbadEnd))
  | accepted rT =>
    rw [hrT] at hspecT
    refine ⟨rT, ?_, ?_⟩
    · change PrivateChronological.step (u * v)
        (PrivateCanonicalProduct.PairCode.ofAccepted (classEquiv.symm start))
        (PrivateCanonicalProduct.PairCode.ofAccepted (classEquiv.symm (t i).val)) = .accepted rT
      rw [← ofAccepted_canonPair_eq start, ← ofAccepted_canonPair_eq (t i).val]
      exact hrT
    · rw [hspecT.1, hend_eq, hspecA.1]

end Wave3GConcreteFibreEndpointMatchCm

#print axioms Wave3GConcreteFibreEndpointMatchCm.fibre_endpoint_match_of_units
