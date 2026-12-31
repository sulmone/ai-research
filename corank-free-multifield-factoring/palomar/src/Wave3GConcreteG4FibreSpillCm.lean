/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GFloorReductionCm
public import ReachedNarrowCRTPrivatePrefixCm
public import CofinalPrivateOversampleAdmissionCm

@[expose] public section

/-! Fibre transfer of `admitOn` across non-early members of a CRT endpoint fibre
via `ReachedNarrowCRTPrivatePrefixCm.fibre` and endpoint invariance of `hit`. -/
noncomputable section
namespace Wave3GConcreteG4FibreSpillCm

open BitTape
open KalaiCompositeRow (Classes canonical classEquiv)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenMask (Mask)
open Wave3GCRTEndpointCertificate (Fibre)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 1200000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

/-- On any two members `anchor, t : Fibre start ends` of the same endpoint fibre,
`CofinalPrivateOversampleAdmissionCm.hit` is identical because `start * (t i).val ^ 2 = ends i`. -/
theorem hit_fibre_iff (Bpriv ζ : ℚ) (M : Mask (u * v))
    (start : Classes u v) (ends : Fin (raw (u * v) Bpriv ζ) → Classes u v)
    (anchor t : Fibre start ends) :
    CofinalPrivateOversampleAdmissionCm.hit Bpriv ζ M
        (Fin.cons start (fun i => (t i).val)) ↔
      CofinalPrivateOversampleAdmissionCm.hit Bpriv ζ M
        (Fin.cons start (fun i => (anchor i).val)) := by
  have heq : ∀ i : Fin (raw (u * v) Bpriv ζ),
      start * (t i).val ^ 2 = start * (anchor i).val ^ 2 := by
    intro i
    have h := (t i).property.trans (anchor i).property.symm
    have hs : (canonical start).classOf = start := KalaiCompositeRow.classEquiv.apply_symm_apply start
    simpa only [hs] using h
  unfold CofinalPrivateOversampleAdmissionCm.hit
    Wave3GPrivateTenReachedArray64.hit Wave3GPrivateTenArray64.enoughRows
    Wave3GPrivateTenArray64.visitRoom CofinalPrivateOversampleAdmissionCm.bounded
    MainPrivateQuotaRun.count
  simp only [Fin.cons_zero, Fin.cons_succ, heq]

/-- On a fibre of the endpoint certificate with unit-norm `start`, any two
non-early members share the exact same residual tape `after` and have equivalent
`CofinalPrivateOversampleAdmissionCm.hit`. -/
theorem admitOn_transfer_non_early
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (Bpriv ζ : ℚ) (M : Mask (u * v))
    (start : Classes u v) (ends : Fin (raw (u * v) Bpriv ζ) → Classes u v)
    (anchor t : Fibre start ends)
    (hunit : IsUnit ((canonical start).norm : RamifiedTranslation.A u v))
    (a afterA afterT : List Bool) (hA hT : History)
    (hreadA : (screens rh cg (classEquiv.symm start)
        (fun i => classEquiv.symm (anchor i).val) empty).read a =
          some (.complete hA, afterA))
    (hreadT : (screens rh cg (classEquiv.symm start)
        (fun i => classEquiv.symm (t i).val) empty).read a =
          some (.complete hT, afterT)) :
    afterT = afterA ∧
      (CofinalPrivateOversampleAdmissionCm.hit Bpriv ζ M
          (Fin.cons start (fun i => (t i).val)) ↔
        CofinalPrivateOversampleAdmissionCm.hit Bpriv ζ M
          (Fin.cons start (fun i => (anchor i).val))) :=
  ⟨(ReachedNarrowCRTPrivatePrefixCm.fibre rh cg start hunit t anchor hreadT hreadA).2,
    hit_fibre_iff Bpriv ζ M start ends anchor t⟩

end Wave3GConcreteG4FibreSpillCm

#print axioms Wave3GConcreteG4FibreSpillCm.hit_fibre_iff
#print axioms Wave3GConcreteG4FibreSpillCm.admitOn_transfer_non_early
