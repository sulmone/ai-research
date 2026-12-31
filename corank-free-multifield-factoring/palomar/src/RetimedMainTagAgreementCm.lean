module

public import RetimedMainTagCm
public import TenScreenNumericSupplyCm
public import Wave3GPrivateTenDescendants

@[expose] public section

/-! The on-tape finite scan selects the same source tag as the analytic
callback on each reached prime. -/
noncomputable section
namespace RetimedMainTagAgreementCm

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2400000

theorem tag_eq {N p : ℕ} (pos : 0 < N) (prime : p.Prime) :
    RetimedMainTagCm.tag N p = Wave3GPrivateTenDescendants.slot N p := by
  unfold RetimedMainTagCm.tag Wave3GPrivateTenDescendants.slot Wave3GPrivateTenPaidScan.order
  have predicates : RetimedMainTagCm.inWindow N p =
      (fun i => decide (p ∈ Wave3GPrivateTenCentered.primes N i)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact TenScreenNumericSupplyCm.window_agree pos prime i
  rw [predicates]

end RetimedMainTagAgreementCm

#print axioms RetimedMainTagAgreementCm.tag_eq
