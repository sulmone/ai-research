/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalScheduledWorkCm
public import CofinalFixedIndexClosureCm

@[expose] public section

/-! Sum reached public work before the scratch sweep and the checked
guard. Strict headroom pays the whole guarded bill inside either half. -/
noncomputable section
namespace CofinalPublicWorkArithmeticCm

open BitTape BitYBackend Filter
open ScheduledNativeClockCm (gen cutoff)

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 4200000

def continuationWork (receipt prepare narrow wide scan mixed resume : ℕ) : ℕ :=
  receipt + prepare + narrow + wide + scan + mixed + resume + 8

theorem continued_cost (receipt prepare narrow wide scan mixed resume : ℕ) :
    (receipt + 1 + prepare) + 1 + ((narrow + 1 + wide) + 1 + (scan + 1 + ((mixed + 1 + resume) + 2))) =
      continuationWork receipt prepare narrow wide scan mixed resume := by
  unfold continuationWork
  omega

theorem bypass_cost (receipt prepare narrow wide scan : ℕ) :
    (receipt + 1 + prepare) + 1 + ((narrow + 1 + wide) + 1 + (scan + 1 + (1 + 2))) =
      continuationWork receipt prepare narrow wide scan 0 0 := by
  unfold continuationWork
  omega

def nativeWork (opening receipt prepare narrow wide scan mixed resume : ℕ) : ℕ :=
  opening + continuationWork receipt prepare narrow wide scan mixed resume + 3

theorem native_cost (opening receipt prepare narrow wide scan mixed resume : ℕ) :
    opening + 1 + (continuationWork receipt prepare narrow wide scan mixed resume + 2) =
      nativeWork opening receipt prepare narrow wide scan mixed resume := by
  unfold nativeWork
  omega

theorem continuation_rate {X : ℕ → Type} {a : ℝ}
    {receipt prepare narrow wide scan mixed resume : Cost X}
    (paidReceipt : Rate a receipt) (paidPrepare : Rate a prepare)
    (paidNarrow : Rate a narrow) (paidWide : Rate a wide)
    (paidScan : Rate a scan) (paidMixed : Rate a mixed) (paidResume : Rate a resume) :
    Rate a (fun N x => continuationWork (receipt N x) (prepare N x) (narrow N x)
      (wide N x) (scan N x) (mixed N x) (resume N x)) := by
  exact (((((((paidReceipt.add paidPrepare).add paidNarrow).add paidWide).add paidScan).add paidMixed).add
    paidResume).add ((Rate.c 8).widen paidReceipt.sign))

theorem native_rate {X : ℕ → Type} {a : ℝ}
    {opening receipt prepare narrow wide scan mixed resume : Cost X}
    (paidOpening : Rate a opening) (paidReceipt : Rate a receipt) (paidPrepare : Rate a prepare)
    (paidNarrow : Rate a narrow) (paidWide : Rate a wide)
    (paidScan : Rate a scan) (paidMixed : Rate a mixed) (paidResume : Rate a resume) :
    Rate a (fun N x => nativeWork (opening N x) (receipt N x) (prepare N x) (narrow N x)
      (wide N x) (scan N x) (mixed N x) (resume N x)) := by
  have continuation := continuation_rate paidReceipt paidPrepare paidNarrow paidWide paidScan paidMixed paidResume
  exact (paidOpening.add continuation).add ((Rate.c 3).widen paidOpening.sign)

theorem guarded_halves {X : ℕ → Type} {a : ℝ} {body : Cost X} (k : ℕ)
    (native : Rate a body) (room : a < (BitYCutoffCm.coefficient (gen k) : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      CofinalScheduledWorkCm.guardBound k body N x ≤ cutoff k N / 2 ∧
      CofinalScheduledWorkCm.guardBound k body N x ≤ cutoff k N - cutoff k N / 2 := by
  have guarded := CofinalScheduledWorkCm.guard_rate k native
  have doubled := CofinalFixedIndexClosureCm.fits (gen k) ((Rate.c 2).left guarded) room
  filter_upwards [doubled] with N paid
  intro x
  have bound : 2 * CofinalScheduledWorkCm.guardBound k body N x ≤ cutoff k N := paid x
  constructor <;> omega

end CofinalPublicWorkArithmeticCm

#print axioms CofinalPublicWorkArithmeticCm.continued_cost
#print axioms CofinalPublicWorkArithmeticCm.bypass_cost
#print axioms CofinalPublicWorkArithmeticCm.native_rate
#print axioms CofinalPublicWorkArithmeticCm.guarded_halves
