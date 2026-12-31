/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalNarrowPublicHalvesCm
public import CofinalScheduledWinsCm
public import CompactCandidateGuardBillCm
public import CofinalOversampledWideFirstCoreCm
public import CofinalOddNarrowRunCm
public import CofinalOversampleMainTrimCm

@[expose] public section

/-! Combine the two independently proved rate halves with the candidate
guard bill bound, so that every candidate run whose work is at most twice
the public native work plus two is billed inside the public budget. -/
noncomputable section
namespace Wave3GConcreteTotalClockCm

open Filter BitTape BitYBackend
open ScheduledNativeClockCm (cutoff packedIndex)
open CofinalScheduleBudgetSplitCm (reserve publicBudget)
open CofinalPublicWorkArithmeticCm (nativeWork)

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4000000

theorem eventual_candidate_bill_fits {X Y : ℕ → Type} {a b : ℝ} (k : ℕ)
    (privateWork : Cost X)
    (narrow : ∀ N, Y N → CofinalOddNarrowReachedClockCm.Reach)
    (opening receipt prepare wide scan mixed resume : Cost Y)
    (privateRate : Rate a privateWork)
    (narrowRate : Rate b (fun N y => CofinalOddNarrowReachedClockCm.work (narrow N y)))
    (openingRate : Rate b opening) (receiptRate : Rate b receipt)
    (prepareRate : Rate b prepare) (wideRate : Rate b wide)
    (scanRate : Rate b scan) (mixedRate : Rate b mixed) (resumeRate : Rate b resume)
    (privateStrict : a < CofinalScheduledWinsCm.coefficient k)
    (publicStrict : b < CofinalScheduledWinsCm.coefficient k) :
    ∀ᶠ N : ℕ in atTop,
      (∀ x, privateWork N x ≤ reserve k N) ∧
      ∀ (y : Y N) (answer : Option ℕ) {coins : List Bool} {candWork : ℕ},
        candWork ≤ 2 * nativeWork (opening N y) (receipt N y) (prepare N y)
            (CofinalOddNarrowReachedClockCm.work (narrow N y)) (wide N y) (scan N y)
            (mixed N y) (resume N y) + 2 →
        (CofinalOversampledWideFirstCoreCm.candidate CofinalOddNarrowRunCm.block
            CofinalOversampleMainTrimCm.block).Exec
          (Compact.source N (packedIndex k N) (cutoff k N))
          (Compact.output N answer) coins candWork →
        CompactCandidateGuardBillCm.bill N (Compact.output N answer) candWork
          ≤ publicBudget k N := by
  have halves := CofinalNarrowPublicHalvesCm.fits k privateWork narrow opening receipt
    prepare wide scan mixed resume privateRate narrowRate openingRate receiptRate
    prepareRate wideRate scanRate mixedRate resumeRate privateStrict publicStrict
  filter_upwards [halves] with N hN
  refine ⟨hN.1, ?_⟩
  intro y answer coins candWork measured run
  have paid := CompactCandidateGuardBillCm.source_bound run
  have clock := hN.2 y
  unfold CofinalScheduledWorkCm.guardBound at clock
  dsimp only at clock
  omega

end Wave3GConcreteTotalClockCm

#print axioms Wave3GConcreteTotalClockCm.eventual_candidate_bill_fits
