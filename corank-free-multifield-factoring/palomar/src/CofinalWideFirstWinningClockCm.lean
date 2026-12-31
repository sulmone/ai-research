/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideFirstCoreCm
public import CofinalNativePrivateLandingCm
public import CofinalPublicCutCancellationCm
public import CofinalScheduledCandidateCm
public import CofinalScheduleBudgetSplitCm
import all CofinalWideFirstCoreCm
import all CompactCandidateGuardCm
import all CofinalClockedGuardCm
import all CofinalMainSignedSchedulerCm
import all CofinalPrepareReceiptsCm
import all CofinalWideFirstMainFactorMountCm

@[expose] public section

/-! Turn an actual paid native winner into the public Boolean leaf at
the exact completed private landing, on the same packed clock. -/
noncomputable section
namespace CofinalWideFirstWinningClockCm

open BitTape BitYBackend
open ScheduledNativeClockCm (generator packedIndex cutoff generator_index)
open CofinalScheduleBudgetSplitCm (reserve publicBudget)

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 7600000
set_option synthInstance.maxSize 165000

def source (N k : ℕ) := CofinalClockedBoundedCm.input generator N k

theorem observed (narrow : Draw.Block CofinalWinningDriverCm.Tape) {X : ℕ → Type} {body : Cost X} {N k d : ℕ} (witness : X N)
    {privateOut : Store PlannedPrivateEntryCm.Tape Cell}
    {privateCoins publicBits winningCoins tail : List Bool}
    {privateWork candidateWork : ℕ}
    (privateRun : PlannedPrivateEntryCm.block.Exec (OriginalScheduledPrivateCm.blank (source N k))
      privateOut privateCoins privateWork)
    (winner : (CofinalWideFirstCoreCm.candidate narrow).Exec (source N k) (Compact.output N (some d))
      winningCoins candidateWork)
    (same : privateCoins ++ publicBits = winningCoins ++ tail)
    (safe : BitXHeap.Safe N d)
    (measured : candidateWork ≤ 2*body N witness+2)
    (clock : CofinalScheduledWorkCm.guardBound k body N witness ≤ publicBudget k N) :
    (CofinalPublicWinningTailCm.finish (CofinalWideFirstCoreCm.checked narrow)
      (CofinalWideFirstCoreCm.landing narrow (source N k) privateOut) (publicBudget k N)).read
      publicBits = some (true,tail) := by
  let C := (CofinalWideFirstCoreCm.checked narrow)
  let publicStart := CofinalWideFirstCoreCm.landing narrow (source N k) privateOut
  let final := Block.fill C.raw.Aux (Compact.output N (some d))
  have called : (CofinalWideFirstCoreCm.candidate narrow).Exec (Compact.source N (packedIndex k N) (cutoff k N))
      (Compact.output N (some d)) winningCoins candidateWork := by
    simpa only [source,CofinalClockedBoundedCm.input,generator_index] using winner
  have checked := CompactCandidateGuardBillCm.winner (N:=N) (d:=d) rfl called rfl safe
  have reached : C.raw.Exec (source N k) (Compact.output N (some d)) winningCoins
      (CompactCandidateGuardBillCm.bill N (Compact.output N (some d)) candidateWork) := by
    simpa only [C,CofinalWideFirstCoreCm.checked,CofinalClockedGuardCm.checked,CofinalClockedGuardCm.raw,
      CofinalGuardedCandidateCm.beforeCheck,CompactCandidateGuardCm.block,source,CofinalClockedBoundedCm.input,
      generator_index] using checked
  have paid := CompactCandidateGuardBillCm.source_bound called
  have enough : CompactCandidateGuardBillCm.bill N (Compact.output N (some d)) candidateWork ≤ publicBudget k N := by
    apply paid.trans
    apply Nat.le_trans _ clock
    unfold CofinalScheduledWorkCm.guardBound
    omega
  have prefixRun : Draw.Runs C.raw.rule C.raw.start (Block.fill C.raw.Aux (source N k))
      publicStart.pc publicStart.store privateCoins (CofinalNativePrivateLandingCm.prefixFee (source N k) privateWork) :=
    CofinalWideFirstCoreCm.raw_reached narrow privateRun
  have whole : Draw.Runs C.raw.rule C.raw.start (Block.fill C.raw.Aux (source N k))
      C.raw.done final winningCoins (CompactCandidateGuardBillCm.bill N (Compact.output N (some d)) candidateWork) :=
    reached
  exact CofinalPublicCutCancellationCm.finish_of_whole C publicStart (publicBudget k N)
    prefixRun whole same enough rfl

theorem replay (narrow : Draw.Block CofinalWinningDriverCm.Tape) {X : ℕ → Type} {body : Cost X} {N k d : ℕ} (witness : X N)
    {privateOut : Store PlannedPrivateEntryCm.Tape Cell}
    {word privateCoins publicBits winningCoins tail : List Bool}
    {privateWork candidateWork : ℕ} (positive : 0 < N)
    (privateRun : PlannedPrivateEntryCm.block.Exec (OriginalScheduledPrivateCm.blank (source N k))
      privateOut privateCoins privateWork)
    (winner : (CofinalWideFirstCoreCm.candidate narrow).Exec (source N k) (Compact.output N (some d)) winningCoins candidateWork)
    (split : word = privateCoins ++ publicBits) (same : privateCoins ++ publicBits = winningCoins ++ tail)
    (safe : BitXHeap.Safe N d)
    (prefixPaid : CofinalNativePrivateLandingCm.prefixFee (source N k) privateWork ≤ reserve k N)
    (measured : candidateWork ≤ 2*body N witness+2)
    (clock : CofinalScheduledWorkCm.guardBound k body N witness ≤ publicBudget k N) :
    CofinalClockedTransportCm.Replay generator (CofinalWideFirstCoreCm.checked narrow) N k word := by
  have read := observed narrow witness privateRun winner same safe measured clock
  exact CofinalPublicWinningTailCm.replay generator (CofinalWideFirstCoreCm.checked narrow) N k positive
    (CofinalWideFirstCoreCm.landing narrow (source N k) privateOut)
    (CofinalWideFirstCoreCm.raw_reached narrow privateRun) split prefixPaid
    (CofinalScheduleBudgetSplitCm.paid k N).le read

end CofinalWideFirstWinningClockCm

#print axioms CofinalWideFirstWinningClockCm.observed
#print axioms CofinalWideFirstWinningClockCm.replay
