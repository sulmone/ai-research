/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalNativeMixedReachedCm
public import CofinalNativeResumeCm
public import CompactCandidateGuardBillCm
public import CofinalPublicForwardClockCm
public import CofinalWideFirstWinningClockCm
public import CofinalOversampledWideFirstCoreCm
public import CofinalOddNarrowRunCm
public import CofinalOversampleMainTrimCm
public import Batteries.Tactic.OpenPrivate
public import CofinalWinningMixedDriverCm

@[expose] public section

/-! Bridge the native mixed/resume continuation to the public work-rate
budget and to the compact return. -/

noncomputable section
namespace Wave3GStage4MixedResumeBridgeCm

open BitTape BitTape.Packing BitYBackend Filter
open CofinalWinningDriverCm (Tape)
open CofinalWinningMixedCm (FieldTrace)
open CofinalMixedCoreLiveCm (Snapshot SurveyFit)
open CofinalWidePortsMountCm (write mainCursor)
open CofinalPostNarrowRulesCm (wideAt wideSource)
open CofinalNativeMixedReachedCm (mirrored)
open CofinalNativeResumeCm (view returned)
open NarrowWideFactorMountCm (bank)
open ReachedBandPrivateDriverCm (compactAt)
open CofinalOversampledWideFirstCoreCm (candidate)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalScheduledWorkCm (guardBound)
open CofinalWinningMixedDriverCm (resume)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 180000

/-- The guard bill of a reached candidate run is bounded by the public
budget once the candidate work rate is below the scheduled cutoff. -/
theorem guard_bill_fits_publicBudget {X : ℕ → Type} (k : ℕ) {a : ℝ}
    (candWork : ∀ N, X N → ℕ) (rate : Rate a candWork)
    (room : a < (BitYCutoffCm.coefficient (ScheduledNativeClockCm.gen k) : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ (x : X N) (answer : Option ℕ) {coins : List Bool},
      (candidate CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block).Exec
        (Compact.source N (ScheduledNativeClockCm.packedIndex k N) (ScheduledNativeClockCm.cutoff k N))
        (Compact.output N answer) coins (candWork N x) →
      CompactCandidateGuardBillCm.bill N (Compact.output N answer) (candWork N x) ≤
        publicBudget k N := by
  have fits := CofinalPublicForwardClockCm.public_fits k rate room
  filter_upwards [fits] with N hN x answer coins ran
  have bound := CompactCandidateGuardBillCm.source_bound ran
  have clock := hN x
  unfold guardBound at clock
  have hle : candWork N x ≤ 2 * candWork N x + 2 := by omega
  omega

/-- Compose the native resume continuation on a prepared store,
obtaining a `resume.Exec` whose public output is the compact answer. -/
theorem resume_compact {N : ℕ} {m : Store Tape Cell} {answer : Option ℕ}
    {b : Store NarrowWideFactorMountCm.Base Cell} {scratch : Store Walk.Port Cell}
    {out : Store ReachedBandPrivateDriverCm.Tape Cell} {used : List Bool} {work : ℕ}
    (before : view m = bank b scratch)
    (firstLog : b NarrowErasureInputsCm.firstLog = [])
    (laterLog : b NarrowErasureInputsCm.laterLog = [])
    (firstMiss : b NarrowErasureInputsCm.firstLatch = [])
    (laterMiss : b NarrowErasureInputsCm.laterLatch = [])
    (wideLog : b NarrowErasureInputsCm.wideLog = [])
    (ran : ReachedNarrowDriverCm.fixedBlock.Exec
      (CofinalNativeResumeCm.tailView (NarrowErasureInputsCm.installed b WideReachedMainErasureCm.certPort))
      out used work)
    (compact : ∀ p, out (compactAt p) = Compact.output N answer p) :
    let done := CofinalNativeResumeCm.installed m
      (CofinalNativeResumeCm.tailOut
        (NarrowErasureInputsCm.installed b WideReachedMainErasureCm.certPort) scratch out)
    ∃ paid, resume.Exec m done used paid ∧ ∀ p, done (.inl p) = Compact.output N answer p :=
  CofinalNativeResumeCm.returned before firstLog laterLog firstMiss laterMiss wideLog ran compact

end Wave3GStage4MixedResumeBridgeCm

#print axioms Wave3GStage4MixedResumeBridgeCm.guard_bill_fits_publicBudget
#print axioms Wave3GStage4MixedResumeBridgeCm.resume_compact
