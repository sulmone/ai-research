/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GGoldenOpeningCm
public import Wave3GGoldenWholeRunCm
public import CofinalWideFirstMixedCm
public import CofinalNativeMixedReachedCm
public import CofinalNativeResumeCm
public import CofinalOversampledWideFirstCoreCm
public import Batteries.Tactic.OpenPrivate
import all CofinalWideFirstMixedCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
public import CofinalWinningMixedDriverCm

@[expose] public section

/-! Composes the five-stage opening (`Wave3GGoldenOpeningCm.scheduled_exec`),
the post-Main trim/prepare/Wide/Narrow/mixed/resume continuation
(`CofinalWideFirstMixedCm.continued` + `CofinalNativeResumeCm.returned`),
and `CofinalOversampledWideFirstCoreCm.continued` into a single
`candidate.Exec` outputting `Compact.output N answer`. -/
noncomputable section
namespace Wave3GGoldenCandidateCm

open BitTape
open ExpandedRadixRecoveryCm (overlay)
open CofinalWinningDriverCm (Tape Aux canContinue receipt)
open CofinalWinningMixedDriverCm (scan found)
open CofinalWideFirstHistoryCm (install)
open CofinalPostNarrowRulesCm (mirrorMain mirrorWide)
open CofinalWinningPostNarrowCm (wideRun)
open CofinalOversampledWideFirstCoreCm (candidate afterMain continued)
open CofinalWideFirstMixedCm (body recover tail)
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest mainRest)
open CofinalWinningMixedDriverCm (resume)
open private idle from CofinalWideFirstMixedCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 178000

/-- Compose `CofinalWideFirstMixedCm.recover` on the non-found recovery branch:
`scan` sees `found = false`, then `mixed` followed by `resume` executes. -/
theorem recover_exec {a b c d : Store Tape Cell} {resumeBits : List Bool}
    {wScan wMix wRes : ℕ}
    (hScan : scan.Exec a b wScan)
    (hNotFound : found (peek b) = false)
    (hMix : CofinalWideFirstMixedCm.mixed.Exec b c wMix)
    (hRes : resume.Exec c d resumeBits wRes) :
    recover.Exec a d resumeBits (wScan + 1 + ((wMix + 1 + wRes) + 2)) := by
  have hTail : tail.Exec b d resumeBits (wMix + 1 + wRes) := by
    simpa only [tail, List.nil_append] using hMix.draw.seq hRes
  have hChoose := Draw.Block.choose_no
    (P := idle)
    (cond := found) hNotFound hTail
  simpa only [recover, List.nil_append] using hScan.draw.seq hChoose

/-- Full golden-path `candidate.Exec` from `start` to `Compact.output N answer`,
consuming `cPriv ++ cFirst ++ cGrouped ++ cPrelude ++ cMain ++ trimBits ++ wideBits ++ narrowBits ++ resumeBits`. -/
theorem candidate_exec
    (start : Store Compact.Stack Cell) (N : ℕ) (answer : Option ℕ)
    {outPriv : Store PlannedPrivateEntryCm.Tape Cell}
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {mRec mTrim mWide mScan1 mMir mInst mNar mScan2 mMix mEnd : Store Tape Cell}
    {cPriv cFirst cGrouped cPrelude cMain cTrim cWide cNar cRes : List Bool}
    {wPriv wFirst wGrouped wPrelude wMain wRec wTrim wWide wScan1 wMir wInst wNar wScan2 wMix wRes : ℕ}
    (hPriv : ScheduledPrivateOversampleEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank start) outPriv cPriv wPriv)
    (hFirst : firstRest.Exec
      (overlay privateLink (firstStart start) outPriv) outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec
      (overlay front (groupedStart start) outFirst) outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec
      (overlay oldLink (preludeStart start) outGrouped) outPrelude cPrelude wPrelude)
    (hMain : mainRest.Exec
      (overlay link (mainStart start) outPrelude) outMain cMain wMain)
    (hCont : canContinue (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) = true)
    (hRec : (receipt.subcall CofinalMainReceiptMountCm.block).Exec
      (overlay CofinalWinningDriverCm.main (searchStart start) outMain) mRec wRec)
    (hMainMount :
      (CofinalWideFirstMainFactorMountCm.block
        ((CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).seq
          (body CofinalOddNarrowRunCm.block))).Exec
        mRec mEnd (cTrim ++ (cWide ++ cNar ++ cRes))
        (wTrim + (((wWide + 1 + wScan1) + 1 +
          ((((wMir + 1 + wInst) + 1 + wNar) + 1 +
            (wScan2 + 1 + ((wMix + 1 + wRes) + 2))) + 2)))))
    (hPub : ∀ i, mEnd (.inl i) = Compact.output N answer i) :
    let wOpen := ((((wPriv + 1 + wFirst) + 1 + wGrouped) + 1 + wPrelude) + 1 + wMain)
    let wAfter := wRec + 1 +
      (wTrim + (((wWide + 1 + wScan1) + 1 +
        ((((wMir + 1 + wInst) + 1 + wNar) + 1 +
          (wScan2 + 1 + ((wMix + 1 + wRes) + 2))) + 2))))
    (candidate CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block).Exec
      start (Compact.output N answer)
      (cPriv ++ (cFirst ++ cGrouped ++ cPrelude ++ cMain ++ (cTrim ++ (cWide ++ cNar ++ cRes))))
      (2 * (wOpen + 1 + (wAfter + 2)) + 2) := by
  intro wOpen wAfter
  have hOpen := Wave3GGoldenOpeningCm.scheduled_exec start hPriv hFirst hGrouped hPrelude hMain
  have hAfter : (afterMain CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block).Exec
      (overlay CofinalWinningDriverCm.main (searchStart start) outMain)
      mEnd (cTrim ++ (cWide ++ cNar ++ cRes)) wAfter := by
    simpa only [afterMain, List.nil_append] using hRec.draw.seq hMainMount
  have hCand := continued CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
    hOpen hCont hAfter hPub
  simpa only [List.append_assoc] using hCand

end Wave3GGoldenCandidateCm

#print axioms Wave3GGoldenCandidateCm.recover_exec
#print axioms Wave3GGoldenCandidateCm.candidate_exec
