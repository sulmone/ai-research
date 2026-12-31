/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideFirstMixedCm
public import CofinalOddNarrowReachedClockCm
public import Wave3GGoldenCandidateCm
public import Batteries.Tactic.OpenPrivate
public import CofinalWinningMixedDriverCm

public section

/-! Package the Wide-first run, the no-early-Wide scan, the Main mirror,
the Wide-first Narrow demand installation, the two-pass Odd Narrow run,
the second scan, the mixed block and the resume into one trace, and
compose them into a single `body` execution. -/
noncomputable section
namespace Wave3GStage3WideNarrowBridgeCm

open BitTape
open CofinalWinningDriverCm (Tape)
open CofinalWinningMixedDriverCm (scan found)
open CofinalWinningPostNarrowCm (wideRun)
open CofinalPostNarrowRulesCm (mirrorMain)
open CofinalWideFirstHistoryCm (install)
open CofinalWinningMixedDriverCm (resume)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9200000
set_option synthInstance.maxSize 175000

/-- A complete Wide-first / Narrow trace from `mStart` to `mEnd`. -/
structure WideNarrowTrace (mStart mEnd : Store Tape Cell) where
  mWide : Store Tape Cell
  mScan1 : Store Tape Cell
  mMir : Store Tape Cell
  mInst : Store Tape Cell
  mNar : Store Tape Cell
  mScan2 : Store Tape Cell
  mMix : Store Tape Cell
  cWide : List Bool
  cNar : List Bool
  cRes : List Bool
  wWide : ℕ
  wScan1 : ℕ
  wMir : ℕ
  wInst : ℕ
  wNar : ℕ
  wScan2 : ℕ
  wMix : ℕ
  wRes : ℕ
  wideRun : wideRun.Exec mStart mWide cWide wWide
  scan1 : scan.Exec mWide mScan1 wScan1
  scan1NotFound : found (peek mScan1) = false
  mirror : mirrorMain.Exec mScan1 mMir wMir
  install : install.Exec mMir mInst wInst
  narrow : CofinalOddNarrowReachedClockCm.Reach
  narrowInput : narrow.input = mInst
  narrowDone : CofinalOddNarrowRunCm.returned mInst
    (CofinalOddNarrowReachedClockCm.done narrow) = mNar
  scan2 : scan.Exec mNar mScan2 wScan2
  scan2NotFound : found (peek mScan2) = false
  mixed : CofinalWideFirstMixedCm.mixed.Exec mScan2 mMix wMix
  resume : resume.Exec mMix mEnd cRes wRes

/-- The packaged trace executes `CofinalWideFirstMixedCm.body` on the
concatenated coin list `cWide ++ (front ++ tail) ++ cRes`. -/
theorem WideNarrowTrace.body_exec {mStart mEnd : Store Tape Cell}
    (tr : WideNarrowTrace mStart mEnd) :
    (CofinalWideFirstMixedCm.body CofinalOddNarrowRunCm.block).Exec mStart mEnd
      (tr.cWide ++ (tr.narrow.front ++ tr.narrow.tail) ++ tr.cRes)
      ((tr.wWide + 1 + tr.wScan1) + 1 +
        ((((tr.wMir + 1 + tr.wInst) + 1 + CofinalOddNarrowReachedClockCm.work tr.narrow) + 1 +
          (tr.wScan2 + 1 + ((tr.wMix + 1 + tr.wRes) + 2))) + 2)) := by
  have hNar : CofinalOddNarrowRunCm.block.Exec tr.mInst tr.mNar
      (tr.narrow.front ++ tr.narrow.tail)
      (CofinalOddNarrowReachedClockCm.work tr.narrow) := by
    have h := (CofinalOddNarrowReachedClockCm.reached tr.narrow).1
    rw [tr.narrowInput, tr.narrowDone] at h
    exact h
  have hRec : CofinalWideFirstMixedCm.recover.Exec tr.mNar mEnd tr.cRes
      (tr.wScan2 + 1 + ((tr.wMix + 1 + tr.wRes) + 2)) :=
    Wave3GGoldenCandidateCm.recover_exec tr.scan2 tr.scan2NotFound tr.mixed tr.resume
  exact CofinalWideFirstMixedCm.continued tr.wideRun tr.scan1 tr.scan1NotFound
    tr.mirror tr.install hNar hRec

end Wave3GStage3WideNarrowBridgeCm

#print axioms Wave3GStage3WideNarrowBridgeCm.WideNarrowTrace.body_exec
