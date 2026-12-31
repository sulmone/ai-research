/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GStage3WideNarrowBridgeCm
public import Wave3GConcreteTapeResumeCm
public import CofinalWideFirstHistoryCm
public import CofinalNativeMixedReachedCm
public import CofinalWinningMixedDriverCm

public section

/-! Concrete construction of a `WideNarrowTrace` from the individual
executions: the Wide-first run, the first scan, the mirror, the install,
the Narrow reach, the second scan, the mixed block and the resume. -/

noncomputable section
namespace Wave3GConcreteWideNarrowChainCm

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

/-- Assemble a `WideNarrowTrace` from its eight component executions. -/
@[expose] def traceOf
    {mStart mWide mScan1 mMir mInst mNar mScan2 mMix mEnd : Store Tape Cell}
    {cWide cRes : List Bool}
    {wWide wScan1 wMir wInst wScan2 wMix wRes : ℕ}
    (hWide : wideRun.Exec mStart mWide cWide wWide)
    (hScan1 : scan.Exec mWide mScan1 wScan1)
    (hScan1NotFound : found (peek mScan1) = false)
    (hMir : mirrorMain.Exec mScan1 mMir wMir)
    (hInst : install.Exec mMir mInst wInst)
    (narrow : CofinalOddNarrowReachedClockCm.Reach)
    (hNarrowInput : narrow.input = mInst)
    (hNarrowDone : CofinalOddNarrowRunCm.returned mInst
      (CofinalOddNarrowReachedClockCm.done narrow) = mNar)
    (hScan2 : scan.Exec mNar mScan2 wScan2)
    (hScan2NotFound : found (peek mScan2) = false)
    (hMixed : CofinalWideFirstMixedCm.mixed.Exec mScan2 mMix wMix)
    (hResume : resume.Exec mMix mEnd cRes wRes) :
    Wave3GStage3WideNarrowBridgeCm.WideNarrowTrace mStart mEnd :=
  { mWide := mWide
    mScan1 := mScan1
    mMir := mMir
    mInst := mInst
    mNar := mNar
    mScan2 := mScan2
    mMix := mMix
    cWide := cWide
    cNar := narrow.front ++ narrow.tail
    cRes := cRes
    wWide := wWide
    wScan1 := wScan1
    wMir := wMir
    wInst := wInst
    wNar := CofinalOddNarrowReachedClockCm.work narrow
    wScan2 := wScan2
    wMix := wMix
    wRes := wRes
    wideRun := hWide
    scan1 := hScan1
    scan1NotFound := hScan1NotFound
    mirror := hMir
    install := hInst
    narrow := narrow
    narrowInput := hNarrowInput
    narrowDone := hNarrowDone
    scan2 := hScan2
    scan2NotFound := hScan2NotFound
    mixed := hMixed
    resume := hResume }

/-- The concrete chain: given the eight component executions and the
compact-output agreement of the resume, produce the trace together with
the final compact-output statement. -/
theorem wideNarrowTrace_of_components
    {N : ℕ} {mStart mWide mScan1 mMir mInst mNar mScan2 mMix mEnd : Store Tape Cell}
    {answer : Option ℕ} {cWide cRes : List Bool}
    {wWide wScan1 wMir wInst wScan2 wMix wRes : ℕ}
    (hWide : wideRun.Exec mStart mWide cWide wWide)
    (hScan1 : scan.Exec mWide mScan1 wScan1)
    (hScan1NotFound : found (peek mScan1) = false)
    (hMir : mirrorMain.Exec mScan1 mMir wMir)
    (hInst : install.Exec mMir mInst wInst)
    (narrow : CofinalOddNarrowReachedClockCm.Reach)
    (hNarrowInput : narrow.input = mInst)
    (hNarrowDone : CofinalOddNarrowRunCm.returned mInst
      (CofinalOddNarrowReachedClockCm.done narrow) = mNar)
    (hScan2 : scan.Exec mNar mScan2 wScan2)
    (hScan2NotFound : found (peek mScan2) = false)
    (hMixed : CofinalWideFirstMixedCm.mixed.Exec mScan2 mMix wMix)
    (hResume : resume.Exec mMix mEnd cRes wRes)
    (hOut : ∀ p, mEnd (.inl p) = Compact.output N answer p) :
    ∃ mEnd, Nonempty (Wave3GStage3WideNarrowBridgeCm.WideNarrowTrace mStart mEnd) ∧
      ∀ p, mEnd (.inl p) = Compact.output N answer p :=
  ⟨mEnd,
    ⟨traceOf hWide hScan1 hScan1NotFound hMir hInst narrow hNarrowInput hNarrowDone
      hScan2 hScan2NotFound hMixed hResume⟩,
    hOut⟩

/-- Variant that obtains the resume execution from `resume_compact_output`,
so the caller only supplies the pre-resume state and the compact agreement
of the driver output. -/
theorem wideNarrowTrace_of_resume_compact
    {N : ℕ} {mStart mWide mScan1 mMir mInst mNar mScan2 mMix : Store Tape Cell}
    {answer : Option ℕ} {cWide : List Bool}
    {wWide wScan1 wMir wInst wScan2 wMix : ℕ}
    {b : Store NarrowWideFactorMountCm.Base Cell} {scratch : Store _ Cell}
    {out : Store ReachedBandPrivateDriverCm.Tape Cell} {used : List Bool} {work : ℕ}
    (hWide : wideRun.Exec mStart mWide cWide wWide)
    (hScan1 : scan.Exec mWide mScan1 wScan1)
    (hScan1NotFound : found (peek mScan1) = false)
    (hMir : mirrorMain.Exec mScan1 mMir wMir)
    (hInst : install.Exec mMir mInst wInst)
    (narrow : CofinalOddNarrowReachedClockCm.Reach)
    (hNarrowInput : narrow.input = mInst)
    (hNarrowDone : CofinalOddNarrowRunCm.returned mInst
      (CofinalOddNarrowReachedClockCm.done narrow) = mNar)
    (hScan2 : scan.Exec mNar mScan2 wScan2)
    (hScan2NotFound : found (peek mScan2) = false)
    (hMixed : CofinalWideFirstMixedCm.mixed.Exec mScan2 mMix wMix)
    (before : CofinalNativeResumeCm.view mMix = NarrowWideFactorMountCm.bank b scratch)
    (firstLog : b NarrowErasureInputsCm.firstLog = [])
    (laterLog : b NarrowErasureInputsCm.laterLog = [])
    (firstMiss : b NarrowErasureInputsCm.firstLatch = [])
    (laterMiss : b NarrowErasureInputsCm.laterLatch = [])
    (wideLog : b NarrowErasureInputsCm.wideLog = [])
    (ran : ReachedNarrowDriverCm.fixedBlock.Exec
      (CofinalNativeResumeCm.tailView
        (NarrowErasureInputsCm.installed b WideReachedMainErasureCm.certPort))
      out used work)
    (compact : ∀ p, out (ReachedBandPrivateDriverCm.compactAt p) = Compact.output N answer p) :
    ∃ mEnd, Nonempty (Wave3GStage3WideNarrowBridgeCm.WideNarrowTrace mStart mEnd) ∧
      ∀ p, mEnd (.inl p) = Compact.output N answer p := by
  obtain ⟨mEnd, wRes, hResume, hOut⟩ :=
    Wave3GConcreteTapeResumeCm.resume_compact_output before firstLog laterLog firstMiss
      laterMiss wideLog ran compact
  exact wideNarrowTrace_of_components hWide hScan1 hScan1NotFound hMir hInst narrow
    hNarrowInput hNarrowDone hScan2 hScan2NotFound hMixed hResume hOut

end Wave3GConcreteWideNarrowChainCm

#print axioms Wave3GConcreteWideNarrowChainCm.wideNarrowTrace_of_components
#print axioms Wave3GConcreteWideNarrowChainCm.wideNarrowTrace_of_resume_compact
