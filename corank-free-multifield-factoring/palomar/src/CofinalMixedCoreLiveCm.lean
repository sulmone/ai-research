/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMixedEndLiveCm
public import CofinalWinningMixedCm
public import AcceptedFieldArchiveCm

public section

/-! Instantiate the complete mixed install on the reached Main, wide,
and narrow snapshot. The remaining assumptions read named source
ports or state numerical bounds. -/
noncomputable section
namespace CofinalMixedCoreLiveCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (tape width)
open CofinalWinningDriverCm (Tape)
open CofinalWinningMixedCm (Full Scratch store)
open CofinalMixedInstallExecCm (installed rawView)
open CofinalMixedSourcesLiveCm (Live Stock)
open CofinalMixedEndLiveCm (EndLive)

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9800000
set_option synthInstance.maxSize 179000

structure Snapshot (N : ℕ) (m : Store Tape Cell) where
  privateCount : ℕ
  firstLo : ℕ
  firstHi : ℕ
  commonLo : ℕ
  key : T
  M : T
  W : T
  A : T
  past : List CorrectedPrivateSurveyCm.Public
  frontier : List CorrectedPrivateSurveyCm.Public
  records : List (CappedPrivateDescendantDemandCm.Record N)
  countCall : ℕ
  pastRead : m CofinalPostNarrowArchiveCm.pastAt=(CorrectedArchiveLedgerAppendCm.stream past).reverse
  frontRead : m CofinalPostNarrowArchiveCm.frontAt=(CorrectedArchiveLedgerAppendCm.stream frontier).reverse
  mainRead : m CofinalPostNarrowProbeBooksCm.mainAt=tape M
  wideRead : m CofinalPostNarrowProbeBooksCm.wideAt=tape W
  narrowRead : m CofinalPostNarrowProbeBooksCm.narrowAt=tape A
  recipeFree : m CofinalPostNarrowRecipeSlotsCm.recipeContext=[]
  rationalFree : m CofinalCRTResidentContextsCm.rationalHeader=[]
  stockHeader : m CofinalWinningSurveyMountCm.maskAt=tape (Survey.state
    (BandLowerDependenciesCm.bounds commonLo (FifthOwnRationalPopulation.rationalCutoff N)) 0 0)
  stockRows : m CofinalPrepareReceiptsCm.stockReceipt=(batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) records).reverse
  original : m CofinalWinningRecoveryBootCm.original=Compact.bin N
  bootFree : CofinalRecoveryBootExecCm.Blank m
  cursor : m CofinalWidePortsMountCm.mainCursor=tape (CappedPrivateDescendantWalkCm.context N firstLo firstHi key privateCount)
  stamp : m CofinalWidePortsMountCm.stampAt=tape (.pair (num 1) (num (WideAuxJobInputCm.origin privateCount N)))
  parityFree : m CofinalPostNarrowRulesCm.mixedAt=[]
  seedModel : T
  seedA : ℕ
  seedFit : seedA < N
  seedPath : RunBandPlanCm.follow [false, true, false, false] seedModel = num seedA
  seedRead : m CofinalWinningMeasuredBootCm.seedSource = tape seedModel

structure SurveyFit {N : ℕ} {m : Store Tape Cell} (x : Snapshot N m) (limit : ℕ) : Prop where
  context : width (BandLowerDependenciesCm.bounds x.commonLo (FifthOwnRationalPopulation.rationalCutoff N))≤limit
  count : x.records.length.size≤limit
  fits : ∀ r∈x.records,width (HistoryDemandSurveyCm.mainFrame x.firstLo x.firstHi r)≤limit ∧
    Survey.wr (HistoryDemandSurveyCm.mainKeys x.commonLo (FifthOwnRationalPopulation.rationalCutoff N) r)≤limit ∧
    HistoryDemandSurveyCm.mainFee x.commonLo (FifthOwnRationalPopulation.rationalCutoff N) r≤limit

@[expose] def snapshotInput {N : ℕ} {m : Store Tape Cell} (x : Snapshot N m)
    (ma : CofinalWinningMixedCm.FieldTrace N m .main) (wi : CofinalWinningMixedCm.FieldTrace N m .wide)
    (na : CofinalWinningMixedCm.FieldTrace N m .narrow) (a b c : T) (accepted : na.AcceptedRows c) :
    CofinalMixedInstallExecCm.Input where
  N := N
  firstLo := x.firstLo
  firstHi := x.firstHi
  commonLo := x.commonLo
  privateCount := x.privateCount
  mainKey := x.key
  firstDegree := ma.degree
  narrowDegree := na.degree
  mainRows := a
  mainSeed := ma.seed
  wideFamily := ResidentAcceptedFamilyCm.output N wi.degree b wi.seed
  narrowRows := c
  narrowSeed := na.seed
  narrowAccepted := AcceptedFieldArchiveCm.accepted na.outs
  narrowTyped := accepted
  mainBook := x.M
  wideBook := x.W
  groupBook := x.A
  past := x.past
  frontier := x.frontier
  receipts := x.records
  countCall := x.countCall
  seedModel := x.seedModel
  seedA := x.seedA

@[expose] def readyFields {N : ℕ} {m : Store Tape Cell}
    (ma : CofinalWinningMixedCm.FieldTrace N m .main) (wi : CofinalWinningMixedCm.FieldTrace N m .wide)
    (na : CofinalWinningMixedCm.FieldTrace N m .narrow) (a b c : T) : CofinalLiveFieldFamilyCm.Kind→Store CofinalLiveFieldFamilyCm.Family Cell
  | .main=>ma.ready a
  | .wide=>wi.ready b
  | .narrow=>na.ready c

theorem install_exec {N : ℕ} {m : Store Tape Cell} (big : 1<N) (limit : ℕ) (x : Snapshot N m)
    (sized : SurveyFit x limit)
    (ma : CofinalWinningMixedCm.FieldTrace N m .main) (wi : CofinalWinningMixedCm.FieldTrace N m .wide)
    (na : CofinalWinningMixedCm.FieldTrace N m .narrow) :
    ∃ (a b c : T) (accepted : na.AcceptedRows c) (work : ℕ),
      ma.AcceptedRows a ∧ wi.AcceptedRows b ∧
      let u := snapshotInput x ma wi na a b c accepted
      let fields := store m (readyFields ma wi na a b c) (fun _=>[])
      CofinalWinningMixedCm.install.Exec (Block.fill Scratch m) (installed fields u) work := by
  obtain ⟨a,b,c,familyWork,am,bm,cm,complete⟩ := CofinalWinningMixedCm.families_reached m (fun _=>[]) ma wi na
  let u := snapshotInput x ma wi na a b c cm
  let fields := readyFields ma wi na a b c
  let s := store m fields (fun _=>[])
  have normalized : CofinalWinningMixedCm.fieldFamilies.Exec (Block.fill Scratch m) s familyWork := by
    convert complete using 1
    · funext i
      rcases i with (_|(_|_)) <;> rfl
    · funext i
      rcases i with (_|(k|_))
      · rfl
      · cases k <;> rfl
      · rfl
  have live : Live m fields u :=
    ⟨x.pastRead,x.frontRead,x.mainRead,x.wideRead,x.narrowRead,rfl,rfl,rfl,x.recipeFree,x.rationalFree⟩
  have stock : Stock m u limit :=
    ⟨x.stockHeader,x.stockRows,sized.context,sized.count,sized.fits,x.original,x.bootFree,x.seedFit,x.seedPath,x.seedRead⟩
  have ends : EndLive m u := ⟨x.cursor,x.stamp,x.parityFree⟩
  obtain ⟨work,ran⟩ := CofinalMixedInstallExecCm.install_exec m s u big limit normalized
    (CofinalMixedSourcesLiveCm.sources m fields u live)
    (CofinalMixedSourcesLiveCm.radix m s u limit (fun _=>rfl) stock)
    (CofinalMixedEndLiveCm.end_layout m fields u ends)
  exact ⟨a,b,c,cm,work,am,bm,ran⟩

end CofinalMixedCoreLiveCm

#print axioms CofinalMixedCoreLiveCm.install_exec
