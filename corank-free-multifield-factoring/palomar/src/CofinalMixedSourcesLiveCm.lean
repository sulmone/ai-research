/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMixedInstallExecCm
public import Batteries.Tactic.OpenPrivate
import all CofinalWinningMixedCm
import all CofinalMixedInstallJunctionsCm
import all CofinalPostNarrowRecipeSlotsCm
import all CofinalCRTResidentContextsCm
import all NarrowBandShellsCm
import all CofinalWinningRecoveryBootCm
import all CompactSourceTemplateCm

@[expose] public section

/-! Discharge the intermediate packet and scratch equalities from the
actual prepared source ports and a blank local work bank. -/
noncomputable section
namespace CofinalMixedSourcesLiveCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (tape width)
open CofinalWinningMixedCm (Full familyAt residentAt packetAt store)
open CofinalLiveFieldFamilyCm (Kind Family descriptor)
open CofinalMixedInstallExecCm (Tape archived booked bundled measured withContexts withRadix)
open CofinalMixedInstallBuffersCm (joinedView joinedOut joined_exact joined_aside write at_write away)
open CofinalMixedInstallJunctionsCm (call_aside context_exact contextView bootView)
open CofinalWinningMixedCm (joinedPort pairAt callAt)
open private contextPort from CofinalWinningMixedCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9600000
set_option synthInstance.maxSize 179000

abbrev Pub := CorrectedPrivateSurveyCm.Public
abbrev Joined := CofinalPostNarrowArchiveCm.Joined

structure Live (m : Store Tape Cell) (fields : Kind→Store Family Cell) (x : CofinalMixedInstallExecCm.Input) : Prop where
  past : m CofinalPostNarrowArchiveCm.pastAt=(CorrectedArchiveLedgerAppendCm.stream x.past).reverse
  frontier : m CofinalPostNarrowArchiveCm.frontAt=(CorrectedArchiveLedgerAppendCm.stream x.frontier).reverse
  mainBook : m CofinalPostNarrowProbeBooksCm.mainAt=tape x.mainBook
  wideBook : m CofinalPostNarrowProbeBooksCm.wideAt=tape x.wideBook
  narrowBook : m CofinalPostNarrowProbeBooksCm.narrowAt=tape x.groupBook
  mainFamily : fields .main descriptor=tape x.main
  wideFamily : fields .wide descriptor=tape x.wideFamily
  narrowFamily : fields .narrow descriptor=tape x.narrow
  recipeFree : m CofinalPostNarrowRecipeSlotsCm.recipeContext=[]
  rationalFree : m CofinalCRTResidentContextsCm.rationalHeader=[]

theorem archive_top (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) (i : Tape) :
    (archived s x) (.inl i)=s (.inl i) := joined_exact _ _ (.inl i)

theorem books_top (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) (i : Tape) :
    (booked s x) (.inl i)=s (.inl i) :=
  (joined_exact _ _ (.inl i)).trans (archive_top s x i)

theorem archive_index (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) :
    archived s x (residentAt (.inr .archive))=tape (PairedArchiveParityOrdinalCm.table 0 (x.past++x.frontier)) :=
  joined_exact _ _ (.inr (.inr .archive))

theorem books_index (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) :
    booked s x (residentAt (.inr .archive))=tape (PairedArchiveParityOrdinalCm.table 0 (x.past++x.frontier)) :=
  (joined_exact _ _ (.inr (.inr .archive))).trans (archive_index s x)

theorem books_input (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) :
    booked s x (residentAt (.inl .x))=tape (MixedProbeBooksCm.input x.mainBook x.wideBook x.groupBook) :=
  joined_exact _ _ (.inr (.inl .x))

private theorem after_source_aside (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) (p : Full)
    (apart : ∀ i : Joined,joinedPort i≠p) : booked s x p=s p :=
  (joined_aside _ _ _ apart).trans (joined_aside _ _ _ apart)

private theorem measured_aside (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) (p : Full)
    (call : ∀ i,callAt i≠p) (lx : p≠pairAt .x) (out : p≠pairAt .out) : measured s x p=booked s x p :=
  (call_aside _ _ _ call).trans ((away _ _ _ _ (fun eq=>call .second eq.symm)).trans
    (CofinalMixedInstallBuffersCm.family_stage_aside _ _ _ _ _ _ _ p lx out (fun eq=>call .x eq.symm)))

theorem measured_public (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) (i : Tape) : measured s x (.inl i)=s (.inl i) :=
  (measured_aside s x (.inl i) (by intro j; cases j <;> nofun) (by nofun) (by nofun)).trans (books_top s x i)

theorem measured_archive (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) :
    measured s x (residentAt (.inr .archive))=tape (PairedArchiveParityOrdinalCm.table 0 (x.past++x.frontier)) :=
  (measured_aside s x _ (by intro j; cases j <;> nofun) (by nofun) (by nofun)).trans (books_index s x)

theorem measured_books (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) :
    measured s x (residentAt (.inl .x))=tape (MixedProbeBooksCm.input x.mainBook x.wideBook x.groupBook) :=
  (measured_aside s x _ (by intro j; cases j <;> nofun) (by nofun) (by nofun)).trans (books_input s x)

theorem sources (m : Store Tape Cell) (fields : Kind→Store Family Cell) (x : CofinalMixedInstallExecCm.Input) (live : Live m fields x) :
    CofinalMixedInstallExecCm.Sources (store m fields (fun _=>[])) x := by
  let s := store m fields (fun _=>[])
  have family (k : Kind) : booked s x (familyAt k descriptor)=fields k descriptor :=
    after_source_aside s x _ (by rintro (i|i) <;> nofun)
  have clear (p : Full) (apart : ∀ i : Joined,joinedPort i≠p) (blank : s p=[]) : booked s x p=[] :=
    (after_source_aside s x p apart).trans blank
  refine ⟨live.past,live.frontier,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (archive_top s x _).trans live.mainBook
  · exact (archive_top s x _).trans live.wideBook
  · exact (archive_top s x _).trans live.narrowBook
  · exact joined_exact _ _ (.inr (.inl .x))
  · exact joined_exact _ _ (.inr (.inl .second))
  · exact (family _).trans live.mainFamily
  · exact (family _).trans live.wideFamily
  · exact (family _).trans live.narrowFamily
  · exact clear _ (by rintro (i|i) <;> nofun) rfl
  · exact clear _ (by rintro (i|i) <;> nofun) rfl
  · exact clear _ (by rintro (i|i) <;> nofun) rfl
  · exact clear _ (by rintro (i|i) <;> nofun) rfl
  · exact clear _ (by rintro (i|i) <;> nofun) rfl
  · exact clear _ (by rintro (i|i) <;> nofun) rfl
  · exact (measured_public s x _).trans live.recipeFree
  · exact (measured_public s x _).trans live.rationalFree
  · have pre : booked s x (residentAt (.inr .counts))=[] :=
      (joined_exact _ _ (.inr (.inr .counts))).trans (joined_exact _ _ (.inr (.inr .counts)))
    exact (measured_aside s x _ (by intro i; cases i <;> nofun) (by nofun) (by nofun)).trans pre

theorem contexts_raw_aside (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) (p : Tape)
    (notRecipe : p≠CofinalPostNarrowRecipeSlotsCm.recipeContext)
    (notRational : p≠CofinalCRTResidentContextsCm.rationalHeader) :
    bootView (withContexts s x) (.inl p)=s (.inl p) := by
  have noRecipe : (.inl p : Joined)≠CofinalCRTContextMountCm.recipe :=
    fun h=>notRecipe (Sum.inl.inj h)
  have noRational : (.inl p : Joined)≠CofinalCRTContextMountCm.rational :=
    fun h=>notRational (Sum.inl.inj h)
  have noCounts : (.inl p : Joined)≠CofinalCRTContextMountCm.counts := by nofun
  have atContext := context_exact (measured s x)
    (CofinalCRTContextMountCm.bank (CofinalCRTContextMountCm.installed
      (fun q => contextView (measured s x) (.inl q)) x.packet) (tape x.packet))
    (.inl (.inl p))
  change bootView (withContexts s x) (.inl p) = _ at atContext
  rw [atContext]
  dsimp only [Sum.elim, CofinalCRTContextMountCm.bank, CofinalCRTContextMountCm.installed,
    CofinalCRTContextMountCm.write]
  rw [ite_eq_right noRational, ite_eq_right noCounts, ite_eq_right noRecipe]
  exact measured_public s x p

theorem radix_raw_aside (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) (p : Tape)
    (notRecipe : p≠CofinalPostNarrowRecipeSlotsCm.recipeContext)
    (notRational : p≠CofinalCRTResidentContextsCm.rationalHeader)
    (notWidth : p≠CofinalWinningRecoveryBootCm.queryWidth) (notZeros : p≠CofinalWinningRecoveryBootCm.queryZeros)
    (notTable : p≠CofinalWinningRecoveryBootCm.tableWidth) (notCounter : p≠CofinalWinningRecoveryBootCm.regroupZeros) :
    withRadix s x (.inl p)=s (.inl p) := by
  have n₁ : (.inl p : CofinalWinningRecoveryBootCm.Port)≠.inl CofinalWinningRecoveryBootCm.queryWidth := fun h=>notWidth (Sum.inl.inj h)
  have n₂ : (.inl p : CofinalWinningRecoveryBootCm.Port)≠.inl CofinalWinningRecoveryBootCm.queryZeros := fun h=>notZeros (Sum.inl.inj h)
  have n₃ : (.inl p : CofinalWinningRecoveryBootCm.Port)≠.inl CofinalWinningRecoveryBootCm.tableWidth := fun h=>notTable (Sum.inl.inj h)
  have n₄ : (.inl p : CofinalWinningRecoveryBootCm.Port)≠.inl CofinalWinningRecoveryBootCm.regroupZeros := fun h=>notCounter (Sum.inl.inj h)
  simp only [withRadix,CofinalMeasuredRadixBootCm.installed,CofinalMeasuredRadixBootCm.write,
    ite_eq_right n₁,ite_eq_right n₂,ite_eq_right n₃,ite_eq_right n₄]
  exact contexts_raw_aside s x p notRecipe notRational

structure Stock (m : Store Tape Cell) (x : CofinalMixedInstallExecCm.Input) (limit : ℕ) : Prop where
  header : m CofinalWinningSurveyMountCm.maskAt=tape (Survey.state
    (BandLowerDependenciesCm.bounds x.commonLo (FifthOwnRationalPopulation.rationalCutoff x.N)) 0 0)
  rows : m CofinalPrepareReceiptsCm.stockReceipt=(batch (HistoryDemandSurveyCm.mainFrame x.firstLo x.firstHi) x.receipts).reverse
  context : width (BandLowerDependenciesCm.bounds x.commonLo (FifthOwnRationalPopulation.rationalCutoff x.N))≤limit
  count : x.receipts.length.size≤limit
  fits : ∀ r∈x.receipts,width (HistoryDemandSurveyCm.mainFrame x.firstLo x.firstHi r)≤limit ∧
    Survey.wr (HistoryDemandSurveyCm.mainKeys x.commonLo (FifthOwnRationalPopulation.rationalCutoff x.N) r)≤limit ∧
    HistoryDemandSurveyCm.mainFee x.commonLo (FifthOwnRationalPopulation.rationalCutoff x.N) r≤limit
  original : m CofinalWinningRecoveryBootCm.original=Compact.bin x.N
  blank : CofinalRecoveryBootExecCm.Blank m
  seedFit : x.seedA < x.N
  seedPath : RunBandPlanCm.follow [false, true, false, false] x.seedModel = num x.seedA
  seedRead : m CofinalWinningMeasuredBootCm.seedSource = tape x.seedModel

theorem radix (m : Store Tape Cell) (s : Store Full Cell) (x : CofinalMixedInstallExecCm.Input) (limit : ℕ)
    (raw : ∀ i,s (.inl i)=m i) (live : Stock m x limit) : CofinalMixedInstallExecCm.Radix s x limit := by
  have before (p : Tape) (recipe : p≠CofinalPostNarrowRecipeSlotsCm.recipeContext)
      (rational : p≠CofinalCRTResidentContextsCm.rationalHeader) : bootView (withContexts s x) (.inl p)=m p :=
    (contexts_raw_aside s x p recipe rational).trans (raw p)
  have after (p : Tape) (recipe : p≠CofinalPostNarrowRecipeSlotsCm.recipeContext)
      (rational : p≠CofinalCRTResidentContextsCm.rationalHeader)
      (qWidth : p≠CofinalWinningRecoveryBootCm.queryWidth) (qZero : p≠CofinalWinningRecoveryBootCm.queryZeros)
      (table : p≠CofinalWinningRecoveryBootCm.tableWidth) (counter : p≠CofinalWinningRecoveryBootCm.regroupZeros) :
      withRadix s x (.inl p)=m p := (radix_raw_aside s x p recipe rational qWidth qZero table counter).trans (raw p)
  have blankAfter (p : Tape) (old : m p=[])
      (recipe : p≠CofinalPostNarrowRecipeSlotsCm.recipeContext) (rational : p≠CofinalCRTResidentContextsCm.rationalHeader)
      (qWidth : p≠CofinalWinningRecoveryBootCm.queryWidth) (qZero : p≠CofinalWinningRecoveryBootCm.queryZeros)
      (table : p≠CofinalWinningRecoveryBootCm.tableWidth) (counter : p≠CofinalWinningRecoveryBootCm.regroupZeros) :
      withRadix s x (.inl p)=[] := (after p recipe rational qWidth qZero table counter).trans old
  refine ⟨(before _ (by nofun) (by nofun)).trans live.header,
    (before _ (by nofun) (by nofun)).trans live.rows,live.context,live.count,live.fits,
    (before _ (by nofun) (by nofun)).trans live.blank.queryWidth,
    (before _ (by nofun) (by nofun)).trans live.blank.queryZeros,
    (before _ (by nofun) (by nofun)).trans live.blank.tableWidth,
    (before _ (by nofun) (by nofun)).trans live.blank.regroupZeros,
    (after _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans live.original, ?_,
    live.seedFit, live.seedPath,
    (after _ (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)).trans live.seedRead⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact blankAfter _ live.blank.scalarWidth (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
  · exact blankAfter _ live.blank.scalarAcc (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
  · exact blankAfter _ live.blank.scalarMod (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
  · exact blankAfter _ live.blank.productMod (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
  · exact blankAfter _ live.blank.rationalMod (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
  · constructor
    · exact blankAfter _ live.blank.rowsContext (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
    · exact blankAfter _ live.blank.peelContext (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
    · exact blankAfter _ live.blank.peelFlag (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
    · exact blankAfter _ live.blank.parityFlag (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
    · exact blankAfter _ live.blank.rationalView (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
    · exact blankAfter _ live.blank.rationalViewFlag (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
    · exact blankAfter _ live.blank.rationalEval (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
    · exact blankAfter _ live.blank.rationalEvalFlag (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
    · exact blankAfter _ live.blank.queryContext (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)
    · exact blankAfter _ live.blank.sparseHeader (by nofun) (by nofun) (by nofun) (by nofun) (by nofun) (by nofun)

end CofinalMixedSourcesLiveCm

#print axioms CofinalMixedSourcesLiveCm.sources
#print axioms CofinalMixedSourcesLiveCm.radix_raw_aside
#print axioms CofinalMixedSourcesLiveCm.radix
