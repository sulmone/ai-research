/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMixedInstallJunctionsCm
public import CofinalMeasuredScalarBootExecCm
public import CofinalRadixCapacityCm
public import Batteries.Tactic.OpenPrivate
public import CofinalWinningMixedCm
import all CofinalWinningMixedCm
import all CofinalMixedInstallJunctionsCm

public section

/-! Compose the fixed mixed installer from the reached family phase and
its named tape equalities. The order of every native block is fixed. -/
noncomputable section
namespace CofinalMixedInstallExecCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (state tape width)
open CofinalWinningMixedCm (Full Scratch fieldFamilies install packetAt residentAt)
open CofinalMixedInstallBuffersCm (joinedView joinedOut write at_write away familyStage moved)
open CofinalMixedInstallJunctionsCm (armed callView callOut contextView contextOut bootView bootOut ordinalResult residentView residentOut)
open CofinalWinningMixedCm (callAt pairAt)
open private clearPacket from CofinalWinningMixedCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9800000
set_option synthInstance.maxSize 180000

local instance : DecidableEq Full := Classical.decEq _

abbrev Tape := CofinalWinningDriverCm.Tape
abbrev Public := CorrectedPrivateSurveyCm.Public
abbrev Accepted := RoughInitializedSetupPacket.Accepted

@[expose] def archiveState (s : Store Full Cell) (past frontier : List Public) : Store Full Cell :=
  let top := fun p : Tape=>joinedView s (.inl p)
  let r := fun p : CofinalPostNarrowArchiveCm.Resident=>joinedView s (.inr p)
  joinedOut s (CofinalPostNarrowArchiveCm.bank top (CofinalPostNarrowArchiveCm.installed r (past++frontier)))

@[expose] def bookState (s : Store Full Cell) (main wide narrow : T) : Store Full Cell :=
  let top := fun p : Tape=>joinedView s (.inl p)
  let r := fun p : CofinalPostNarrowArchiveCm.Resident=>joinedView s (.inr p)
  let books := tape (MixedProbeBooksCm.input main wide narrow)
  joinedOut s (CofinalPostNarrowArchiveCm.bank top (CofinalPostNarrowProbeBooksCm.stored r books [.bit true]))

@[expose] def contextState (s : Store Full Cell) (packet : T) : Store Full Cell :=
  let base := fun p : CofinalPostNarrowArchiveCm.Joined=>contextView s (.inl p)
  contextOut s (CofinalCRTContextMountCm.bank (CofinalCRTContextMountCm.installed base packet) (tape packet))

structure Input where
  N : ℕ
  firstLo : ℕ
  firstHi : ℕ
  commonLo : ℕ
  privateCount : ℕ
  mainKey : T
  firstDegree : ℕ
  narrowDegree : ℕ
  mainRows : T
  mainSeed : T
  wideFamily : T
  narrowRows : T
  narrowSeed : T
  narrowAccepted : List (Accepted narrowDegree)
  narrowTyped : RL (BitYSetup.PricedRow narrowDegree (BitYProbeCount.access (narrowDegree+3)+20)) narrowAccepted narrowRows
  mainBook : T
  wideBook : T
  groupBook : T
  past : List Public
  frontier : List Public
  receipts : List (CappedPrivateDescendantDemandCm.Record N)
  countCall : ℕ
  seedModel : T
  seedA : ℕ

namespace Input

@[expose] def main (x : Input) := ResidentAcceptedFamilyCm.output x.N x.firstDegree x.mainRows x.mainSeed

@[expose] def narrow (x : Input) := ResidentAcceptedFamilyCm.output x.N x.narrowDegree x.narrowRows x.narrowSeed

@[expose] def family (x : Input) := CofinalCRTResidentContextsCm.family x.main x.wideFamily x.narrow x.mainBook x.wideBook x.groupBook

@[expose] def k (x : Input) := x.narrowAccepted.length+1

@[expose] def packet (x : Input) := CofinalCRTResidentContextsCm.output x.N x.N.size x.k x.family

@[expose] def high (x : Input) := WideAuxJobInputCm.origin x.privateCount x.N

@[expose] def cursor (x : Input) := CappedPrivateDescendantWalkCm.context x.N x.firstLo x.firstHi x.mainKey x.privateCount

@[expose] def stamp (x : Input) := T.pair (num 1) (num x.high)

@[expose] def resident (x : Input) : MixedExpandedFlagsCm.Resident :=
  ⟨⟨(MixedProbeBooksCm.merged x.mainBook x.wideBook x.groupBook).left.left,
      CofinalCRTResidentContextsCm.counts x.family,x.countCall⟩,x.privateCount,x.high,x.past++x.frontier⟩

@[expose] def widthInfo (x : Input) : CofinalMeasuredRadixWidthCm.Input :=
  ⟨WideMainDemandCm.info x.commonLo (FifthOwnRationalPopulation.rationalCutoff x.N) x.receipts,x.N.size⟩

end Input

@[expose] def archived (s : Store Full Cell) (x : Input) := archiveState s x.past x.frontier

@[expose] def booked (s : Store Full Cell) (x : Input) := bookState (archived s x) x.mainBook x.wideBook x.groupBook

@[expose] def bundled (s : Store Full Cell) (x : Input) := familyStage (booked s x) x.main x.wideFamily x.narrow x.mainBook x.wideBook x.groupBook

@[expose] def measured (s : Store Full Cell) (x : Input) := callOut (armed (bundled s x)) (state x.packet false)

@[expose] def withContexts (s : Store Full Cell) (x : Input) := contextState (measured s x) x.packet

@[expose] def withRadix (s : Store Full Cell) (x : Input) := CofinalMeasuredRadixBootCm.installed (bootView (withContexts s x)) x.widthInfo

@[expose] def withScalar (s : Store Full Cell) (x : Input) :=
  CofinalRecoveryBootExecCm.expose (CofinalRecoveryBootExecCm.constantState
    (CofinalMeasuredScalarBootExecCm.numericState (Block.fill Pair.Port (withRadix s x)) x.N x.seedA))

@[expose] def booted (s : Store Full Cell) (x : Input) := bootOut (withContexts s x) (withScalar s x)

@[expose] def cleared (s : Store Full Cell) (x : Input) := write (booted s x) packetAt []

@[expose] def withOrdinals (s : Store Full Cell) (x : Input) := ordinalResult (cleared s x) x.cursor x.stamp x.privateCount x.high

@[expose] def readyResident (x : Input) := MixedExpandedResidentMountCm.bank
  (state (MixedProbeBooksCm.input x.mainBook x.wideBook x.groupBook) true)
  (tape x.resident.mixed.counts) (tape (PairedArchiveParityOrdinalCm.table 0 x.resident.archive))
  (tape (.pair (num x.resident.base) (num x.resident.wideBase))) []

@[expose] def finalResident (x : Input) := MixedExpandedResidentMountCm.bank (state x.resident.tree false)
  (tape x.resident.mixed.counts) (tape (PairedArchiveParityOrdinalCm.table 0 x.resident.archive))
  (tape (.pair (num x.resident.base) (num x.resident.wideBase))) []

@[expose] def installed (s : Store Full Cell) (x : Input) :=
  moved (residentOut (withOrdinals s x) (finalResident x)) (residentAt (.inl .x))
    (.inl CofinalPostNarrowRulesCm.mixedAt) (tape x.resident.tree)

theorem resident_layout (s : Store Full Cell) (x : Input)
    (books : s (residentAt (.inl .x))=tape (MixedProbeBooksCm.input x.mainBook x.wideBook x.groupBook))
    (arg : s (residentAt (.inl .arg))=[]) (first : s (residentAt (.inl .first))=[])
    (flag : s (residentAt (.inl .second))=[.bit true])
    (counts : s (residentAt (.inr .counts))=tape x.resident.mixed.counts)
    (archive : s (residentAt (.inr .archive))=tape (PairedArchiveParityOrdinalCm.table 0 x.resident.archive))
    (ordinals : s (residentAt (.inr .ordinals))=tape (.pair (num x.privateCount) (num x.high)))
    (scratch : s (residentAt (.inr .temp))=[]) :
    residentView s=readyResident x := by
  funext i
  rcases i with (i|p)
  · cases i
    · exact books
    · exact arg
    · exact first
    · exact flag
  · cases p
    · exact counts
    · exact archive
    · exact ordinals
    · exact scratch

structure Sources (s : Store Full Cell) (x : Input) : Prop where
  past : joinedView s (.inl CofinalPostNarrowArchiveCm.pastAt)=(CorrectedArchiveLedgerAppendCm.stream x.past).reverse
  frontier : joinedView s (.inl CofinalPostNarrowArchiveCm.frontAt)=(CorrectedArchiveLedgerAppendCm.stream x.frontier).reverse
  archiveFree : joinedView s (.inr CofinalPostNarrowArchiveCm.archiveAt)=[]
  mainBook : joinedView (archived s x) (.inl CofinalPostNarrowProbeBooksCm.mainAt)=tape x.mainBook
  wideBook : joinedView (archived s x) (.inl CofinalPostNarrowProbeBooksCm.wideAt)=tape x.wideBook
  narrowBook : joinedView (archived s x) (.inl CofinalPostNarrowProbeBooksCm.narrowAt)=tape x.groupBook
  bookFree : joinedView (archived s x) (.inr (.inl .x))=[]
  bookFlagFree : joinedView (archived s x) (.inr (.inl .second))=[]
  mainFamily : booked s x (CofinalWinningMixedCm.familyAt .main CofinalLiveFieldFamilyCm.descriptor)=tape x.main
  wideFamily : booked s x (CofinalWinningMixedCm.familyAt .wide CofinalLiveFieldFamilyCm.descriptor)=tape x.wideFamily
  narrowFamily : booked s x (CofinalWinningMixedCm.familyAt .narrow CofinalLiveFieldFamilyCm.descriptor)=tape x.narrow
  pairLeftFree : booked s x (pairAt .x)=[]
  pairRightFree : booked s x (pairAt .out)=[]
  packetFree : booked s x packetAt=[]
  callArgFree : booked s x (callAt .arg)=[]
  callFirstFree : booked s x (callAt .first)=[]
  callFlagFree : booked s x (callAt .second)=[]
  recipeFree : contextView (measured s x) (.inl CofinalCRTContextMountCm.recipe)=[]
  rationalFree : contextView (measured s x) (.inl CofinalCRTContextMountCm.rational)=[]
  countsFree : contextView (measured s x) (.inl CofinalCRTContextMountCm.counts)=[]

structure Radix (s : Store Full Cell) (x : Input) (limit : ℕ) : Prop where
  stockHeader : bootView (withContexts s x) (.inl CofinalWinningSurveyMountCm.maskAt)=tape
    (Survey.state (BandLowerDependenciesCm.bounds x.commonLo (FifthOwnRationalPopulation.rationalCutoff x.N)) 0 0)
  stockRows : bootView (withContexts s x) (.inl CofinalPrepareReceiptsCm.stockReceipt)=
    (batch (HistoryDemandSurveyCm.mainFrame x.firstLo x.firstHi) x.receipts).reverse
  ctx : width (BandLowerDependenciesCm.bounds x.commonLo (FifthOwnRationalPopulation.rationalCutoff x.N))≤limit
  count : x.receipts.length.size≤limit
  fits : ∀ r∈x.receipts,width (HistoryDemandSurveyCm.mainFrame x.firstLo x.firstHi r)≤limit ∧
    Survey.wr (HistoryDemandSurveyCm.mainKeys x.commonLo (FifthOwnRationalPopulation.rationalCutoff x.N) r)≤limit ∧
    HistoryDemandSurveyCm.mainFee x.commonLo (FifthOwnRationalPopulation.rationalCutoff x.N) r≤limit
  widthFree : bootView (withContexts s x) (.inl CofinalWinningRecoveryBootCm.queryWidth)=[]
  zerosFree : bootView (withContexts s x) (.inl CofinalWinningRecoveryBootCm.queryZeros)=[]
  tableFree : bootView (withContexts s x) (.inl CofinalWinningRecoveryBootCm.tableWidth)=[]
  counterFree : bootView (withContexts s x) (.inl CofinalWinningRecoveryBootCm.regroupZeros)=[]
  original : withRadix s x (.inl CofinalWinningRecoveryBootCm.original)=Compact.bin x.N
  scalarFree : CofinalMeasuredScalarBootExecCm.Blank (withRadix s x)
  seedFit : x.seedA < x.N
  seedPath : RunBandPlanCm.follow [false, true, false, false] x.seedModel = num x.seedA
  seedRead : withRadix s x (.inl CofinalWinningMeasuredBootCm.seedSource) = tape x.seedModel

structure EndLayout (s : Store Full Cell) (x : Input) : Prop where
  cursor : cleared s x (.inl CofinalWidePortsMountCm.mainCursor)=tape x.cursor
  stamp : cleared s x (.inl CofinalWidePortsMountCm.stampAt)=tape x.stamp
  ordinalLeftFree : cleared s x (pairAt .x)=[]
  ordinalRightFree : cleared s x (pairAt .out)=[]
  ordinalArgFree : cleared s x (callAt .arg)=[]
  ordinalFirstFree : cleared s x (callAt .first)=[]
  ordinalFlagFree : cleared s x (callAt .second)=[]
  ordinalRoom : cleared s x (residentAt (.inr .ordinals))=[]
  parity : residentView (withOrdinals s x)=readyResident x
  parityFree : withOrdinals s x (.inl CofinalPostNarrowRulesCm.mixedAt)=[]

/-- Exact composition through the measured stock survey and the final
native parity port. The layout premises are physical tape equalities. -/
theorem install_exec (m : Store Tape Cell) (s : Store Full Cell) (x : Input) (big : 1<x.N) (limit : ℕ)
    {familyWork : ℕ} (families : fieldFamilies.Exec (Block.fill Scratch m) s familyWork)
    (sources : Sources s x) (radix : Radix s x limit) (ready : EndLayout s x) :
    ∃ work,install.Exec (Block.fill Scratch m) (installed s x) work := by
  obtain ⟨_,a⟩ := CofinalMixedInstallBuffersCm.archive_reached s x.past x.frontier sources.past sources.frontier sources.archiveFree
  obtain ⟨_,b⟩ := CofinalMixedInstallBuffersCm.books_reached (archived s x) x.mainBook x.wideBook x.groupBook
    sources.mainBook sources.wideBook sources.narrowBook sources.bookFree sources.bookFlagFree
  have bookRead : booked s x (residentAt (.inl .x))=tape (MixedProbeBooksCm.input x.mainBook x.wideBook x.groupBook) :=
    CofinalMixedInstallBuffersCm.joined_exact _ _ (.inr (.inl .x))
  obtain ⟨_,c⟩ := CofinalMixedInstallBuffersCm.family_input (booked s x) x.main x.wideFamily x.narrow
    x.mainBook x.wideBook x.groupBook sources.mainFamily sources.wideFamily sources.narrowFamily bookRead
    sources.pairLeftFree sources.pairRightFree sources.packetFree
  have emptyFlag : bundled s x (callAt .second)=[] :=
    (CofinalMixedInstallBuffersCm.family_stage_aside _ _ _ _ _ _ _ _ (by nofun) (by nofun) (by nofun)).trans sources.callFlagFree
  have d := CofinalMixedInstallJunctionsCm.marked (bundled s x) emptyFlag
  have packetReady : callView (bundled s x)=state
      (CofinalMeasuredMixedInputsCm.input x.main x.wideFamily x.narrow x.mainBook x.wideBook x.groupBook) false := by
    funext p
    cases p
    · exact CofinalMixedInstallBuffersCm.family_stage_packet _ _ _ _ _ _ _
    · exact (CofinalMixedInstallBuffersCm.family_stage_aside _ _ _ _ _ _ _ _ (by nofun) (by nofun) (by nofun)).trans sources.callArgFree
    · exact (CofinalMixedInstallBuffersCm.family_stage_aside _ _ _ _ _ _ _ _ (by nofun) (by nofun) (by nofun)).trans sources.callFirstFree
    · exact emptyFlag
  obtain ⟨_,e⟩ := CofinalMixedInstallJunctionsCm.measure_reached (armed (bundled s x)) x.N x.firstDegree
    x.mainRows x.mainSeed x.narrowSeed x.narrowTyped x.wideFamily x.mainBook x.wideBook x.groupBook
    (CofinalMixedInstallJunctionsCm.when_marked _ _ packetReady)
  have packetOut : measured s x packetAt=tape x.packet := CofinalMixedInstallJunctionsCm.call_exact _ _ .x
  obtain ⟨_,f⟩ := CofinalMixedInstallJunctionsCm.contexts_reached (measured s x) x.packet packetOut
    sources.recipeFree sources.rationalFree sources.countsFree
  have packetKeep : bootView (withContexts s x) (.inr ())=tape x.packet :=
    CofinalMixedInstallJunctionsCm.context_exact _ _ (.inr ())
  obtain ⟨_,radixRun⟩ := CofinalMeasuredRadixBootCm.reached (bootView (withContexts s x)) x.commonLo x.firstLo x.firstHi
    limit x.k x.family x.receipts packetKeep radix.stockHeader radix.stockRows radix.ctx radix.count radix.fits
    radix.widthFree radix.zerosFree radix.tableFree radix.counterFree
  have packetAfter : withRadix s x (.inr ())=tape x.packet := by
    simpa only [withRadix, CofinalMeasuredRadixBootCm.installed, CofinalMeasuredRadixBootCm.write,
      reduceCtorEq, ↓reduceIte] using packetKeep
  obtain ⟨_,scalarRun⟩ := CofinalMeasuredScalarBootExecCm.reached (withRadix s x) x.N x.k x.family big
    x.seedModel x.seedA radix.seedFit radix.seedPath radix.seedRead
    radix.original packetAfter radix.scalarFree
  have allNumeric := CofinalWinningMeasuredBootCm.preserves_choice radixRun scalarRun
  have g := CofinalMixedInstallJunctionsCm.boot_reached (withContexts s x) (withScalar s x) _ allNumeric
  have h : clearPacket.Exec (booted s x) (cleared s x) (((booted s x) packetAt).length+2) :=
    Block.clear_exec _ rfl (at_write _ _ _) (fun i h=>(away _ _ _ _ h).symm)
  obtain ⟨_,i⟩ := CofinalMixedInstallJunctionsCm.ordinals_reached (cleared s x) x.N x.firstLo x.firstHi x.privateCount x.high x.mainKey
    ready.cursor ready.stamp ready.ordinalLeftFree ready.ordinalRightFree (at_write _ _ _)
    ready.ordinalArgFree ready.ordinalFirstFree ready.ordinalFlagFree ready.ordinalRoom
  obtain ⟨_,_,j,finish⟩ := CofinalMixedInstallJunctionsCm.parity_parts (withOrdinals s x) x.resident x.mainBook x.wideBook x.groupBook
    rfl ready.parity ready.parityFree
  exact ⟨_,(((((families.seq a).seq b).seq (((c.seq d).seq e).seq ((f.seq g).seq h))).seq i).seq j).seq finish⟩

@[expose] def rawView (s : Store Full Cell) : Store Tape Cell := fun i => s (.inl i)

theorem block_exec (m : Store Tape Cell) (s : Store Full Cell) (x : Input) (big : 1<x.N) (limit room : ℕ)
    {familyWork : ℕ} (families : fieldFamilies.Exec (Block.fill Scratch m) s familyWork)
    (sources : Sources s x) (radix : Radix s x limit) (ready : EndLayout s x)
    (space : ∀ i:Scratch,((installed s x) (.inr i)).length≤room) :
    ∃ work,CofinalWinningMixedCm.block.Exec m (rawView (installed s x)) work := by
  obtain ⟨_,core⟩ := install_exec m s x big limit families sources radix ready
  exact ⟨_,CofinalWinningMixedCm.reached core (fun _=>rfl) space⟩

end CofinalMixedInstallExecCm

#print axioms CofinalMixedInstallExecCm.install_exec
#print axioms CofinalMixedInstallExecCm.block_exec
