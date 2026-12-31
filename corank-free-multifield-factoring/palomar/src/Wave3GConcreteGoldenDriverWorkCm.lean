/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenDriverSubWorkCm
public import PrivateMixedSparsePortCm
import all PrivateMixedSparsePortCm
public import PrivateMixedErasureDriverCm
import all PrivateMixedErasureDriverCm
public import PrivateMixedLiveEchoCm
public import PrivateRecipeQueueBootCm
import all PrivateRecipeQueueBootCm
public import RetainedScalarViewCm
public import PrivateMixedRecoveryTailCm
import all PrivateMixedRecoveryTailCm
public import ResidentRecipeRecoveryMountCm
import all ResidentRecipeRecoveryMountCm
public import PrivateMixedDriverTailCm
import all PrivateMixedDriverTailCm
public import ReachedBandPrivateDriverCm
import all ReachedBandPrivateDriverCm
public import CompletedPrivateQuotaGateCm
import all CompletedPrivateQuotaGateCm
import all Wave3GConcreteGoldenDriverSubWorkCm
import all ReachedNarrowDriverCm
import all PrivateMixedLiveEchoCm
import all CompactFactorReturnCm
import all CompletedPrivatePrefixCm
import all FieldConfigReplayCm

public section

/-! Closed-form work cap `driverWorkCap`, bounded execution theorem `continued_bounded`
(matching `ReachedNarrowDriverCm.continued` + `paid ≤ driverWorkCap k l D`), and
asymptotic `Rate a` theorem `driverWorkCap_rate` for `ReachedNarrowDriverCm.fixedBlock`. -/
noncomputable section

namespace Wave3GConcreteGoldenDriverWorkCm

open Filter BitTape BitXCode BitYBackend BitTape.Packing
open NativeMixedLedger (Family)
open InitialMainSignedLedgerCm (ReachedRow)
open PostPeelSignedArchiveCm (SignedRow)
open ExpandedLedgerSurveyCm (Record rows frame row cost info sortedRows)
open DescendantExpandedSparseCm (sparseCoins sparseAnswer gateFee frameFee)
open PrivateMixedDriverTailCm (Ledger SolveFit RecoverFit Exit chosen drawBits)
open PrivateCompletionMaskCm (Certificate)

namespace SparseFramesHelper
open private frames from PrivateMixedSparsePortCm
theorem state_frames_len (prod : Store PrivateMixedLedgersCm.Port Cell) (q : ℕ)
    (frm : DescendantExpandedSparseCm.Frames) (M : ℕ)
    (hFrame : (prod PrivateMixedSparsePortCm.framePort).length ≤ M) :
    (PrivateMixedSparsePortCm.state prod (ExpandedSparseCm.start [] 0) (Compact.bin q) []
      (.inr (.inr (.inl frm)))).length ≤ M := by
  change (frames prod frm).length ≤ M
  unfold frames
  split_ifs
  · exact hFrame
  · simp
end SparseFramesHelper

open PrivateCompletionDictionaryCm (frames)
open ReachedBandPrivateDriverCm (Tape Bands Erasure bandFailure erasureBand compactAt tagAt)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 140000

/-! ### Helper slot-count constants (avoiding heavy `Fintype.card` synthesis) -/

namespace ErasureSlotsHelper
open PrivateMixedErasureDriverCm (ports)
def count : ℕ := ports.length
theorem price_le (m : Store Erasure Cell) (M : ℕ) (hM : ∀ i, (m i).length ≤ M) :
    FieldConfigReplayCm.price m ports ≤ (3 * M + 5) * count + 1 :=
  fieldConfigReplay_price_le m ports M (fun i _ => hM i)
end ErasureSlotsHelper

namespace LiveEchoSlotsHelper
open PrivateMixedLiveEchoCm (slots)
def count : ℕ := slots.length
theorem price_le (live : Store PrivateMixedRecoveryTailCm.Live Cell) (M : ℕ)
    (hM : ∀ i, (live i).length ≤ M) :
    PrivateMixedLiveEchoCm.price live ≤ 3 * ((3 * M + 5) * count + 1) + 2 := by
  unfold PrivateMixedLiveEchoCm.price
  have h1 := fieldConfigReplay_price_le live slots M (fun i _ => hM i)
  unfold count; omega
end LiveEchoSlotsHelper

namespace BootSlotsHelper
open private slots resident from PrivateRecipeQueueBootCm
def count : ℕ := slots.length
theorem price_le (src : PrivateRecipeResetPortsCm.Context) (M : ℕ)
    (hArc : src.archive.length ≤ M) (hSp : ∀ sp, (src.sparse sp).length ≤ M) :
    PrivateRecipeQueueBootCm.price src ≤ (3 * M + 5) * count + 1 := by
  unfold PrivateRecipeQueueBootCm.price
  refine fieldConfigReplay_price_le (resident src) slots M (fun i _ => ?_)
  cases i with
  | none => exact hArc
  | some sp => exact hSp sp
end BootSlotsHelper

/-! ### Section 3. Explicit Closed-Form `driverWorkCap` & `DriverWorkFit` -/

open RetainedScalarViewCm (fast)

structure DriverWorkBounds where
  ledgers : PrivateMixedLedgersCm.LedgersBounds
  firstCertsLen : ℕ
  laterCertsLen : ℕ
  eraseCost : ℕ
  erasureMaxLen : ℕ
  inputMaxLen : ℕ
  qQuota : ℕ
  solverLimit : ℕ
  sparseCount : ℕ
  sparseRowsLen : ℕ
  sparseEdges : ℕ
  sparseCols : ℕ
  sparseW : ℕ
  surveyPrice : ℕ
  dimMountPrice : ℕ
  kSize : ℕ
  columns : ℕ
  fWidth : ℕ
  ratCaps : PrivateMixedRationalTailCm.Caps
  ratViewTotal : ℕ
  ratViewLen : ℕ
  scratchLen : ℕ
  scalarLimit : ℕ
  recipeCtxM : ℕ
  recipeItemM : ℕ
  slotCount : ℕ
  resetReadMax : ℕ
  fieldIdSzMax : ℕ
  fieldExecSum : ℕ
  crtBillCap : ℕ
  crtStreamLen : ℕ

@[expose] def sparseSolveCap (D : DriverWorkBounds) : ℕ :=
  let gateCap := 3 * D.ledgers.origCount.size + 5 +
    quotaGateCap D.ledgers.origCount.size D.qQuota.size
  let expStreamLen := D.ledgers.retCount * (D.ledgers.expFrameW + 1)
  let frameCap := 4 * expStreamLen + 6
  let expSparseCap := D.surveyPrice + 1 + D.dimMountPrice + 1 +
    (D.sparseCount.size + 2 +
      (D.sparseEdges * (7 * D.sparseW + 11) + 4 +
        BitTape.PreHit.Main.Mark.ticks D.sparseEdges D.sparseRowsLen D.sparseCols D.sparseW
          D.sparseCount.log2))
  gateCap + 1 + (frameCap + 1 + expSparseCap + 2) + 5

def driverWorkCap {N : ℕ} (k : ℕ) (l : Ledger N) (D : DriverWorkBounds) : ℕ :=
  let certCap := 3 * D.firstCertsLen + 5 * D.laterCertsLen + 12
  let erasureReplayCap := (3 * D.erasureMaxLen + 5) * ErasureSlotsHelper.count + 1
  let erasureCap := D.eraseCost + 2 * erasureReplayCap + 4
  let expStreamLen := D.ledgers.retCount * (D.ledgers.expFrameW + 1)
  let ledgersCap := PrivateMixedLedgersCm.ledgersWorkCap D.ledgers + 1 +
    (3 * D.ledgers.origCount.size + 3 * expStreamLen + 9)
  let spCap := sparseSolveCap D
  let liveMax := D.inputMaxLen + PrivateMixedLedgersCm.ledgersWorkCap D.ledgers + D.qQuota.size + spCap + 50
  let liveEchoCap := 3 * ((3 * liveMax + 5) * LiveEchoSlotsHelper.count + 1) + 2
  let ratCap := PrivateMixedRationalTailCm.rationalTailCap N k D.columns D.fWidth D.sparseW D.ratCaps l.signed
  let scalarCap :=
    (4 * (D.ledgers.retCount * (D.scalarLimit + 1)) + 8 +
      Walk.price fast.code (fast.fee D.scalarLimit) D.ledgers.retCount) +
    (10 * (D.ledgers.retCount * (D.sparseW + 4)) + 30 * (D.ledgers.retCount * (D.scalarLimit + 1)) +
      Pick.Fold.steps N D.ledgers.retCount + 50 * D.ledgers.retCount + 80)
  let resetCap := 130 * D.resetReadMax + 10 * D.fieldIdSzMax + 250
  let bootCap := (3 * liveMax + 5) * BootSlotsHelper.count + 1
  let recipeCap :=
    ResidentRecipeLiteralQueueCm.fee_fast D.recipeCtxM D.recipeItemM D.slotCount + 1 +
    bootCap + 1 +
    (D.slotCount * (2 * resetCap + 6) + 2 * D.fieldExecSum + 1)
  let crtCap :=
    3 * D.crtStreamLen + D.crtBillCap + 512 * (N.size + 1) ^ 3 + 15 * N.size + D.scratchLen + 80
  certCap + erasureCap + ledgersCap + spCap + liveEchoCap + ratCap + scalarCap + recipeCap + crtCap + 200

/-- All explicit per-instance bounds needed to bound `ReachedNarrowDriverCm.fixedBlock`
by `driverWorkCap k l D`. -/
structure DriverWorkFit {N k : ℕ} (C : ℕ) [NeZero N] (big : 1 < N) (F : Family N k) (f : T)
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (c : ReachedRecoverStageCm.Scratch) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A qQuota solverLimit : ℕ) (qPos : 0 < qQuota) (fair : Stream) (cursor : ℕ)
    (first later : List Certificate) (eraseCost : ℕ) (D : DriverWorkBounds) : Prop where
  ledgersFit : PrivateMixedLedgersCm.LedgersFit l.resident l.context l.windows.low l.windows.high
    l.report l.original l.retained D.ledgers
  firstCertsLen : (frames first).length ≤ D.firstCertsLen
  laterCertsLen : (frames later).length ≤ D.laterCertsLen
  eraseCostLe : eraseCost ≤ D.eraseCost
  erasureMaxLen : ∀ i, (l.resident.erasure i).length ≤ D.erasureMaxLen
  inputMaxLen : ∀ i, (l.input i).length ≤ D.inputMaxLen
  qQuotaLe : qQuota ≤ D.qQuota
  solverLimitLe : solverLimit ≤ D.solverLimit
  sparseCount : l.count = D.sparseCount
  sparseRowsLen : (rows l.records).length = D.sparseRowsLen
  sparseEdges : ((rows l.records).map List.length).sum = D.sparseEdges
  sparseCols : (LatePublicSparseErasure.keys id (rows l.records)).length = D.sparseCols
  sparseW : MaterializedRecordEncoder.width (rows l.records) = D.sparseW
  surveyPrice : ExpandedLedgerSurveyCm.price l.records solverLimit ≤ D.surveyPrice
  dimMountPrice : SparseDimensionMountCm.price (info l.records)
    (LatePublicSparseErasure.keys id (rows l.records)).length ≤ D.dimMountPrice
  kSize : k.size ≤ D.kSize
  columns : C = D.columns
  fWidth : TreeIO.width f = D.fWidth
  ratCaps : p = D.ratCaps
  ratViewTotal : ReachedSignedRationalArchiveCm.total l.signed ≤ D.ratViewTotal
  ratViewLen : (ReachedSignedRationalArchiveCm.payload l.signed).length ≤ D.ratViewLen
  scratchLen : c.index.length + c.limit.length + c.clock.length ≤ D.scratchLen
  scalarLimit : l.windows.limit = D.scalarLimit
  recipeVisits : ∀ s ∈ slots, ResidentFieldRecipeCm.visits F s.id s.width ≤ D.recipeCtxM
  recipeMsg : ∀ s ∈ slots, TreeIO.width (ResidentRecipeQueueCm.message s) ≤ D.recipeCtxM
  recipeCtx : TreeIO.width (ResidentRecipeQueueCm.context N f) ≤ D.recipeCtxM
  recipeItemW : ∀ s ∈ slots, ReachedResidentRecipeWireCm.weight (ResidentRecipeQueueCm.request s) ≤ D.recipeItemM
  recipeItemWire : ∀ s ∈ slots, (ResidentRecipeQueueCm.wire s).length ≤ D.recipeItemM
  slotCount : slots.length = D.slotCount
  resetReadMax : ∀ q ∈ ResidentRecipeRecoveryMountCm.ready slots,
    PrivateRecipeResetStepsCm.readCost ⟨N, q⟩ ≤ D.resetReadMax
  fieldIdSzMax : ∀ q ∈ ResidentRecipeRecoveryMountCm.ready slots, q.field.size ≤ D.fieldIdSzMax
  fieldExecSum : ∀ (hQ : qQuota ≤ l.count),
    let reply := sparseAnswer l.records (Nat.lt_of_lt_of_le qPos hQ) l.countFits fair cursor
    let ansLen := (Validate.binary (MaterializedRecordEncoder.width (rows l.records)) reply).length
    ((ResidentRecipeRecoveryMountCm.ready slots).map fun q =>
      ReachedSignedViewArchiveCm.price q.field l.signed + 1 +
        (4 * (ReachedSignedViewArchiveCm.payload q.field l.signed).length + 7) + 1 +
        (3 * ansLen + 4 + 1 + 7) + 1 +
        SelectedSignedFieldPacketCm.price q l.signed A (MaterializedRecordEncoder.width (rows l.records)) reply).sum ≤
      D.fieldExecSum
  crtBillCap : ∀ (hQ : qQuota ≤ l.count),
    let reply := sparseAnswer l.records (Nat.lt_of_lt_of_le qPos hQ) l.countFits fair cursor
    let ps := PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply
    MultiFieldFoldCm.bill A ps ≤ D.crtBillCap
  crtStreamLen : ∀ (hQ : qQuota ≤ l.count),
    let reply := sparseAnswer l.records (Nat.lt_of_lt_of_le qPos hQ) l.countFits fair cursor
    let ps := PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply
    (MultiFieldFoldCm.stream ps).length ≤ D.crtStreamLen

/-! ### Section 4. Bounded Execution Theorems (`continued_bounded`) -/

private theorem expandedSparse_price_le {N : ℕ} (l : Ledger N) (solverLimit : ℕ) (D : DriverWorkBounds)
    (hCnt : l.count = D.sparseCount)
    (hRows : (rows l.records).length = D.sparseRowsLen)
    (hEdges : ((rows l.records).map List.length).sum = D.sparseEdges)
    (hCols : (LatePublicSparseErasure.keys id (rows l.records)).length = D.sparseCols)
    (hW : MaterializedRecordEncoder.width (rows l.records) = D.sparseW)
    (hSurv : ExpandedLedgerSurveyCm.price l.records solverLimit ≤ D.surveyPrice)
    (hDim : SparseDimensionMountCm.price (info l.records)
      (LatePublicSparseErasure.keys id (rows l.records)).length ≤ D.dimMountPrice) :
    ExpandedSparseCm.price l.records l.count solverLimit ≤
      D.surveyPrice + 1 + D.dimMountPrice + 1 +
      (D.sparseCount.size + 2 +
        (D.sparseEdges * (7 * D.sparseW + 11) + 4 +
          BitTape.PreHit.Main.Mark.ticks D.sparseEdges D.sparseRowsLen D.sparseCols D.sparseW
            D.sparseCount.log2)) := by
  unfold ExpandedSparseCm.price
  rw [hCols] at hDim
  simp only [Fintype.card_fin, Wave3GCRTSparseClock.actual_weight, Rank.withRank, List.length_map,
    Wave3GCRTSparseClock.emitted_count, hCnt, hRows, hEdges, hCols, hW]
  omega

namespace RecoveryTailHelper

open private rationalExec tag_test closeReady sources closeRead close_exec rowTag tagIsRow
  succeed scalarExec recipeExec close from PrivateMixedRecoveryTailCm
open private recipeLink queueLink from ResidentRecipeRecoveryMountCm

theorem recoveryTail_reached_bounded {N k C : ℕ} [NeZero N] (big : 1 < N)
    (F : Family N k) (f : T) (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (seed : ZMod N) (c : ReachedRecoverStageCm.Scratch)
    (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A q solverLimit M : ℕ) (qPos : 0 < q) (fair : Stream) (cursor : ℕ)
    (ready : BitYFlag.Ready F f C) (recoverFits : RecoverFit l p slots big M)
    (first later : List Certificate) (eraseCost : ℕ) (D : DriverWorkBounds)
    (hFit : DriverWorkFit C big F f l p c slots A q solverLimit qPos fair cursor first later eraseCost D)
    (h : q ≤ l.count)
    (prod : Store PrivateMixedLedgersCm.Port Cell)
    (solver : Store ExpandedSparseCm.Tape Cell)
    (archiveSigned : prod PrivateMixedLedgersCm.signedPort = (PostPeelSignedArchiveCm.stream l.signed).reverse)
    (originalTape : prod (.inl (.inl QualifiedRetainedMainCm.outputPort)) =
      (batch (ReachedRow.output l.windows.field l.windows.low l.windows.high) l.origins).reverse)
    (replyTape : solver ReachedExpandedRadixCm.answerAt =
      Validate.binary (MaterializedRecordEncoder.width (rows l.records))
        (sparseAnswer l.records (Nat.lt_of_lt_of_le qPos h) l.countFits fair cursor))
    (statusTape : solver ReachedExpandedRadixCm.statusAt =
      [.bit (sparseAnswer l.records (Nat.lt_of_lt_of_le qPos h) l.countFits fair cursor).isSome])
    (okay : (sparseAnswer l.records (Nat.lt_of_lt_of_le qPos h) l.countFits fair cursor).isSome = true)
    (liveMax : ℕ)
    (hLivePort : ∀ i, (PrivateMixedSparsePortCm.state prod solver [] [.bit true] i).length ≤ liveMax) :
    let live := PrivateMixedSparsePortCm.state prod solver [] [.bit true]
    let reply := sparseAnswer l.records (Nat.lt_of_lt_of_le qPos h) l.countFits fair cursor
    let publicRoot := (PrivateMixedRationalTailCm.eval p F l.signed reply).1
    let ps := PrivateMixedRecoveryQueueCm.packets (ResidentRecipeRecoveryMountCm.ready slots) l.signed reply
    let ratCap := PrivateMixedRationalTailCm.rationalTailCap N k D.columns D.fWidth D.sparseW D.ratCaps l.signed
    let scalarCap :=
      (4 * (D.ledgers.retCount * (D.scalarLimit + 1)) + 8 +
        Walk.price fast.code (fast.fee D.scalarLimit) D.ledgers.retCount) +
      (10 * (D.ledgers.retCount * (D.sparseW + 4)) + 30 * (D.ledgers.retCount * (D.scalarLimit + 1)) +
        Pick.Fold.steps N D.ledgers.retCount + 50 * D.ledgers.retCount + 80)
    let resetCap := 130 * D.resetReadMax + 10 * D.fieldIdSzMax + 250
    let bootCap := (3 * liveMax + 5) * BootSlotsHelper.count + 1
    let recipeCap :=
      ResidentRecipeLiteralQueueCm.fee_fast D.recipeCtxM D.recipeItemM D.slotCount + 1 +
      bootCap + 1 + (D.slotCount * (2 * resetCap + 6) + 2 * D.fieldExecSum + 1)
    let crtCap :=
      3 * D.crtStreamLen + D.crtBillCap + 512 * (N.size + 1) ^ 3 + 15 * N.size + D.scratchLen + 80
    ∃ (done : Store PrivateMixedRecoveryTailCm.Tape Cell) (recCost : ℕ),
      (PrivateMixedRecoveryTailCm.block (F := F) (f := f) big).Exec
        (PrivateMixedRecoveryTailCm.bank live (PrivateMixedLiveEchoCm.localState p c seed slots live live live))
        done recCost ∧
      recCost ≤ ratCap + scalarCap + recipeCap + crtCap + 20 ∧
      (∀ i, done (PrivateMixedRecoveryTailCm.compactAt i) =
        Compact.output N (PrivateMixedRecoveryTailCm.result A
          (PrivateMixedRecoveryTailCm.scalarRoot seed l.origins reply) ps publicRoot) i) ∧
      ∀ d, PrivateMixedRecoveryTailCm.result A
        (PrivateMixedRecoveryTailCm.scalarRoot seed l.origins reply) ps publicRoot = some d →
        BitXHeap.Safe N d := by
  intro live reply publicRoot ps ratCap scalarCap resetCap bootCap recipeCap crtCap
  let source : PrivateRecipeResetPortsCm.Context :=
    ⟨prod, solver, (PostPeelSignedArchiveCm.stream l.signed).reverse⟩
  let wVal := MaterializedRecordEncoder.width (rows l.records)
  let recipeState := ResidentRecipeRecoveryMountCm.bank (Walk.place
    (batch ResidentRecipeQueueCm.message slots) (ResidentRecipeQueueCm.context N f) [])
    (ResidentRecipeRecoveryMountCm.stage source (PrivateRecipeQueueBootCm.blank []))
  let base := PrivateMixedRecoveryTailCm.initial (k := k) p f live c seed recipeState
  have hLocalEq : PrivateMixedLiveEchoCm.localState p c seed slots live live live = base := rfl
  rw [hLocalEq]
  have hReplyLen : (reply.getD []).length ≤ l.signed.length := by
    have h1 := sparseAnswer_length_le l.records (Nat.lt_of_lt_of_le qPos h) l.countFits fair cursor
    dsimp only [reply]
    simpa only [Ledger.signed, Ledger.records, List.length_map] using h1
  have hLiveSigned : live PrivateMixedSparsePortCm.recoveryPort = (PostPeelSignedArchiveCm.stream l.signed).reverse :=
    archiveSigned
  obtain ⟨rat, paidRat, recovered, hRatLe, word, tag, keptRat⟩ :=
    PrivateMixedRationalTailCm.reached_fast wVal p F f live l.signed reply
      hLiveSigned replyTape statusTape big ready (recoverFits.rational reply okay) hReplyLen
  have hRatCapEq : PrivateMixedRationalTailCm.rationalTailCap N k C (TreeIO.width f) wVal p l.signed = ratCap := by
    dsimp only [wVal]
    rw [hFit.columns, hFit.fWidth, hFit.sparseW, hFit.ratCaps]
  rw [hRatCapEq] at hRatLe
  let mid : PrivateMixedRecoveryTailCm.Local := {base with rational := rat}
  have aRat := rationalExec base recovered keptRat (fun _ => rfl)
  have gateRat := tag_test live mid publicRoot tag
  change rat PrivateMixedRationalResultCm.tagAt = Compact.bin (ReachedRationalPortCm.tagNumber publicRoot) at tag
  change rat PrivateMixedRationalResultCm.valueAt = Pick.Scalar.num N.size (ReachedRationalPortCm.value publicRoot) at word
  cases actual : publicRoot with
  | failed =>
    rw [actual] at tag
    have wired := closeReady mid c (.failed : MainInternalChildLoop.Outcome N (ZMod N)) rfl rfl tag
    obtain ⟨last, finCost, closedR, hFinLe, ports⟩ := crtOutcomeClose_failed_bounded N c (sources mid)
    have ran : ReachedCRTOutcomeCloseCm.block.Exec (closeRead mid) last finCost := by rw [wired]; exact closedR
    obtain ⟨out, done, compactProof, _⟩ := close_exec (live := live) mid ran ports
    have noRead : rowTag (peek (PrivateMixedRecoveryTailCm.bank live mid)) = false := by
      simpa only [actual, tagIsRow] using gateRat
    refine ⟨out, _, aRat.seq (Rational.Branch.choose_no (P := succeed (F := F) (f := f) big) noRead done),
      ?_, ?_, ?_⟩
    · have hSc := hFit.scratchLen; dsimp only [crtCap]; omega
    · simpa only [actual, PrivateMixedRecoveryTailCm.result] using compactProof
    · intro d hd; simp only [PrivateMixedRecoveryTailCm.result] at hd; cases hd
  | factor d safety =>
    rw [actual] at tag word
    have wired := closeReady mid c (.factor d safety : MainInternalChildLoop.Outcome N (ZMod N)) rfl rfl tag
    have factorTape : (sources mid) 1 = Pick.Scalar.num N.size d := word
    obtain ⟨last, finCost, closedR, hFinLe, ports⟩ :=
      crtOutcomeClose_early_bounded safety c (sources mid) factorTape
    have ran : ReachedCRTOutcomeCloseCm.block.Exec (closeRead mid) last finCost := by rw [wired]; exact closedR
    obtain ⟨out, done, compactProof, _⟩ := close_exec (live := live) mid ran ports
    have noRead : rowTag (peek (PrivateMixedRecoveryTailCm.bank live mid)) = false := by
      simpa only [actual, tagIsRow] using gateRat
    refine ⟨out, _, aRat.seq (Rational.Branch.choose_no (P := succeed (F := F) (f := f) big) noRead done),
      ?_, ?_, ?_⟩
    · have hSc := hFit.scratchLen; dsimp only [crtCap]; omega
    · simpa only [actual, PrivateMixedRecoveryTailCm.result] using compactProof
    · intro fac hf; simp only [PrivateMixedRecoveryTailCm.result, Option.some.injEq] at hf
      exact hf ▸ safety
  | row z =>
    rw [actual] at tag word
    have hOrigReply : (reply.getD []).length ≤ l.origins.length := by
      simpa only [Ledger.origins, Ledger.signed, List.length_map] using hReplyLen
    obtain ⟨privOut, spentSc, scanned, hScLe, scalarWord, scalarKept⟩ :=
      scalarRecovery_exec_bounded big live seed l.windows.field l.windows.low l.windows.high
        l.windows.limit wVal l.origins reply originalTape replyTape statusTape
        recoverFits.scalarRoom recoverFits.scalarContext recoverFits.scalar hOrigReply
    have hScCapLe : spentSc ≤ scalarCap := by
      have hOrigLen : l.origins.length ≤ D.ledgers.retCount := by
        simp only [Ledger.origins, List.length_map]; exact hFit.ledgersFit.retCount
      have hWalkMono : Walk.price fast.code (fast.fee l.windows.limit) l.origins.length ≤
          Walk.price fast.code (fast.fee D.scalarLimit) D.ledgers.retCount := by
        rw [hFit.scalarLimit]
        unfold Walk.price Walk.unit TreeIO.cubic TreeIO.gas Arena.segmentCost Boot.price Arena.work
          Arena.tick Extract.price Arena.price
        gcongr
      have hFoldMono : Pick.Fold.steps N l.origins.length ≤ Pick.Fold.steps N D.ledgers.retCount :=
        Pick.Fold.steps_mono hOrigLen
      have hMul1 : l.origins.length * (l.windows.limit + 1) ≤ D.ledgers.retCount * (D.scalarLimit + 1) := by
        rw [hFit.scalarLimit]; exact Nat.mul_le_mul_right _ hOrigLen
      have hMul2 : l.origins.length * (wVal + 4) ≤ D.ledgers.retCount * (D.sparseW + 4) := by
        rw [show wVal = D.sparseW from hFit.sparseW]; exact Nat.mul_le_mul_right _ hOrigLen
      dsimp only [scalarCap]; omega
    have bSc := scalarExec mid scanned scalarKept (fun _ => rfl)
    let both : PrivateMixedRecoveryTailCm.Local := {mid with scalar := privOut}
    have hRecEmit := ResidentRecipeLiteralQueueCm.reached_fast big slots D.recipeCtxM D.recipeItemM
      hFit.recipeVisits hFit.recipeMsg hFit.recipeCtx hFit.recipeItemW hFit.recipeItemWire
    rw [ResidentRecipeRecoveryMountCm.wired slots] at hRecEmit
    let jobsStream := ReachedPrivateRecoveryQueueCm.jobs (ResidentRecipeRecoveryMountCm.ready slots)
    let ctxRec := ResidentRecipeQueueCm.context N f
    let stage0 := ResidentRecipeRecoveryMountCm.stage source (PrivateRecipeQueueBootCm.blank [])
    have hRecWrite := recipeLink.subrun hRecEmit
      (m := ResidentRecipeRecoveryMountCm.bank (Walk.place (batch ResidentRecipeQueueCm.message slots) ctxRec []) stage0)
      (s := ResidentRecipeRecoveryMountCm.bank (Walk.place jobsStream ctxRec []) stage0)
      (fun _ => rfl) (fun _ => rfl) (by rintro (_|_) h'; cases h'; rfl)
    have hBoot := PrivateRecipeQueueBootCm.loaded source jobsStream [] archiveSigned
    have hBootLe : PrivateRecipeQueueBootCm.price source ≤ bootCap := by
      refine BootSlotsHelper.price_le source liveMax ?_ ?_
      · have := hLivePort PrivateMixedSparsePortCm.recoveryPort
        change (PostPeelSignedArchiveCm.stream l.signed).reverse.length ≤ liveMax
        rw [← archiveSigned]; exact this
      · intro sp; exact hLivePort (.inr (.inr (.inr (.inl sp))))
    have hFieldSumLe :
        ((ResidentRecipeRecoveryMountCm.ready slots).map fun q =>
          ReachedSignedFieldLoadCm.price source.sparse q l.signed + 1 +
            SelectedSignedFieldPacketCm.price q l.signed A wVal reply).sum ≤ D.fieldExecSum := by
      have hSp : SelectedSignedSparseReplyCm.copyCost source.sparse =
          3 * (Validate.binary wVal reply).length + 4 + 1 + 7 := by
        unfold SelectedSignedSparseReplyCm.copyCost
        have hA : source.sparse ReachedExpandedRadixCm.answerAt = Validate.binary wVal reply := replyTape
        have hS : source.sparse ReachedExpandedRadixCm.statusAt = [.bit reply.isSome] := statusTape
        rw [hA, hS]; simp
      have hMapEq : ((ResidentRecipeRecoveryMountCm.ready slots).map fun q =>
            ReachedSignedFieldLoadCm.price source.sparse q l.signed + 1 +
              SelectedSignedFieldPacketCm.price q l.signed A wVal reply) =
          ((ResidentRecipeRecoveryMountCm.ready slots).map fun q =>
            ReachedSignedViewArchiveCm.price q.field l.signed + 1 +
              (4 * (ReachedSignedViewArchiveCm.payload q.field l.signed).length + 7) + 1 +
              (3 * (Validate.binary wVal reply).length + 4 + 1 + 7) + 1 +
              SelectedSignedFieldPacketCm.price q l.signed A wVal reply) := by
        refine List.map_congr_left (fun q _ => ?_)
        unfold ReachedSignedFieldLoadCm.price
        rw [hSp]
      rw [hMapEq]
      exact hFit.fieldExecSum h
    have hTailInit : PrivateRecipeQueueBootCm.installed source [] ReachedSignedFieldLoadCm.packetAt = [] := by
      simp [PrivateRecipeQueueBootCm.installed, PrivateRecipeQueueBootCm.blank,
        ReachedSignedFieldLoadCm.packetAt, SelectedSignedFieldPacketCm.packetAt]
    obtain ⟨finishedL, qPaid, hQExec, hQLe, hQPkt, _⟩ :=
      recipeQueue_exec_bounded source (ResidentRecipeRecoveryMountCm.ready slots) l.signed A wVal reply
        (PrivateRecipeQueueBootCm.installed source []) [] 0 resetCap
        (PrivateRecipeQueueBootCm.installed_stable source []) hTailInit
        archiveSigned rfl replyTape statusTape
        (le_of_eq (installed_capacity_zero source [] jobsStream))
        (fun q hq => by
          have h1 := hFit.resetReadMax q hq
          have h2 := hFit.fieldIdSzMax q hq
          dsimp only [resetCap]; omega)
    have hQRead := queueLink.subrun (hBoot.seq hQExec)
      (m := ResidentRecipeRecoveryMountCm.bank (Walk.place jobsStream ctxRec []) stage0)
      (s := ResidentRecipeRecoveryMountCm.bank (Walk.place [] ctxRec [])
        (ResidentRecipeRecoveryMountCm.stage source finishedL))
      (by rintro (_|u); rfl; cases u; rfl)
      (by rintro (_|u); rfl; cases u; rfl)
      (by
        rintro (p|_) h'
        · cases p <;> first | rfl | cases h'
        · cases h')
    let readyRecipe := ResidentRecipeRecoveryMountCm.bank (Walk.place [] ctxRec [])
      (ResidentRecipeRecoveryMountCm.stage source finishedL)
    have dRec := recipeExec (F := F) (f := f) big both (out := readyRecipe)
      (hRecWrite.seq hQRead) (fun _ => rfl) (fun _ => rfl)
    have hRecCostLe : ResidentRecipeLiteralQueueCm.fee_fast D.recipeCtxM D.recipeItemM slots.length + 1 +
        (PrivateRecipeQueueBootCm.price source + 1 + qPaid) ≤ recipeCap := by
      have hRdyLen : (ResidentRecipeRecoveryMountCm.ready slots).length = D.slotCount := by
        simp [ResidentRecipeRecoveryMountCm.ready, hFit.slotCount]
      rw [hRdyLen] at hQLe
      rw [hFit.slotCount]
      dsimp only [recipeCap]; omega
    let next : PrivateMixedRecoveryTailCm.Local := {both with recipe := readyRecipe}
    have wired := closeReady next c (.row z) rfl rfl tag
    have pack : (sources next) 0 = MultiFieldFoldCm.stream ps := by
      simpa only [sources, next, readyRecipe, ResidentRecipeRecoveryMountCm.packetsAt,
        ResidentRecipeRecoveryMountCm.bank, ResidentRecipeRecoveryMountCm.stage,
        PrivateMixedRecoveryQueueCm.packetsAt, PrivateRecipeResetCm.carry,
        PrivateMixedRecoveryQueueCm.bank, ReachedCRTProductCloseCm.sources,
        Sum.elim_inr, Sum.elim_inl, ps, List.append_nil] using hQPkt
    have publicTape : (sources next) 1 = Pick.Scalar.num N.size z.val := word
    have privateTape : (sources next) 2 = Pick.Scalar.num N.size
        (PrivateMixedRecoveryTailCm.scalarRoot seed l.origins reply).val := scalarWord
    obtain ⟨last, finCost, closedR, hFinLe, ports, safeR⟩ :=
      crtOutcomeClose_row_bounded A ps (PrivateMixedRecoveryTailCm.scalarRoot seed l.origins reply)
        z big c (sources next) pack publicTape privateTape
    have hCrtLe : finCost ≤ crtCap := by
      have hB := hFit.crtBillCap h
      have hS := hFit.crtStreamLen h
      have hSc := hFit.scratchLen
      dsimp only [crtCap, ps, reply] at hB hS hFinLe ⊢
      omega
    have ran : ReachedCRTOutcomeCloseCm.block.Exec (closeRead next) last finCost := by rw [wired]; exact closedR
    obtain ⟨out, done, compactProof, _⟩ := close_exec (live := live) next ran ports
    have readFields : rowTag (peek (PrivateMixedRecoveryTailCm.bank live mid)) = true := by
      simpa only [actual, tagIsRow] using gateRat
    refine ⟨out, _, aRat.seq (Rational.Branch.choose_yes (D := close) readFields ((bSc.seq dRec).seq done)),
      ?_, ?_, ?_⟩
    · omega
    · simpa only [actual, PrivateMixedRecoveryTailCm.result] using compactProof
    · simpa only [actual, PrivateMixedRecoveryTailCm.result] using safeR

end RecoveryTailHelper

namespace DriverTailHelper

open PrivateMixedDriverTailCm (mark reject)
open private mountedProducer runSparse quotaPassed solverPassed tailExec tailLink mark_bank finished closed recovery from PrivateMixedDriverTailCm
open private counts from PrivateMixedSparsePortCm

theorem exec_cast {I : Type} {P Q : Draw.Block I} {m1 m2 s : Store I Cell} {bs cs : List Bool} {n : ℕ}
    (h : P.Exec m1 s bs n) (hP : P = Q) (hm : m1 = m2) (hcs : bs = cs) : Q.Exec m2 s cs n :=
  hP ▸ hm ▸ hcs ▸ h

private theorem expandedSparse_start_nil_zero_len (sp : ExpandedSparseCm.Tape) :
    (ExpandedSparseCm.start [] 0 sp).length ≤ 30 := by
  rcases sp with (((enc | u) | mrk) | b0) | extra
  · rcases enc with _ | p
    · decide
    · cases p <;> decide
  · cases u
    change (TreeIO.tape (Survey.state .nil 0 0)).length ≤ 30
    rw [TreeIO.tape_len]; simp [Survey.state, num, TreeIO.pair_width, TreeIO.nil_width]
  · rcases mrk with tr | metaP
    · rcases tr with t1 | t2
      · cases t1 <;> decide
      · cases t2 <;> decide
    · cases metaP <;> decide
  · cases b0 <;> decide
  · simp [ExpandedSparseCm.start, ExpandedSparseCm.bank, SparseDimensionMountCm.bank]

theorem driverTail_reached_bounded {N k C : ℕ} [NeZero N] (big : 1 < N)
    (F : Family N k) (f : T) (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (seed : ZMod N) (c : ReachedRecoverStageCm.Scratch)
    (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A q solverLimit M : ℕ) (qPos : 0 < q) (fair : Stream) (cursor : ℕ)
    (ready : BitYFlag.Ready F f C) (solveFits : SolveFit l solverLimit)
    (recoverFits : RecoverFit l p slots big M)
    (first later : List Certificate) (eraseCost : ℕ) (D : DriverWorkBounds)
    (hFit : DriverWorkFit C big F f l p c slots A q solverLimit qPos fair cursor first later eraseCost D) :
    let s := PrivateMixedLiveEchoCm.waiting p c seed slots
    let outcome := chosen l p A q qPos seed slots fair cursor
    let coins := drawBits l q fair cursor
    let expStreamLen := D.ledgers.retCount * (D.ledgers.expFrameW + 1)
    let ledgersCap := PrivateMixedLedgersCm.ledgersWorkCap D.ledgers + 1 +
      (3 * D.ledgers.origCount.size + 3 * expStreamLen + 9)
    let spCap := sparseSolveCap D
    let liveMax := D.inputMaxLen + PrivateMixedLedgersCm.ledgersWorkCap D.ledgers + D.qQuota.size + spCap + 50
    let liveEchoCap := 3 * ((3 * liveMax + 5) * LiveEchoSlotsHelper.count + 1) + 2
    let ratCap := PrivateMixedRationalTailCm.rationalTailCap N k D.columns D.fWidth D.sparseW D.ratCaps l.signed
    let scalarCap :=
      (4 * (D.ledgers.retCount * (D.scalarLimit + 1)) + 8 +
        Walk.price fast.code (fast.fee D.scalarLimit) D.ledgers.retCount) +
      (10 * (D.ledgers.retCount * (D.sparseW + 4)) + 30 * (D.ledgers.retCount * (D.scalarLimit + 1)) +
        Pick.Fold.steps N D.ledgers.retCount + 50 * D.ledgers.retCount + 80)
    let resetCap := 130 * D.resetReadMax + 10 * D.fieldIdSzMax + 250
    let bootCap := (3 * liveMax + 5) * BootSlotsHelper.count + 1
    let recipeCap :=
      ResidentRecipeLiteralQueueCm.fee_fast D.recipeCtxM D.recipeItemM D.slotCount + 1 +
      bootCap + 1 + (D.slotCount * (2 * resetCap + 6) + 2 * D.fieldExecSum + 1)
    let crtCap :=
      3 * D.crtStreamLen + D.crtBillCap + 512 * (N.size + 1) ^ 3 + 15 * N.size + D.scratchLen + 80
    ∃ out paid, (PrivateMixedDriverTailCm.block (F := F) (f := f) big).Exec
        (PrivateMixedDriverTailCm.bank
          (PrivateMixedSolveMirrorsCm.pending l.input (ExpandedSparseCm.start [] 0) (Compact.bin q) []) s [])
        out coins paid ∧
      paid ≤ ledgersCap + spCap + liveEchoCap + ratCap + scalarCap + recipeCap + crtCap + 100 ∧
      Draw.Covers fair cursor coins ∧
      out PrivateMixedDriverTailCm.tagAt = [outcome.tag] ∧
      (∀ i, out (PrivateMixedDriverTailCm.compactAt i) = Compact.output N outcome.answer i) ∧
      ∀ d, outcome.answer = some d → BitXHeap.Safe N d := by
  intro s outcome coins expStreamLen ledgersCap spCap liveMax liveEchoCap ratCap scalarCap resetCap bootCap recipeCap crtCap
  let entry := PrivateMixedDriverTailCm.bank
    (PrivateMixedSolveMirrorsCm.pending l.input (ExpandedSparseCm.start [] 0) (Compact.bin q) []) s []
  obtain ⟨prod, emitCost, emitted, hEmitLe, archiveFrames, archiveSigned, natural, originalTape⟩ :=
    PrivateMixedLedgersCm.produced_with_origin_fast l.resident l.context
      l.windows.low l.windows.high l.report l.original l.mask l.retained D.ledgers hFit.ledgersFit
      l.latch l.signedTape l.shape l.actualMask l.selected l.actualSigned
  have built := mountedProducer (q := q) s emitted
  have measured : prod PrivateMixedLedgersCm.countPort = Compact.bin l.count := natural
  have hCntLe : l.count ≤ D.ledgers.origCount := by
    have h1 : l.count ≤ l.mask.length := List.count_le_length
    have h2 : l.original.length ≤ D.ledgers.origCount := hFit.ledgersFit.origCount
    have h3 := l.shape
    omega
  have hExpLen : (ExpandedSignedLedgerAppendCm.stream l.records).length ≤ expStreamLen := by
    have hAux : ∀ rs : List (ReachedMixedLedgerCm.Ready (N := N) l.resident l.windows.field l.report l.peelLimit),
        (∀ r ∈ rs, TreeIO.width (frame r.expanded) ≤ D.ledgers.expFrameW) →
        (ExpandedSignedLedgerAppendCm.stream (rs.map ReachedMixedLedgerCm.Ready.expanded)).length ≤
          rs.length * (D.ledgers.expFrameW + 1) := by
      intro rs hrs
      induction rs with
      | nil => simp [ExpandedSignedLedgerAppendCm.stream, batch]
      | cons r rs ih =>
        have h1 := hrs r List.mem_cons_self
        have h2 := ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, ExpandedSignedLedgerAppendCm.stream, batch, List.flatMap_cons,
          List.length_append, Packing.segment, TreeIO.tape_len, List.length_cons, List.length_nil,
          Nat.add_mul, one_mul] at h2 ⊢
        omega
    exact (hAux l.retained hFit.ledgersFit.rowExpFrameW).trans (Nat.mul_le_mul_right _ hFit.ledgersFit.retCount)
  have hMirrorLe : PrivateMixedSolveMirrorsCm.price prod ≤ 3 * D.ledgers.origCount.size + 3 * expStreamLen + 9 := by
    unfold PrivateMixedSolveMirrorsCm.price
    rw [measured, Compact.bin_len,
      show prod PrivateMixedSparsePortCm.framePort = (ExpandedSignedLedgerAppendCm.stream l.records).reverse from archiveFrames,
      List.length_reverse]
    have hSz := Nat.size_le_size hCntLe
    omega
  have hGateLe : gateFee l.count q ≤
      3 * D.ledgers.origCount.size + 5 + quotaGateCap D.ledgers.origCount.size D.qQuota.size := by
    unfold gateFee
    have hSz1 : l.count.size ≤ D.ledgers.origCount.size := Nat.size_le_size hCntLe
    have hSz2 : q.size ≤ D.qQuota.size := Nat.size_le_size hFit.qQuotaLe
    have h1 := quotaGate_price_le l.count q D.ledgers.origCount.size D.qQuota.size hSz1 hSz2
    omega
  by_cases h : q ≤ l.count
  · obtain ⟨solver, scan, covers, replyTape, statusTape, kept⟩ :=
      PrivateMixedSparsePortCm.solve prod l.records qPos h l.countFits measured archiveFrames
        solverLimit solveFits.positive solveFits.count solveFits.records fair cursor
    let live := PrivateMixedSparsePortCm.state prod solver [] [.bit true]
    let reply := sparseAnswer l.records (Nat.lt_of_lt_of_le qPos h) l.countFits fair cursor
    have hSparseLe :
        gateFee l.count q + 1 + (frameFee l.records + 1 + ExpandedSparseCm.price l.records l.count solverLimit + 2) ≤
        spCap := by
      have hFr : frameFee l.records ≤ 4 * expStreamLen + 6 := by
        unfold frameFee; omega
      have hES := expandedSparse_price_le l solverLimit D hFit.sparseCount hFit.sparseRowsLen
        hFit.sparseEdges hFit.sparseCols hFit.sparseW hFit.surveyPrice hFit.dimMountPrice
      dsimp only [spCap, sparseSolveCap, expStreamLen] at *
      omega
    have b := runSparse s scan
    have gate : quotaPassed (peek (PrivateMixedDriverTailCm.bank live s [])) = true := rfl
    have storedStatus : live PrivateMixedSparsePortCm.statusPort = [.bit reply.isSome] := statusTape
    by_cases okay : reply.isSome = true
    · have gateSparse : solverPassed (peek (PrivateMixedDriverTailCm.bank live s [])) = true := by
        change ((live PrivateMixedSparsePortCm.statusPort).head? == some (.bit true)) = true
        simp [storedStatus, okay]
      have hProdPort : ∀ i, (prod i).length ≤ D.inputMaxLen + PrivateMixedLedgersCm.ledgersWorkCap D.ledgers := by
        intro i
        have h1 := drawBlock_exec_length emitted i
        change (prod i).length ≤ (l.input i).length + emitCost at h1
        have h2 := hFit.inputMaxLen i
        omega
      have hLivePort : ∀ i, (live i).length ≤ liveMax := by
        intro i
        have hScanLen := drawBlock_exec_length scan i
        have hInitLive : (PrivateMixedSparsePortCm.state prod (ExpandedSparseCm.start [] 0) (Compact.bin q) [] i).length ≤
            D.inputMaxLen + PrivateMixedLedgersCm.ledgersWorkCap D.ledgers + D.qQuota.size + 40 := by
          rcases i with p | (cnt | (frm | (sp | (fl | u))))
          · have := hProdPort p; change (prod p).length ≤ _; omega
          · change (counts prod cnt).length ≤ _
            unfold counts
            split_ifs
            · have := hProdPort PrivateMixedLedgersCm.countPort; omega
            · simp
          · exact (SparseFramesHelper.state_frames_len prod q frm _ (hProdPort PrivateMixedSparsePortCm.framePort)).trans
              (by omega)
          · change (ExpandedSparseCm.start [] 0 sp).length ≤ _
            have := expandedSparse_start_nil_zero_len sp
            omega
          · cases fl
            · change (Compact.bin q).length ≤ _
              rw [Compact.bin_len]
              have := Nat.size_le_size hFit.qQuotaLe; omega
            · change ([] : List Cell).length ≤ _; simp
          · cases u; change ([] : List Cell).length ≤ _; simp
        dsimp only [live, liveMax] at hScanLen ⊢
        omega
      have hEchoLe : PrivateMixedLiveEchoCm.price live ≤ liveEchoCap :=
        LiveEchoSlotsHelper.price_le live liveMax hLivePort
      have echoed := PrivateMixedLiveEchoCm.mounted p c seed slots live
      have echo := tailExec echoed
      have scalarTape : prod (.inl (.inl QualifiedRetainedMainCm.outputPort)) =
          (batch (ReachedRow.output l.windows.field l.windows.low l.windows.high) l.origins).reverse := by
        simpa only [Ledger.origins, ReachedMixedLedgerCm.Ready.raw, batch, List.flatMap_map] using originalTape
      obtain ⟨done, recCost, used, hRecLe, compactProof, safe⟩ :=
        RecoveryTailHelper.recoveryTail_reached_bounded big F f l p seed c slots A q solverLimit M
          qPos fair cursor ready recoverFits first later eraseCost D hFit h prod solver
          archiveSigned scalarTape replyTape statusTape okay liveMax hLivePort
      have recover := tailLink.subrun used
        (m := Sum.elim (PrivateMixedRecoveryTailCm.bank live (PrivateMixedLiveEchoCm.localState p c seed slots live live live))
          (fun _ => [])) (s := Sum.elim done (fun _ => []))
        (fun _ => rfl) (fun _ => rfl) (by
          rintro (i|u) off
          · rw [tailLink.forward i (.inl i) rfl] at off; cases off
          · cases u; rfl)
      let last : Store PrivateMixedDriverTailCm.Tape Cell := fun t => match t with | .inr () => [.last] | .inl i => done i
      have markDone : (mark .last).Exec (Sum.elim done (fun _ => [])) last 1 := by
        apply Order.Control.exec
        rintro (_|⟨⟩) <;> rfl
      have final := Rational.Branch.choose_yes (D := reject.seq (mark .sep)) gateSparse ((echo.seq recover).seq markDone)
      have run := Rational.Branch.choose_yes (D := reject.seq (mark .mark)) gate final
      have hFull := exec_cast (Q := PrivateMixedDriverTailCm.block (F := F) (f := f) big)
        (m2 := entry) (cs := coins) ((built.seq b).seq run.draw)
        (by simp only [PrivateMixedDriverTailCm.block, PrivateMixedDriverTailCm.solvePrefix,
          finished, closed, recovery])
        (by simp only [entry, Ledger.input])
        (by simp only [coins, drawBits, ite_eq_left h, List.nil_append, List.append_nil])
      refine ⟨last, _, hFull, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [ledgersCap, ratCap, scalarCap, resetCap, bootCap, recipeCap, crtCap] at hRecLe ⊢; omega
      · simpa only [coins, drawBits, ite_eq_left h] using covers
      · simp only [last, PrivateMixedDriverTailCm.tagAt, outcome, chosen, dite_eq_left h, reply, okay, ite_true, Exit.tag]
      · intro i
        simpa only [last, PrivateMixedDriverTailCm.compactAt, outcome, chosen, dite_eq_left h, reply, okay,
          ite_true, Exit.answer] using compactProof i
      · simpa only [outcome, chosen, dite_eq_left h, reply, okay, ite_true, Exit.answer] using safe
    · have noReply : reply.isSome = false := Bool.eq_false_iff.mpr okay
      have gateSparse : solverPassed (peek (PrivateMixedDriverTailCm.bank live s [])) = false := by
        change ((live PrivateMixedSparsePortCm.statusPort).head? == some (.bit true)) = false
        simp [storedStatus, noReply]
      have failed := reject_exec_bounded N c live s rfl
      let out := PrivateMixedDriverTailCm.bank live {s with compact := Compact.output N none} [.sep]
      have written : (mark .sep).Exec (PrivateMixedDriverTailCm.bank live {s with compact := Compact.output N none} []) out 1 :=
        mark_bank _ _ _
      have rejectSparse := Rational.Branch.choose_no (P := (recovery (F := F) (f := f) big).seq (mark .last))
        gateSparse (failed.seq written)
      have run := Rational.Branch.choose_yes (D := reject.seq (mark .mark)) gate rejectSparse
      have hFull := exec_cast (Q := PrivateMixedDriverTailCm.block (F := F) (f := f) big)
        (m2 := entry) (cs := coins) ((built.seq b).seq run.draw)
        (by simp only [PrivateMixedDriverTailCm.block, PrivateMixedDriverTailCm.solvePrefix,
          finished, closed])
        (by simp only [entry, Ledger.input])
        (by simp only [coins, drawBits, ite_eq_left h, List.nil_append, List.append_nil])
      refine ⟨out, _, hFull, ?_, ?_, ?_, ?_, ?_⟩
      · have hSc := hFit.scratchLen; dsimp only [ledgersCap, crtCap]; omega
      · simpa only [coins, drawBits, ite_eq_left h] using covers
      · simp only [out, PrivateMixedDriverTailCm.bank, PrivateMixedDriverTailCm.tagAt, outcome, chosen,
          dite_eq_left h, reply, ite_eq_right okay, Exit.tag, Sum.elim_inr]
      · intro i
        simp only [out, PrivateMixedDriverTailCm.compactAt, PrivateMixedDriverTailCm.bank,
          PrivateMixedRecoveryTailCm.bank, PrivateMixedRecoveryTailCm.compactAt, outcome, chosen,
          dite_eq_left h, reply, ite_eq_right okay, Exit.answer, Sum.elim_inl]
      · intro d found
        simp only [outcome, chosen, dite_eq_left h, reply, ite_eq_right okay, Exit.answer] at found
        cases found
  · have below : l.count < q := Nat.lt_of_not_ge h
    have rejected := PrivateMixedSparsePortCm.short prod measured below
    let live := PrivateMixedSparsePortCm.state prod (ExpandedSparseCm.start [] l.count) [] []
    have b := runSparse s rejected
    have gate : quotaPassed (peek (PrivateMixedDriverTailCm.bank live s [])) = false := rfl
    have failed := reject_exec_bounded N c live s rfl
    let out := PrivateMixedDriverTailCm.bank live {s with compact := Compact.output N none} [.mark]
    have written : (mark .mark).Exec (PrivateMixedDriverTailCm.bank live {s with compact := Compact.output N none} []) out 1 :=
      mark_bank _ _ _
    have run := Rational.Branch.choose_no (P := Rational.Branch.choose solverPassed
      ((recovery (F := F) (f := f) big).seq (mark .last)) (reject.seq (mark .sep))) gate (failed.seq written)
    have hFull := exec_cast (Q := PrivateMixedDriverTailCm.block (F := F) (f := f) big)
      (m2 := entry) (cs := coins) ((built.seq b).seq run.draw)
      (by simp only [PrivateMixedDriverTailCm.block, PrivateMixedDriverTailCm.solvePrefix,
        finished, closed])
      (by simp only [entry, Ledger.input])
      (by simp only [coins, drawBits, ite_eq_right h, List.nil_append])
    refine ⟨out, _, hFull, ?_, ?_, ?_, ?_, ?_⟩
    · have hSc := hFit.scratchLen; dsimp only [ledgersCap, spCap, sparseSolveCap, crtCap]; omega
    · simp only [coins, drawBits, ite_eq_right h]; trivial
    · simp only [out, PrivateMixedDriverTailCm.bank, PrivateMixedDriverTailCm.tagAt, outcome, chosen,
        dite_eq_right h, Exit.tag, Sum.elim_inr]
    · intro i
      simp only [out, PrivateMixedDriverTailCm.compactAt, PrivateMixedDriverTailCm.bank,
        PrivateMixedRecoveryTailCm.bank, PrivateMixedRecoveryTailCm.compactAt, outcome, chosen,
        dite_eq_right h, Exit.answer, Sum.elim_inl]
    · intro d found
      simp only [outcome, chosen, dite_eq_right h, Exit.answer] at found
      cases found

end DriverTailHelper

namespace BandDriverHelper

open PrivateMixedErasureDriverCm (start ports)
open private erasureLink driverLink from PrivateMixedErasureDriverCm
open private tailLink tailPort wired aside laterClear stop from ReachedBandPrivateDriverCm
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off drawSub)

/-- Full work-bounded execution theorem for `ReachedNarrowDriverCm.fixedBlock`
(matching `ReachedNarrowDriverCm.continued` + `paid ≤ driverWorkCap k l D`). -/
theorem continued_bounded {N k C : ℕ} [NeZero N] (big : 1 < N) (F : Family N k) (f : T)
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps) (seed : ZMod N)
    (c : ReachedRecoverStageCm.Scratch) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A q solverLimit M : ℕ) (qPos : 0 < q) (fair : Stream) (cursor : ℕ)
    (band : Store Bands Cell) (mask : Store WideQualifiedMaskCm.Mask Cell)
    (requests : Store WideQualifiedMaskCm.Demand Cell) (wide firstMiss : List Cell)
    (first later : List Certificate) {eraseCost : ℕ}
    (clear : band bandFailure = [])
    (readFirst : band (.inl PrivateSeededPairedBandsCm.firstKeyPort) = (frames first).reverse)
    (readLater : band (.inl PrivateSeededPairedBandsCm.laterKeyPort) = (frames later).reverse)
    (sameBand : ∀ i, mask (.inl (.inl i)) = band (.inl i))
    (keptBand : ∀ i, l.resident.erasure (erasureBand i) = band (.inl i))
    (erased : WideErasureUseCm.block.Exec (WideQualifiedMaskCm.bank mask requests
      (WideCompletionGateCm.bank wide (frames (first ++ later)).reverse firstMiss [] []) [])
      l.resident.erasure eraseCost)
    (ready : BitYFlag.Ready F f C) (solveFits : SolveFit l solverLimit)
    (recoverFits : RecoverFit l p slots big M)
    (D : DriverWorkBounds)
    (hFit : DriverWorkFit C big F f l p c slots A q solverLimit qPos fair cursor first later eraseCost D) :
    let s := PrivateMixedLiveEchoCm.waiting p c seed slots
    let driver := start l s q (fun _ => []) (fun _ => [])
    let outcome := chosen l p A q qPos seed slots fair cursor
    let coins := drawBits l q fair cursor
    ∃ out paid, ReachedNarrowDriverCm.fixedBlock.Exec
        (ReachedNarrowCertificatesCm.place band mask requests wide firstMiss [] [] driver) out coins paid ∧
      paid ≤ driverWorkCap k l D ∧
      Draw.Covers fair cursor coins ∧ out tagAt = [outcome.tag] ∧
      (∀ i, out (compactAt i) = Compact.output N outcome.answer i) ∧
      (∀ i, out (.inl i) = band i) ∧
      ∀ d, outcome.answer = some d → BitXHeap.Safe N d := by
  intro s driver outcome coins
  have collect := ReachedNarrowCertificatesCm.mounted band mask requests wide firstMiss first later driver readFirst readLater
  let before := WideQualifiedMaskCm.bank mask requests (WideCompletionGateCm.bank wide
    (frames (first ++ later)).reverse firstMiss [] []) []
  let cold := start l s q (fun _ => []) (fun _ => [])
  let warm := start l s q l.resident.erasure l.resident.erasure
  have hEraseSub := erasureLink.subrun erased
    (m := PrivateMixedErasureDriverCm.bank before cold)
    (s := PrivateMixedErasureDriverCm.bank l.resident.erasure cold)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (i|_) h
      · rw [erasureLink.forward i (.inl i) rfl] at h; cases h
      · rfl)
  have hInst := PrivateMixedErasureDriverCm.installed l s q
  obtain ⟨tailOut, tailPaid, hTailRan, hTailLe, hCov, hTag, hComp, hSafe⟩ :=
    DriverTailHelper.driverTail_reached_bounded big F f l p seed c slots A q solverLimit M qPos fair cursor
      ready solveFits recoverFits first later eraseCost D hFit
  have hTailSub := driverLink.drawRun hTailRan
    (m := PrivateMixedErasureDriverCm.bank l.resident.erasure warm)
    (s := PrivateMixedErasureDriverCm.bank l.resident.erasure tailOut)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_|i) h
      · rfl
      · rw [driverLink.forward i (.inr i) rfl] at h; cases h)
  have hErasureRan := DriverTailHelper.exec_cast (Q := PrivateMixedErasureDriverCm.block (F := F) (f := f) big)
    (m2 := PrivateMixedErasureDriverCm.bank before cold) (cs := coins)
    ((hEraseSub.seq hInst).draw.seq hTailSub)
    (by simp only [PrivateMixedErasureDriverCm.block])
    rfl
    (by simp only [coins, List.nil_append])
  let work := PrivateMixedErasureDriverCm.bank before cold
  let carried := overlay tailLink (ReachedBandPrivateDriverCm.bank band work)
    (PrivateMixedErasureDriverCm.bank l.resident.erasure tailOut)
  have hLiveBand : ∀ i, before (erasureBand i) = band (.inl i) := sameBand
  have hLoaded := drawSub tailLink tailPort (fun _ => rfl) hErasureRan
    (m := ReachedBandPrivateDriverCm.bank band work) (wired band work hLiveBand)
  have hGoodBand : laterClear (peek (ReachedBandPrivateDriverCm.bank band work)) = true := by
    change (band bandFailure).head?.isNone = true
    rw [clear]; rfl
  have hBandRan' := Draw.Block.choose_yes (D := stop.draw) (cond := laterClear) hGoodBand hLoaded
  have on : laterClear (peek (ReachedNarrowCertificatesCm.place band mask requests wide firstMiss [] [] driver)) = true := by
    change (band bandFailure).head?.isNone = true
    rw [clear]; rfl
  have hCertLe : ReachedNarrowCertificatesCm.price (frames first).reverse (frames later).reverse ≤
      3 * D.firstCertsLen + 5 * D.laterCertsLen + 12 := by
    unfold ReachedNarrowCertificatesCm.price
    rw [List.length_reverse, List.length_reverse]
    have h1 := hFit.firstCertsLen; have h2 := hFit.laterCertsLen; omega
  have hErReplayLe : FieldConfigReplayCm.price l.resident.erasure ports ≤
      (3 * D.erasureMaxLen + 5) * ErasureSlotsHelper.count + 1 :=
    ErasureSlotsHelper.price_le l.resident.erasure D.erasureMaxLen hFit.erasureMaxLen
  have hTop0 := DriverTailHelper.exec_cast (Q := ReachedNarrowDriverCm.block (F := F) (f := f) big)
    (m2 := ReachedNarrowCertificatesCm.place band mask requests wide firstMiss [] [] driver) (cs := coins)
    (Draw.Block.choose_yes (D := ReachedBandPrivateDriverCm.block (F := F) (f := f) big)
      (cond := laterClear) on (collect.draw.seq hBandRan'))
    (by simp only [ReachedNarrowDriverCm.block, ReachedBandPrivateDriverCm.block])
    rfl
    (by simp only [List.nil_append])
  rw [ReachedNarrowDriverCm.block_fixed (F := F) (f := f) big] at hTop0
  refine ⟨carried, _, hTop0, ?_, hCov, ?_, ?_, ?_, hSafe⟩
  · have hErC := hFit.eraseCostLe
    unfold driverWorkCap
    dsimp only
    omega
  · exact (overlay_at tailLink (ReachedBandPrivateDriverCm.bank band work) _
      (i := .inr PrivateMixedDriverTailCm.tagAt) (j := tagAt) rfl).trans hTag
  · intro i
    exact (overlay_at tailLink (ReachedBandPrivateDriverCm.bank band work) _
      (i := .inr (PrivateMixedDriverTailCm.compactAt i)) (j := compactAt i) rfl).trans (hComp i)
  · rintro (i|i)
    · exact (overlay_at tailLink (ReachedBandPrivateDriverCm.bank band work) _
        (i := .inl (erasureBand i)) (j := .inl (.inl i)) rfl).trans (keptBand i)
    · exact overlay_off tailLink (ReachedBandPrivateDriverCm.bank band work) _ (aside i)

end BandDriverHelper

export BandDriverHelper (continued_bounded)

/-! ### Section 5. `Rate a` Theorem (`driverWorkCap_rate`) -/

open private program from CompletedPrivateQuotaGateCm
attribute [local irreducible] BitXCursor.Heap.mountOps

private theorem log2_rate_zero {X : ℕ → Type} {a : ℝ} {f : Cost X} (hf : Rate a f) :
    Rate 0 (fun N x => (f N x).log2) :=
  hf.size.mono (Eventually.of_forall fun N x => by
    by_cases h0 : f N x = 0
    · rw [h0]; decide
    · exact Nat.le_of_lt ((Nat.log2_lt h0).mpr (Nat.lt_size_self (f N x))))

theorem quotaGateCap_rate {X : ℕ → Type} {nSz qSz : Cost X}
    (hn : Rate 0 nSz) (hq : Rate 0 qSz) :
    Rate 0 (fun N x => quotaGateCap (nSz N x) (qSz N x)) := by
  let c (m : ℕ) := Rate.c (X := X) m
  let mLen := (BitXCursor.Heap.mountOps program).length
  have hY : Rate 0 (fun N x => 2 * qSz N x + 2) := ((c 2).left hq).add (c 2)
  have hSteps : Rate 0 (fun N x =>
      mLen + 9 * nSz N x + 11 * qSz N x + 15 + 12 + 8 + (93 * (38 * qSz N x + 50) + 6)) := by
    have h1 := ((c mLen).add ((c 9).left hn)).add ((c 11).left hq)
    have h2 := ((h1.add (c 15)).add (c 12)).add (c 8)
    have h3 := ((c 93).left (((c 38).left hq).add (c 50))).add (c 6)
    exact h2.add h3
  have hStart : Rate 0 (fun N x => 12 * (nSz N x + (2 * qSz N x + 2) + 1) ^ 2) :=
    (c 12).left (((hn.add hY).add (c 1)).pow 2)
  have hMaxH : Rate 0 (fun N x => nSz N x + (2 * qSz N x + 2) +
      (mLen + 9 * nSz N x + 11 * qSz N x + 15 + 12 + 8 + (93 * (38 * qSz N x + 50) + 6))) :=
    (hn.add hY).add hSteps
  have hPrice : Rate 0 (fun N x => 100 * ((nSz N x + (2 * qSz N x + 2) +
      (mLen + 9 * nSz N x + 11 * qSz N x + 15 + 12 + 8 + (93 * (38 * qSz N x + 50) + 6))) + 2) ^ 2) :=
    (c 100).left ((hMaxH.add (c 2)).pow 2)
  have hSeg : Rate 0 (fun N x => Arena.segmentCost (nSz N x) (2 * qSz N x + 2)
      (mLen + 9 * nSz N x + 11 * qSz N x + 15 + 12 + 8 + (93 * (38 * qSz N x + 50) + 6))) := by
    unfold Arena.segmentCost Boot.price Arena.work Arena.tick Arena.price
    exact (hStart.add (hSteps.right (hPrice.add (c 1)))).add (c 5)
  have hExt : Rate 0 (fun N x => Extract.price (nSz N x + (2 * qSz N x + 2) +
      (mLen + 9 * nSz N x + 11 * qSz N x + 15 + 12 + 8 + (93 * (38 * qSz N x + 50) + 6))) 0 1
      (mLen + 9 * nSz N x + 11 * qSz N x + 15 + 12 + 8 + (93 * (38 * qSz N x + 50) + 6))) := by
    unfold Extract.price Arena.price
    exact ((((c 0).add (c 1)).add (c 1)).left ((c 20).left hPrice)).add hSteps
  unfold quotaGateCap
  exact ((((c 2).left hY).add (c 1)).add (c 1)).add ((hSeg.add (c 1)).add hExt)

theorem sparseSolveCap_rate {X : ℕ → Type} (D : ∀ N, X N → DriverWorkBounds) (a b : ℝ)
    (hb : 0 ≤ b) (h2b : 2 * b ≤ a)
    (hOrig : Rate b (fun N x => (D N x).ledgers.origCount))
    (hRet : Rate b (fun N x => (D N x).ledgers.retCount))
    (hExpFrameW : Rate 0 (fun N x => (D N x).ledgers.expFrameW))
    (hQuota : Rate b (fun N x => (D N x).qQuota))
    (hSpCnt : Rate b (fun N x => (D N x).sparseCount))
    (hSpRows : Rate b (fun N x => (D N x).sparseRowsLen))
    (hEdges : Rate b (fun N x => (D N x).sparseEdges))
    (hCols : Rate b (fun N x => (D N x).sparseCols))
    (hSparseW : Rate 0 (fun N x => (D N x).sparseW))
    (hSurv : Rate a (fun N x => (D N x).surveyPrice))
    (hDim : Rate a (fun N x => (D N x).dimMountPrice)) :
    Rate a (fun N x => sparseSolveCap (D N x)) := by
  have ha : 0 ≤ a := by linarith
  have hba : b ≤ a := by linarith
  let c (m : ℕ) := Rate.c (X := X) m
  have hOrigSz : Rate 0 (fun N x => (D N x).ledgers.origCount.size) := hOrig.size
  have hQuotaSz : Rate 0 (fun N x => (D N x).qQuota.size) := hQuota.size
  have hSpCntSz : Rate 0 (fun N x => (D N x).sparseCount.size) := hSpCnt.size
  have hSpCntLog : Rate 0 (fun N x => (D N x).sparseCount.log2) := log2_rate_zero hSpCnt
  have hExpStream : Rate b (fun N x => (D N x).ledgers.retCount * ((D N x).ledgers.expFrameW + 1)) :=
    hRet.right (hExpFrameW.add (c 1))
  have hGate : Rate a (fun N x => 3 * (D N x).ledgers.origCount.size + 5 +
      quotaGateCap (D N x).ledgers.origCount.size (D N x).qQuota.size) :=
    ((((c 3).left hOrigSz).add (c 5)).add (quotaGateCap_rate hOrigSz hQuotaSz)).widen ha
  have hFrame : Rate a (fun N x => 4 * ((D N x).ledgers.retCount * ((D N x).ledgers.expFrameW + 1)) + 6) :=
    (((c 4).left hExpStream).add ((c 6).widen hb)).widen hba
  have hEdgeTerm : Rate a (fun N x => (D N x).sparseEdges * (7 * (D N x).sparseW + 11)) :=
    (hEdges.right (((c 7).left hSparseW).add (c 11))).widen hba
  have hMark : Rate a (fun N x => BitTape.PreHit.Main.Mark.ticks (D N x).sparseEdges
      (D N x).sparseRowsLen (D N x).sparseCols (D N x).sparseW (D N x).sparseCount.log2) :=
    (Wave3GCRTSparseClock.mark_rate hEdges hSpRows hCols hSparseW hSpCntLog).widen h2b
  have hInner : Rate a (fun N x => (D N x).surveyPrice + 1 + (D N x).dimMountPrice + 1 +
      ((D N x).sparseCount.size + 2 +
        ((D N x).sparseEdges * (7 * (D N x).sparseW + 11) + 4 +
          BitTape.PreHit.Main.Mark.ticks (D N x).sparseEdges (D N x).sparseRowsLen
            (D N x).sparseCols (D N x).sparseW (D N x).sparseCount.log2))) :=
    (((hSurv.add ((c 1).widen ha)).add hDim).add ((c 1).widen ha)).add
      (((hSpCntSz.widen ha).add ((c 2).widen ha)).add ((hEdgeTerm.add ((c 4).widen ha)).add hMark))
  unfold sparseSolveCap
  exact ((hGate.add ((c 1).widen ha)).add (((hFrame.add ((c 1).widen ha)).add hInner).add ((c 2).widen ha))).add
    ((c 5).widen ha)

theorem driverWorkCap_rate {X : ℕ → Type} (k : Cost X) (l : ∀ N, X N → Ledger N)
    (D : ∀ N, X N → DriverWorkBounds) (a b η : ℝ)
    (hb : 0 ≤ b) (hη : 0 ≤ η) (h2b : 2 * b ≤ a) (hb3η : b + 3 * η ≤ a) (h4η : 4 * η ≤ a)
    -- LedgersBounds rates
    (hOrig : Rate b (fun N x => (D N x).ledgers.origCount))
    (hRet : Rate b (fun N x => (D N x).ledgers.retCount))
    (hRawW : Rate 0 (fun N x => (D N x).ledgers.rawW))
    (hCtxW : Rate η (fun N x => (D N x).ledgers.ctxW))
    (hJobW : Rate 0 (fun N x => (D N x).ledgers.jobW))
    (hOutW : Rate 0 (fun N x => (D N x).ledgers.outW))
    (hOidW : Rate 0 (fun N x => (D N x).ledgers.oidW))
    (hSkelW : Rate 0 (fun N x => (D N x).ledgers.skelW))
    (hWideLen : Rate b (fun N x => (D N x).ledgers.wideLen))
    (hNarLen : Rate b (fun N x => (D N x).ledgers.narrowLen))
    (hWideCells : Rate b (fun N x => (D N x).ledgers.wideCells))
    (hNarCells : Rate b (fun N x => (D N x).ledgers.narrowCells))
    (hPeelLim : Rate 0 (fun N x => (D N x).ledgers.peelLimit))
    (hRepLen : Rate 0 (fun N x => (D N x).ledgers.reportLen))
    (hOutEnt : Rate 0 (fun N x => (D N x).ledgers.outEntries))
    (hAtomCap : Rate 0 (fun N x => (D N x).ledgers.atomCap))
    (hRatEnt : Rate 0 (fun N x => (D N x).ledgers.ratEntries))
    (hOrdCap : Rate 0 (fun N x => (D N x).ledgers.ordCap))
    (hAtomExp : Rate 0 (fun N x => (D N x).ledgers.atomExpCap))
    (hRatKey : Rate 0 (fun N x => (D N x).ledgers.ratKeyCap))
    (hRatExp : Rate 0 (fun N x => (D N x).ledgers.ratExpCap))
    (hBaseSz : Rate 0 (fun N x => (D N x).ledgers.baseSz))
    (hWideBaseSz : Rate 0 (fun N x => (D N x).ledgers.wideBaseSz))
    (hWideBase : Rate b (fun N x => (D N x).ledgers.wideBase))
    (hArcLen : Rate b (fun N x => (D N x).ledgers.arcLen))
    (hArcW : Rate 0 (fun N x => (D N x).ledgers.arcW))
    (hMixTreeW : Rate η (fun N x => (D N x).ledgers.mixedTreeW))
    (hMixCost : Rate η (fun N x => (D N x).ledgers.mixedCostMax))
    (hMixSteps : Rate η (fun N x => (D N x).ledgers.mixedStepsMax))
    (hMaxFlag : Rate 0 (fun N x => (D N x).ledgers.maxFlagLen))
    (hExpFrameW : Rate 0 (fun N x => (D N x).ledgers.expFrameW))
    -- Remaining DriverWorkBounds rates
    (hFirstCerts : Rate b (fun N x => (D N x).firstCertsLen))
    (hLaterCerts : Rate b (fun N x => (D N x).laterCertsLen))
    (hErase : Rate a (fun N x => (D N x).eraseCost))
    (hErMax : Rate b (fun N x => (D N x).erasureMaxLen))
    (hInMax : Rate b (fun N x => (D N x).inputMaxLen))
    (hQuota : Rate b (fun N x => (D N x).qQuota))
    (hSpCnt : Rate b (fun N x => (D N x).sparseCount))
    (hSpRows : Rate b (fun N x => (D N x).sparseRowsLen))
    (hEdges : Rate b (fun N x => (D N x).sparseEdges))
    (hCols : Rate b (fun N x => (D N x).sparseCols))
    (hSparseW : Rate 0 (fun N x => (D N x).sparseW))
    (hSurv : Rate a (fun N x => (D N x).surveyPrice))
    (hDim : Rate a (fun N x => (D N x).dimMountPrice))
    (hKSz : Rate 0 (fun N x => (k N x).size))
    (hColsR : Rate η (fun N x => (D N x).columns))
    (hfW : Rate η (fun N x => (D N x).fWidth))
    (hRatBud : Rate 0 (fun N x => (D N x).ratCaps.budget.size))
    (hRatW : Rate 0 (fun N x => (D N x).ratCaps.width))
    (hRatRowL : Rate 0 (fun N x => (D N x).ratCaps.rowLength))
    (hSignedLen : Rate b (fun N x => (l N x).signed.length))
    (hRatViewTot : Rate a (fun N x => ReachedSignedRationalArchiveCm.total (l N x).signed))
    (hRatViewLen : Rate b (fun N x => (ReachedSignedRationalArchiveCm.payload (l N x).signed).length))
    (hScratch : Rate 0 (fun N x => (D N x).scratchLen))
    (hScLim : Rate 0 (fun N x => (D N x).scalarLimit))
    (hRecCtx : Rate η (fun N x => (D N x).recipeCtxM))
    (hRecItem : Rate 0 (fun N x => (D N x).recipeItemM))
    (hSlots : Rate η (fun N x => (D N x).slotCount))
    (hResetRead : Rate 0 (fun N x => (D N x).resetReadMax))
    (hFieldIdSz : Rate 0 (fun N x => (D N x).fieldIdSzMax))
    (hFieldExecSum : Rate a (fun N x => (D N x).fieldExecSum))
    (hCrtBill : Rate a (fun N x => (D N x).crtBillCap))
    (hCrtStream : Rate a (fun N x => (D N x).crtStreamLen)) :
    Rate a (fun N x => driverWorkCap (k N x) (l N x) (D N x)) := by
  have ha : 0 ≤ a := by linarith
  have hba : b ≤ a := by linarith
  let c (m : ℕ) := Rate.c (X := X) m
  let bits := Rate.bits (X := X)
  have hLedgers := PrivateMixedLedgersCm.ledgersWorkCap_rate (fun N x => (D N x).ledgers) a b η
    hb hη h2b hb3η hOrig hRet hRawW hCtxW hJobW hOutW hOidW hSkelW hWideLen hNarLen
    hWideCells hNarCells hPeelLim hRepLen hOutEnt hAtomCap hRatEnt hOrdCap hAtomExp
    hRatKey hRatExp hBaseSz hWideBaseSz hWideBase hArcLen hArcW hMixTreeW hMixCost
    hMixSteps hMaxFlag hExpFrameW
  have hOrigSz : Rate 0 (fun N x => (D N x).ledgers.origCount.size) := hOrig.size
  have hQuotaSz : Rate 0 (fun N x => (D N x).qQuota.size) := hQuota.size
  have hExpStream : Rate b (fun N x => (D N x).ledgers.retCount * ((D N x).ledgers.expFrameW + 1)) :=
    hRet.right (hExpFrameW.add (c 1))
  have hCertCap : Rate a (fun N x => 3 * (D N x).firstCertsLen + 5 * (D N x).laterCertsLen + 12) :=
    ((((c 3).left hFirstCerts).add ((c 5).left hLaterCerts)).add ((c 12).widen hb)).widen hba
  have hErCap : Rate a (fun N x => (D N x).eraseCost +
      2 * (((3 * (D N x).erasureMaxLen + 5) * ErasureSlotsHelper.count) + 1) + 4) := by
    have hRep : Rate b (fun N x => (3 * (D N x).erasureMaxLen + 5) * ErasureSlotsHelper.count + 1) :=
      ((((c 3).left hErMax).add ((c 5).widen hb)).right (c _)).add ((c 1).widen hb)
    exact (hErase.add (((c 2).left hRep).widen hba)).add ((c 4).widen ha)
  have hLedCap : Rate a (fun N x => PrivateMixedLedgersCm.ledgersWorkCap (D N x).ledgers + 1 +
      (3 * (D N x).ledgers.origCount.size + 3 * ((D N x).ledgers.retCount * ((D N x).ledgers.expFrameW + 1)) + 9)) := by
    have hMir : Rate a (fun N x => 3 * (D N x).ledgers.origCount.size +
        3 * ((D N x).ledgers.retCount * ((D N x).ledgers.expFrameW + 1)) + 9) :=
      ((((c 3).left hOrigSz).widen ha).add (((c 3).left hExpStream).widen hba)).add ((c 9).widen ha)
    exact (hLedgers.add ((c 1).widen ha)).add hMir
  have hSpCap : Rate a (fun N x => sparseSolveCap (D N x)) :=
    sparseSolveCap_rate D a b hb h2b hOrig hRet hExpFrameW hQuota hSpCnt hSpRows hEdges hCols hSparseW hSurv hDim
  have hLiveMax : Rate a (fun N x => (D N x).inputMaxLen +
      PrivateMixedLedgersCm.ledgersWorkCap (D N x).ledgers + (D N x).qQuota.size + sparseSolveCap (D N x) + 50) :=
    ((((hInMax.widen hba).add hLedgers).add (hQuotaSz.widen ha)).add hSpCap).add ((c 50).widen ha)
  have hLiveEcho : Rate a (fun N x => 3 * (((3 * ((D N x).inputMaxLen +
      PrivateMixedLedgersCm.ledgersWorkCap (D N x).ledgers + (D N x).qQuota.size + sparseSolveCap (D N x) + 50) + 5) *
        LiveEchoSlotsHelper.count) + 1) + 2) :=
    ((c 3).left (((((c 3).left hLiveMax).add ((c 5).widen ha)).right (c _)).add ((c 1).widen ha))).add ((c 2).widen ha)
  have hRatCap : Rate a (fun N x => PrivateMixedRationalTailCm.rationalTailCap N (k N x)
      (D N x).columns (D N x).fWidth (D N x).sparseW (D N x).ratCaps (l N x).signed) :=
    PrivateMixedRationalTailCm.rationalTailCap_rate hKSz hColsR hfW hSparseW hRatBud hRatW hRatRowL
      hSignedLen hRatViewTot hRatViewLen hb3η
  have hScalarCap : Rate a (fun N x =>
      (4 * ((D N x).ledgers.retCount * ((D N x).scalarLimit + 1)) + 8 +
        Walk.price fast.code (fast.fee (D N x).scalarLimit) (D N x).ledgers.retCount) +
      (10 * ((D N x).ledgers.retCount * ((D N x).sparseW + 4)) +
        30 * ((D N x).ledgers.retCount * ((D N x).scalarLimit + 1)) +
        Pick.Fold.steps N (D N x).ledgers.retCount + 50 * (D N x).ledgers.retCount + 80)) := by
    have hRL : Rate b (fun N x => (D N x).ledgers.retCount * ((D N x).scalarLimit + 1)) :=
      hRet.right (hScLim.add (c 1))
    have hRW : Rate b (fun N x => (D N x).ledgers.retCount * ((D N x).sparseW + 4)) :=
      hRet.right (hSparseW.add (c 4))
    have hWSc : Rate b (fun N x => Walk.price fast.code (fast.fee (D N x).scalarLimit) (D N x).ledgers.retCount) :=
      Walk.price_rate fast.code (fast.fee_rate hScLim) hRet
    have hFold : Rate b (fun N x => Pick.Fold.steps N (D N x).ledgers.retCount) :=
      Pick.Fold.rate hRet
    have hPart1 : Rate b (fun N x => 4 * ((D N x).ledgers.retCount * ((D N x).scalarLimit + 1)) + 8 +
        Walk.price fast.code (fast.fee (D N x).scalarLimit) (D N x).ledgers.retCount) :=
      (((c 4).left hRL).add ((c 8).widen hb)).add hWSc
    have hPart2 : Rate b (fun N x => 10 * ((D N x).ledgers.retCount * ((D N x).sparseW + 4)) +
        30 * ((D N x).ledgers.retCount * ((D N x).scalarLimit + 1)) +
        Pick.Fold.steps N (D N x).ledgers.retCount + 50 * (D N x).ledgers.retCount + 80) :=
      (((((c 10).left hRW).add ((c 30).left hRL)).add hFold).add ((c 50).left hRet)).add ((c 80).widen hb)
    exact (hPart1.add hPart2).widen hba
  have hRecipeCap : Rate a (fun N x =>
      ResidentRecipeLiteralQueueCm.fee_fast (D N x).recipeCtxM (D N x).recipeItemM (D N x).slotCount + 1 +
      (((3 * ((D N x).inputMaxLen + PrivateMixedLedgersCm.ledgersWorkCap (D N x).ledgers + (D N x).qQuota.size + sparseSolveCap (D N x) + 50) + 5) *
        BootSlotsHelper.count) + 1) + 1 +
      ((D N x).slotCount * (2 * (130 * (D N x).resetReadMax + 10 * (D N x).fieldIdSzMax + 250) + 6) +
        2 * (D N x).fieldExecSum + 1)) := by
    have hLit := ResidentRecipeLiteralQueueCm.fee_fast_rate hRecCtx hRecItem hSlots h4η
    have hBoot : Rate a (fun N x => (3 * ((D N x).inputMaxLen +
        PrivateMixedLedgersCm.ledgersWorkCap (D N x).ledgers + (D N x).qQuota.size + sparseSolveCap (D N x) + 50) + 5) *
          BootSlotsHelper.count + 1) :=
      ((((c 3).left hLiveMax).add ((c 5).widen ha)).right (c _)).add ((c 1).widen ha)
    have hReset : Rate 0 (fun N x => 130 * (D N x).resetReadMax + 10 * (D N x).fieldIdSzMax + 250) :=
      (((c 130).left hResetRead).add ((c 10).left hFieldIdSz)).add (c 250)
    have hPerSlot : Rate 0 (fun N x => 2 * (130 * (D N x).resetReadMax + 10 * (D N x).fieldIdSzMax + 250) + 6) :=
      ((c 2).left hReset).add (c 6)
    have hSlotPart : Rate a (fun N x => (D N x).slotCount *
        (2 * (130 * (D N x).resetReadMax + 10 * (D N x).fieldIdSzMax + 250) + 6)) :=
      (hSlots.right hPerSlot).widen (by linarith)
    have hQueue : Rate a (fun N x => (D N x).slotCount *
        (2 * (130 * (D N x).resetReadMax + 10 * (D N x).fieldIdSzMax + 250) + 6) +
        2 * (D N x).fieldExecSum + 1) :=
      (hSlotPart.add ((c 2).left hFieldExecSum)).add ((c 1).widen ha)
    exact (((hLit.add ((c 1).widen ha)).add hBoot).add ((c 1).widen ha)).add hQueue
  have hCrtCap : Rate a (fun N x => 3 * (D N x).crtStreamLen + (D N x).crtBillCap +
      512 * (N.size + 1) ^ 3 + 15 * N.size + (D N x).scratchLen + 80) := by
    have hCub : Rate 0 (fun N (_ : X N) => 512 * (N.size + 1) ^ 3) :=
      (c 512).left ((bits.add (c 1)).pow 3)
    exact ((((((c 3).left hCrtStream).add hCrtBill).add (hCub.widen ha)).add
      (((c 15).left bits).widen ha)).add (hScratch.widen ha)).add ((c 80).widen ha)
  unfold driverWorkCap
  exact ((((((((hCertCap.add hErCap).add hLedCap).add hSpCap).add hLiveEcho).add
    hRatCap).add hScalarCap).add hRecipeCap).add hCrtCap).add ((c 200).widen ha)

end Wave3GConcreteGoldenDriverWorkCm

#print axioms Wave3GConcreteGoldenDriverWorkCm.continued_bounded
#print axioms Wave3GConcreteGoldenDriverWorkCm.quotaGateCap_rate
#print axioms Wave3GConcreteGoldenDriverWorkCm.driverWorkCap_rate
