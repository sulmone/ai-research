/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseFinalNeonTopSec4Cm
public import Batteries.Tactic.OpenPrivate
import all ReachedPublicBlockReaderCm
import all CofinalNarrowWideStageCm
public import NarrowWideDirectRecoveryCm
import all RetainedScalarViewCm
import all MainTerminalSurveyFormatCm
public import CofinalNativePrivateLandingCm
import all WideEnumeratedReachedPrefixCm
import all CofinalWinningPostNarrowCm
import all NarrowWideDirectRecoveryCm
import all CofinalMainSignedSchedulerCm
import all PrivateThenSetupCm
import all SignedViewPayloadCm
import all CofinalWinningDriverCm
import all MainPaidSignedLedgerCm
import all RelaxedTerminalReaderCm
import all GroupedAuxAfterMainCm
import all CofinalWideFirstMixedCm
import all Wave3GCRTTerminalParity
import all WideNarrowReceiptCm
import all CofinalFreshAuxCm
import all CofinalWideSetupCm
import all FreshAuxAfterMainCm
import all ExpandedRadixRecoveryCm
import all CofinalMainSignedContextCm
import all WideEnumeratedContextCodecCm
import all MainCofinalTailNoiseMountCm
import all CompletedChronologicalRecoveryCm
import all Wave3GConcreteGoldenExecInstCm_draft
import all LedgerBatchFeed
import all SharedSlotTapeCm
import all MainCofinalNoiseMountCm
import all ExactAuxJobCodecCm

@[expose] public section

/-! Section 5 of `TopHelperCm`:
1. `drawSub_exec_proj`, `drawBlock_exec_coins_unique`, and `wideRun_coins_unique`: coin-list
   determinism of `wideRun.Exec` across fibre members sharing identical `Direct` input ports.
2. `scratch_len_eventually_le`, `emitted_length_le_bound`, `observed_reconstructOriginal_eq_of_len_eq`,
   `identity_and_raw_width_le`, and `buildStage4ConcreteLedger_congr_original`.
3. `fibre_mainCert_and_origRow`: unified per-fibre constructor for `ConcreteMainOriginCert`,
   `hOrigRow` (peeling input bounds), `StockRecord`, and `MainWordIdealParity` above `Y`.
4. `buildFibreReplayAndMemberPackage`: per-fibre `ConcreteFibreReplayDataFixedSplit` +
   `FibreBillWitness` + `buildMemberOfAndAnchorEqFixedSplit` closure package. -/

noncomputable section
namespace Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5Cm

open Filter Real BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open TreeIO (tape width word)
open FairStoppedSuffix FairStoppedSuffix.Reader
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off injection_off)
open FixedCofinalParametersCm (Parameters privateQuery)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open ScheduledNativeClockCm (gen)
open CofinalScheduledWinsCm (coefficient)
open CofinalScheduleBudgetSplitCm (publicBudget)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open PrivateChronological (canonPair)
open RamifiedTranslation
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GCRTEndpointCertificate (Fibre)
open Wave3GRealizedCRTViewCm (selfFibre)
open CofinalIdealWinningFloorCm (Seeded)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalOversampleProductionObservedCm (source privateOut failed)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word Atom)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (OutcomeR Strong)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantDemandCm (Record frame)
open InitialMainSignedLedgerCm (ReachedRow)
open CorrectedRuntimeBandQueueCm (Job)
open LaterBandTargetLatchCm (missed latch)
open ReachedNarrowMultiRuleFramesCm (Multi)
open PrivateMixedDriverTailCm (Ledger Exit chosen drawBits)
open ReachedBandPrivateDriverCm (Bands compactAt bandFailure erasureBand)
open ReachedNarrowCRTPublicCm (Common)
open MainHybridRunCm (Ready Paid desk fuel)
open CofinalMainSignedMountCm (capPort savedPlanPort)
open CofinalMainResidentFeedCm (clearSourceD)
open CofinalWinningDriverCm (Tape finishPort receipt)
open CofinalWinningMixedCm (FieldTrace)
open CofinalMixedCoreLiveCm (Snapshot)
open NativeMixedLedger (Family FieldSlot slotID)
open PhysicalSignedPeelingCm (StampedAtom atomTree)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain nGrp MGrp nWide MWide auxCount auxGroups
   SetupScales SetupOpened)
open Wave3GConcreteAdmittedUnpackCm (ConcreteSetup)
open Wave3GConcreteGoldenStage1Cm (splitQuery stockAuxPlan)
open Wave3GConcreteGoldenStage1BridgeCm (Stage1BridgeData)
open Wave3GConcreteGoldenStage1LiteralCm (literalOutcomeTree)
open Wave3GConcreteGoldenStage2InstCm (Stage2PrepPost)
open Wave3GConcreteGoldenStage2ReadyCm
  (stage2FrameCap stage2_frameCap_ge_30 stage2_recFits_of_served
   lap_localFits_of_served compactIn_of_outPrelude_clearD
   preludeSetupBank initialSeedFirst)
open Wave3GConcreteGoldenStage24EventualCm (concreteMainOriginCert_of_stage12)
open Wave3GConcreteGoldenStage3InstCm
  (wideRates wideLower wideTop wideColumns
   PostStage2Stage3Inputs stage3_exec_from_mPrep
   afterNarrowRules afterNarrowRecipes stage3_fibre_invariance)
open Wave3GConcreteGoldenWideExecBridgeCm
  (mWideOfPrep mWideOfPrep_end mWideOfPrep_other widePickCap widePickCap_fits
   receiptOfWideItem batch_receiptOfWideItem_signed
   wideNarrowRoomCap wideNarrowRoomCap_fits wideDemandCap wideDemandCap_fits
   WideErasureConcreteResult buildWideErasureConcrete)
open Wave3GConcreteGoldenOddNarrowReachCm
  (BandReadOut NarrowAfterWideOut TwoPassOddNarrowData buildOddNarrowReach)
open Wave3GConcreteGoldenStage4InstCm
  (SetupProposalsMatched concreteFamilyOfOpened concreteRecipeSlots
   concreteMergedBook)
open Wave3GConcreteGoldenStage4ExecPackCm
  (ExactMemberStage4Inputs projectedPayload concreteBodyOfOpened concreteCaps
   concreteFamily_ready concreteSolverLimit)
open Wave3GConcreteGoldenExecInstCm
  (ConcreteMainOriginCert ConcreteWideItemsCert ConcreteNarrowMultiCert ReadyPeelFits
   concreteCountCall concretePeelLimit concretePeelLimit_fits concreteWindowsLimit_fits
   buildStage4ConcreteLedger)
open Wave3GConcreteGoldenFibreMemberCm
  (narrowScan2Store stage4TotalStagesWorkCap)
open Wave3GConcreteGoldenStage4ViewBridgeCm
  (postScan2MirroredStore stage3_postNarrow_preserves_stage1_ports
   buildPostScan2SnapshotAndTraces
   nStoreOfMix wideStoreOfMix oldBandOfMix maskStoreOfMix requestsStoreOfMix)
open Wave3GConcreteGoldenFibreCloseBridgeCm
  (stage1_seed_properties installedWrittenPorts signedTapePort resumeCopyWorkCap)
open Wave3GConcreteGoldenStage34InstCloseCm (RoomSubdivided)
open Wave3GConcreteGoldenMasterCloseCm
open Wave3GConcreteGoldenMasterCloseWorkCm
open Wave3GConcreteGoldenMasterCloseFinalBaseCm
open Wave3GConcreteGoldenMasterCloseFinalMid1Cm
open Wave3GConcreteGoldenMasterCloseFinalMid2Cm
open Wave3GConcreteGoldenMasterCloseFinalMidCm
open Wave3GConcreteGoldenMasterCloseFinalNeonSec12Cm
open Wave3GConcreteGoldenMasterCloseFinalNeonCm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopHelperCm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopSec3Cm
open Wave3GConcreteGoldenMasterCloseFinalNeonTopSec4Cm

open private follow terminal_read from ReachedPublicBlockReaderCm
open private recovery from CofinalNarrowWideStageCm
open NarrowWideDirectRecoveryCm (wide)
open private payload triples tail from RetainedScalarViewCm
open private frameFast from MainTerminalSurveyFormatCm
open CofinalNativePrivateLandingCm (searchStart)

open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 190000
set_option linter.style.haveILetI false

local instance : DecidableEq Tape := Classical.decEq _

/-! ### Section 5.1. `wideRun` Coin Uniqueness, `scratch` Length, `emitted` Bound, & Ledger Helpers -/

/-- Project any `(p.drawSub P).Exec` run down to `P.Exec` on `(p.get m, p.get s)` with the exact
same consumed coin list `xs` and work budget `n`. -/
theorem drawSub_exec_proj {I J : Type} (p : Link I J) [Fintype I] (P : Draw.Block I)
    {m s : Store J Cell} {xs : List Bool} {n : ℕ}
    (h : (p.drawSub P).Exec m s xs n) :
    P.Exec (p.get m) (p.get s) xs n := by
  have hProj := DrawChainCutCm.projected (p.extend P.Aux).ports h
  have hRead : ∀ x : Store J Cell,
      DrawChainCutCm.read (p.extend P.Aux).ports (BitTape.Block.fill (I ⊕ P.Aux) x) =
        BitTape.Block.fill P.Aux (p.get x) := by
    intro x; funext k
    rcases k with i | a
    · unfold DrawChainCutCm.read Link.ports Ports.slot Link.extend Link.get BitTape.Block.fill
      dsimp only
      cases p.toSlot i <;> rfl
    · unfold DrawChainCutCm.read Link.ports Ports.slot Link.extend BitTape.Block.fill
      rfl
  change Draw.Runs P.rule P.start
    (DrawChainCutCm.read (p.extend P.Aux).ports (BitTape.Block.fill (I ⊕ P.Aux) m))
    P.done
    (DrawChainCutCm.read (p.extend P.Aux).ports (BitTape.Block.fill (I ⊕ P.Aux) s)) xs n at hProj
  rwa [hRead m, hRead s] at hProj

/-- Two completed `B.Exec` runs from the same starting store `m` whose consumed coin lists
`c₁, c₂` are prefixes of a common list `coins` must consume the exact same coin prefix `c₁ = c₂`. -/
theorem drawBlock_exec_coins_unique {I : Type} (B : Draw.Block I)
    {m s₁ s₂ : Store I Cell} {c₁ c₂ left₁ left₂ coins : List Bool} {w₁ w₂ : ℕ}
    (h₁ : B.Exec m s₁ c₁ w₁) (h₂ : B.Exec m s₂ c₂ w₂)
    (hEq₁ : coins = c₁ ++ left₁) (hEq₂ : coins = c₂ ++ left₂) :
    c₁ = c₂ := by
  obtain ⟨u₁, _, run₁⟩ := follow B.rule B.done B.stopped h₁
  obtain ⟨u₂, _, run₂⟩ := follow B.rule B.done B.stopped h₂
  have e₁ := run₁ (max u₁ u₂ - u₁) left₁
  have e₂ := run₂ (max u₁ u₂ - u₂) left₂
  have ut₁ : u₁ + (max u₁ u₂ - u₁) = max u₁ u₂ := Nat.add_sub_of_le (le_max_left _ _)
  have ut₂ : u₂ + (max u₁ u₂ - u₂) = max u₁ u₂ := Nat.add_sub_of_le (le_max_right _ _)
  rw [ut₁, ← hEq₁, terminal_read] at e₁
  rw [ut₂, ← hEq₂, terminal_read] at e₂
  have hLeft : left₁ = left₂ := (Prod.mk.inj (Option.some.inj (e₁.symm.trans e₂))).2
  rw [hLeft] at hEq₁
  exact List.append_cancel_right (hEq₁.symm.trans hEq₂)

/-- If `mPrep₁` and `mPrep₂` agree on all `NarrowWideDirectRecoveryCm.Direct` ports, any two
`CofinalWinningPostNarrowCm.wideRun.Exec` runs drawing prefixes of the same `coins` list
consume identical coin lists `c₁ = c₂`. -/
theorem wideRun_coins_unique
    {mPrep₁ mWide₁ mPrep₂ mWide₂ : Store Tape Cell}
    {c₁ c₂ left₁ left₂ coins : List Bool} {w₁ w₂ : ℕ}
    (hSameStart : ∀ i : NarrowWideDirectRecoveryCm.Direct,
      mPrep₁ (finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))) =
        mPrep₂ (finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))))
    (h₁ : CofinalWinningPostNarrowCm.wideRun.Exec mPrep₁ mWide₁ c₁ w₁)
    (h₂ : CofinalWinningPostNarrowCm.wideRun.Exec mPrep₂ mWide₂ c₂ w₂)
    (hEq₁ : coins = c₁ ++ left₁) (hEq₂ : coins = c₂ ++ left₂) :
    c₁ = c₂ := by
  have p₁ := drawSub_exec_proj wide WideEnumeratedReachedPrefixCm.block
    (drawSub_exec_proj recovery _ (drawSub_exec_proj CofinalWinningDriverCm.finish _ h₁))
  have p₂ := drawSub_exec_proj wide WideEnumeratedReachedPrefixCm.block
    (drawSub_exec_proj recovery _ (drawSub_exec_proj CofinalWinningDriverCm.finish _ h₂))
  have hEqIn : wide.get (recovery.get (CofinalWinningDriverCm.finish.get mPrep₁)) =
      wide.get (recovery.get (CofinalWinningDriverCm.finish.get mPrep₂)) := by
    funext i; exact hSameStart i
  rw [hEqIn] at p₁
  exact drawBlock_exec_coins_unique WideEnumeratedReachedPrefixCm.block p₁ p₂ hEq₁ hEq₂

/-- Eventual `12 * N.size + 40` bound on the canonical `ReachedRecoverStageCm.Scratch` tape lengths. -/
theorem scratch_len_eventually_le (k : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (Compact.bin (ScheduledNativeClockCm.packedIndex k N)).length +
        (Compact.bin (ScheduledNativeClockCm.cutoff k N)).length +
        ([] : List Cell).length ≤ 12 * N.size + 40 := by
  have hCutR : Rate (X := fun _ => Unit) (BitYCutoffCm.coefficient (gen k) : ℝ)
      (fun N _ => ScheduledNativeClockCm.cutoff k N) :=
    RetimedMainFloorSharpRateCm.units_rate (BitYCutoffCm.coefficient_positive (gen k))
  filter_upwards [rate_eventually_lt_two_pow_size hCutR,
    InputDegreeScale.sizeTop.eventually_ge_atTop (k.size + 1)] with N hLt hSzGe
  have hCutSz : (ScheduledNativeClockCm.cutoff k N).size ≤ N.size := Nat.size_le.mpr (hLt ())
  have hPackSz : (ScheduledNativeClockCm.packedIndex k N).size ≤ 4 * N.size + 4 := by
    unfold ScheduledNativeClockCm.packedIndex
    rw [BitYBatch.size_pack]
    omega
  simp only [Compact.bin_len, List.length_nil]
  omega

/-- Unconditional upper bound `(RetainedScalarViewCm.emitted item).length ≤ M + 4 * item.N.size + 40`. -/
theorem emitted_length_le_bound (M : ℕ) (item : RetainedScalarViewCm.Item) :
    (RetainedScalarViewCm.emitted item).length ≤ M + 4 * item.N.size + 40 := by
  have hView : RetainedScalarViewCm.emitted item =
      .mark :: triples (bits (BitTape.low item.value item.N.size)) := by
    have hPlain : RetainedScalarViewCm.view item =
        ScaleRun.maskRow (BitTape.low item.value item.N.size) := by
      simp [RetainedScalarViewCm.view, Tickets.plain]
    change SignedViewPayloadCm.frame (RetainedScalarViewCm.view item) = _
    rw [hPlain]
    exact payload (BitTape.low item.value item.N.size)
  rw [hView]
  have hTrip : ∀ cs : List Cell, (triples cs).length = 3 * cs.length + 4 := by
    intro cs
    induction cs with
    | nil => rfl
    | cons _ tl ih =>
      unfold triples at ih ⊢
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at ih ⊢
      omega
  rw [List.length_cons, hTrip]
  have hDig : ∀ (d w : ℕ), (BitTape.digits item.value d w).length = w := by
    intro d w
    induction w generalizing d with
    | zero => rfl
    | succ w ih => simp [BitTape.digits, ih]
  have hBits : (bits (BitTape.low item.value item.N.size)).length = item.N.size := by
    simp [bits, BitTape.low, hDig]
  rw [hBits]
  omega

/-- `ReachedNarrowCRTMainTranscriptCm.observed (reconstructOriginal rows mainRecs)` depends only on
`rows.length`, so any two row lists of equal length produce identical `observed` transcripts! -/
theorem observed_reconstructOriginal_eq_of_len_eq {N : ℕ}
    (rows₁ rows₂ : List (Row N)) (mainRecs : List (Record N))
    (hLen : rows₁.length = rows₂.length) :
    ReachedNarrowCRTMainTranscriptCm.observed (reconstructOriginal rows₁ mainRecs) =
      ReachedNarrowCRTMainTranscriptCm.observed (reconstructOriginal rows₂ mainRecs) := by
  unfold ReachedNarrowCRTMainTranscriptCm.observed reconstructOriginal
  induction mainRecs with
  | nil => rfl
  | cons rec tl ih =>
    simp only [List.filterMap_cons]
    by_cases hLt : rec.1 < rows₁.length
    · have hLt2 : rec.1 < rows₂.length := hLen ▸ hLt
      simp only [List.getElem?_eq_getElem hLt, List.getElem?_eq_getElem hLt2,
        Option.map_some, List.map_cons]
      exact congrArg (rec :: ·) ih
    · have hGe1 : rows₁.length ≤ rec.1 := Nat.le_of_not_lt hLt
      have hGe2 : rows₂.length ≤ rec.1 := hLen ▸ hGe1
      simp only [List.getElem?_eq_none hGe1, List.getElem?_eq_none hGe2, Option.map_none]
      exact ih

theorem reconstructOriginal_len_le {N : ℕ} (rows : List (Row N)) (mainRecs : List (Record N)) :
    (reconstructOriginal rows mainRecs).length ≤ mainRecs.length :=
  List.length_filterMap_le _ _

theorem identity_and_raw_width_le {N : ℕ} (lo hi M : ℕ) (r : ReachedRow N)
    (hOut : width (r.output 0 lo hi) ≤ M) :
    width (RetainedMainSignedJobCm.identity r) ≤ M := by
  unfold RetainedMainSignedJobCm.identity at *
  unfold InitialMainSignedLedgerCm.ReachedRow.output InitialMainSignedRowCm.output
    PrivateDescendantTagsCm.output CappedPrivateDescendantSlotCm.output at hOut
  simp only [TreeIO.pair_width] at hOut ⊢
  omega

theorem buildStage4ConcreteLedger_congr_original
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (big : 1 < u * v)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (body : T) (columns countCall : ℕ)
    (ready : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns)
    (hCost : concreteCountCall setupOut.groupedPool.aTailGrp.length columns ≤ countCall)
    (erasure : Store WideQualifiedMaskCm.Port Cell)
    (wideItems : List (WideReachedQueueArchiveCm.Item (u * v)))
    (ms : List Multi)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (aux ctx : T) (lo hi rowCount : ℕ) (report : List Bool) (mask : List Bool)
    (hLatch : erasure WidePeelFromErasureCm.latchSource = latch (missed report))
    (hActualMask : erasure WideQualifiedMaskCm.maskPort = bits mask)
    {orig₁ orig₂ : List (ReachedRow (u * v))} {pl₁ pl₂ : ℕ}
    (hOrigEq : orig₁ = orig₂) (hPlEq : pl₁ = pl₂)
    (hShape₁ : orig₁.length = mask.length) (hShape₂ : orig₂.length = mask.length)
    (hPF₁ : ∀ r ∈ DescendantExpandedSparseCm.selected orig₁ mask, ∀ row, r.sparse 0 = some row →
      ReadyPeelFits pl₁ (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
        ReachedNarrowMultiRuleFramesCm.rules rowCount ms) row)
    (hPF₂ : ∀ r ∈ DescendantExpandedSparseCm.selected orig₂ mask, ∀ row, r.sparse 0 = some row →
      ReadyPeelFits pl₂ (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
        ReachedNarrowMultiRuleFramesCm.rules rowCount ms) row)
    (mc₁ : ConcreteMainOriginCert setupOut rowCount orig₁ mask)
    (mc₂ : ConcreteMainOriginCert setupOut rowCount orig₂ mask)
    (wc₁ : ConcreteWideItemsCert setupOut rowCount wideItems)
    (wc₂ : ConcreteWideItemsCert setupOut rowCount wideItems)
    (nc₁ : ConcreteNarrowMultiCert setupOut rowCount ms pastItems frontItems)
    (nc₂ : ConcreteNarrowMultiCert setupOut rowCount ms pastItems frontItems) :
    buildStage4ConcreteLedger big setupOut body columns countCall ready hCost erasure
      wideItems ms pastItems frontItems aux ctx lo hi rowCount pl₁ report orig₁ mask
      hLatch hShape₁ hActualMask hPF₁ mc₁ wc₁ nc₁ =
    buildStage4ConcreteLedger big setupOut body columns countCall ready hCost erasure
      wideItems ms pastItems frontItems aux ctx lo hi rowCount pl₂ report orig₂ mask
      hLatch hShape₂ hActualMask hPF₂ mc₂ wc₂ nc₂ := by
  subst hOrigEq; subst hPlEq; rfl

/-! ### Section 5.2. Unified Per-Fibre Main Origin Certificate & Row-Evidence Builder -/

private theorem factor_exp_le_size_of_value {N : ℕ} (row : Row N)
    (hFit : row.original.endpoint.a ≤ N) :
    ∀ pe ∈ row.factors, pe.2 ≤ N.size := by
  have hValPos : ∀ fs : SmallPart.Factors, (∀ q ∈ fs, q.1.Prime) → 0 < SmallPart.value fs := by
    intro fs
    induction fs with
    | nil => intros; decide
    | cons q tl ih =>
      intro hP
      simp only [SmallPart.value]
      exact Nat.mul_pos (Nat.pow_pos (hP q List.mem_cons_self).pos)
        (ih fun r hr => hP r (List.mem_cons_of_mem _ hr))
  have hMemLe : ∀ (fs : SmallPart.Factors), (∀ q ∈ fs, q.1.Prime) →
      ∀ pe ∈ fs, pe.1 ^ pe.2 ≤ SmallPart.value fs := by
    intro fs
    induction fs with
    | nil => intro _ _ h; cases h
    | cons q tl ih =>
      intro hP pe hpe
      simp only [SmallPart.value]
      rcases List.mem_cons.mp hpe with rfl | htl
      · exact Nat.le_mul_of_pos_right _ (hValPos tl fun r hr => hP r (List.mem_cons_of_mem _ hr))
      · exact (ih (fun r hr => hP r (List.mem_cons_of_mem _ hr)) pe htl).trans
          (Nat.le_mul_of_pos_left _ (Nat.pow_pos (hP q List.mem_cons_self).pos))
  intro pe hpe
  have hPr : pe.1.Prime := (row.legal pe hpe).1
  have h2Pow : 2 ^ pe.2 ≤ pe.1 ^ pe.2 := Nat.pow_le_pow_left hPr.two_le pe.2
  have hPowVal : pe.1 ^ pe.2 ≤ N :=
    ((hMemLe row.factors (fun q hq => (row.legal q hq).1) pe hpe).trans_eq row.norm).trans hFit
  have hLt : 2 ^ pe.2 < 2 ^ N.size := lt_of_le_of_lt (h2Pow.trans hPowVal) (Nat.lt_size_self N)
  exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hLt).le

private theorem primes_records_mem_factors {N : ℕ} (src : BitDirectPrivateSlots.Trial N) :
    ∀ (fs : SmallPart.Factors) (w t : List Bool) (rs : PrivateWordProduct.Records),
      BitDirectPrivateSlots.primes src fs w = some (.row rs, t) →
      ∀ line ∈ rs, line.1 ∈ fs := by
  intro fs
  induction fs with
  | nil =>
    intro w t rs hP line hL
    simp only [BitDirectPrivateSlots.primes, Option.some.injEq, Prod.mk.injEq, Outcome.row.injEq] at hP
    rw [← hP.1] at hL; cases hL
  | cons pe rest ih =>
    intro w t rs hP line hL
    unfold BitDirectPrivateSlots.primes at hP
    cases h1 : src pe.1 w with
    | none => rw [h1] at hP; cases hP
    | some p1 =>
      rw [h1] at hP
      cases hO1 : p1.1 with
      | failed => simp [hO1] at hP
      | factor _ _ => simp [hO1] at hP
      | row wd =>
        simp only [hO1, Option.bind_some] at hP
        cases h2 : BitDirectPrivateSlots.primes src rest p1.2 with
        | none => rw [h2] at hP; cases hP
        | some p2 =>
          rw [h2] at hP
          cases hO2 : p2.1 with
          | failed => simp [hO2, PrivateFactorSearchLoop.consReturned] at hP
          | factor _ _ => simp [hO2, PrivateFactorSearchLoop.consReturned] at hP
          | row rs2 =>
            simp only [hO2, Option.map_some, Option.some.injEq, Prod.mk.injEq,
              PrivateFactorSearchLoop.consReturned, Outcome.row.injEq] at hP
            rw [← hP.1] at hL
            rcases List.mem_cons.mp hL with rfl | htl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih p1.2 p2.2 rs2 (by rw [h2, ← hO2]) line htl)

/-- Unified per-fibre Stage-2 Main certificate & row-evidence builder: constructs
`ConcreteMainOriginCert` together with `hOrigRow` (for `hPeelBands_of_concrete`), `StockRecord`,
and `MainWordIdealParity` above `units (B column) (u * v)` on `reconstructOriginal rowsT0 mainRecs0`! -/
theorem fibre_mainCert_and_origRow
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k S U W top : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : History) (afterA : List Bool)
    (setupOut : SetupOpened rh grh column x hA afterA)
    {wFirst wGrouped wPrelude wFeed : ℕ}
    (st1 : Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    {cost : ℕ → ℕ → ℕ}
    (readyRun : Ready st1.cPlan st1.aKey S U W)
    (paidRun : Paid st1.cPlan st1.aKey S U W cost top)
    (inputFits : st1.qSplit.N.size + 1 ≤ W)
    (outputFits : BitTape.Private.Source.output st1.qSplit.N (desk st1.qSplit.N U) (fuel st1.qSplit.N) ≤ W)
    (hGeo : MainHybridReturnedNormCm.Geometry st1.cPlan st1.aKey)
    (hFloorCut : RetimedMainFloorOverrideCm.rational st1.qSplit.N ≤
      FifthOwnRationalPopulation.rationalCutoff st1.qSplit.N)
    (hTopV : ∀ p, (st1.cPlan.first st1.aKey p).s.V ≤ LateUniformProbeFamily.width st1.qSplit.N)
    (hLaterV : ∀ h j q (sZ : ZMod q),
      (st1.cPlan.later st1.aKey q sZ h j).s.V ≤ LateUniformProbeFamily.width st1.qSplit.N)
    (hFloorV : RetimedMainFloorOverrideCm.search st1.qSplit.N st1.cPlan.floor ≤
      LateUniformProbeFamily.width st1.qSplit.N)
    (hSame :
      (setupOut.main.PMain none).Q = (st1.hqN ▸ st1.aKey).s.Q ∧
      (setupOut.main.PMain none).r = (st1.hqN ▸ st1.aKey).s.r ∧
      (st1.hqN ▸ st1.aKey).s.n + 2 = nMain (u * v) + 2 ∧
      HEq (BitYSetup.Field.Guard.F (st1.hqN ▸ st1.aKey).s) (setupOut.main.PMain none).form)
    (hRoughCut : ∀ pr : ℕ, pr.Prime →
      pr ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) → ¬ pr ∣ u * v)
    (hRLeN : st1.aKey.s.r ≤ u * v)
    (lo hi M minRows rowCount : ℕ)
    (rowsT : List (Row st1.qSplit.N))
    (numberedA : List (Record st1.qSplit.N))
    (receipts : List T) (afterWideProbe tailMain : List Bool)
    (hRowCnt : rowCount = rowsT.length)
    (hFitT : ∀ row ∈ rowsT, row.original.endpoint.a ≤ st1.qSplit.N)
    (hFrameW : ∀ r ∈ numberedA, width (HistoryDemandSurveyCm.mainFrame lo hi r) ≤ M)
    (hPrintedA : receipts = numberedA.map (frame lo hi))
    (hT : History)
    (hSavedT : (st1.outPreludeOf hT) (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream
        (rowsT.map fun row => FullPrivateParityCm.augmented row.retained)).reverse)
    (hReadT : (MainJoinedSignedDriverCm.readRows st1.cPlan st1.aKey lo hi 0 rowsT).read afterWideProbe =
      some (receipts, tailMain))
    (mask : List Bool) :
    let rowsT0 : List (Row (u * v)) := st1.hqN ▸ rowsT
    let numberedA0 : List (Record (u * v)) := st1.hqN ▸ numberedA
    let mainRecs0 := (((numberedA0.zip (MainOutcomeBitsCm.flags numberedA0)).filter Prod.snd).take
      (2 * minRows)).map Prod.fst
    let origT := reconstructOriginal rowsT0 mainRecs0
    Nonempty (ConcreteMainOriginCert setupOut rowCount origT mask) ∧
    (∀ raw ∈ DescendantExpandedSparseCm.selected origT mask,
      raw.index < rowCount ∧
      ∀ row, raw.sparse 0 = some row →
        ∃ recs, raw.answer = .row recs ∧
          row = InitialMainSignedRowCm.signedRow 0 raw.index recs ∧
          width (BitTape.Private.Log.recordsTree recs) ≤ M ∧
          (∀ line ∈ recs, line.1.2 ≤ (u * v).size ∧
            ∀ a ∈ line.2, ∀ pe ∈ a.rational,
              pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
                pe.2 ≤ 3 * (u * v).size)) ∧
    (∀ r ∈ origT,
      CofinalMainStockReceiptCm.StockRecord (FifthOwnRationalPopulation.rationalCutoff (u * v)) r.answer) ∧
    (∀ r ∈ DescendantExpandedSparseCm.selected origT mask,
      ∀ data, r.answer = .row data →
        ∀ (p : ℕ) (sZ : ZMod p), p.Prime → LatePrivateCutoffs.units (B column) (u * v) < p →
          ¬ (p : ℤ) ∣ (st1.hqN ▸ st1.aKey).bad →
          ∀ rec ∈ data, MainWordIdealParity.word rec.2 p sZ = 0) := by
  have hQPos : 0 < st1.qSplit.N := st1.hqN ▸ pos
  obtain ⟨compT, _, numT, hCRows, hCIdx, hCRecs, hCPrint, _, _, hCPaid, _, _⟩ :=
    CofinalPaidMainMountCm.from_rows st1.mounted readyRun paidRun inputFits outputFits
      hQPos (clearSourceD (st1.outPreludeOf hT)) lo hi [] hFitT
      ((CofinalMainResidentFeedCm.clearSourceD_other (st1.outPreludeOf hT) (by nofun)).trans hSavedT)
      hReadT
  have hNumEq : numberedA = numT :=
    (List.map_injective_iff.mpr (frame_inj lo hi)) (hPrintedA.symm.trans hCPrint)
  subst numT
  -- Generalize across `st1.hqN : st1.qSplit.N = u * v` cleanly
  have hBody : ∀ (N' : ℕ) (hN : N' = u * v)
      (cPlan : RetimedMainCallbackCm.Plan N')
      (aKey : BitTape.Private.Entry.Setting k N')
      (geom : MainHybridParityCm.Geometry aKey)
      (hPlanEq : (hN ▸ cPlan) = MainRetimedMarkedReserveCm.plan (u * v) (B column))
      (hFloorCut' : RetimedMainFloorOverrideCm.rational N' ≤ FifthOwnRationalPopulation.rationalCutoff N')
      (hRLe : aKey.s.r ≤ u * v)
      (rT : List (Row N')) (nA : List (Record N')) (cT : List (ReachedRow N'))
      (hRC : rowCount = rT.length)
      (hFT : ∀ row ∈ rT, row.original.endpoint.a ≤ N')
      (hFW : ∀ r ∈ nA, width (HistoryDemandSurveyCm.mainFrame lo hi r) ≤ M)
      (hPA : receipts = nA.map (frame lo hi))
      (hM1 : cT.map ReachedRow.row = rT)
      (hM2 : cT.map ReachedRow.index = List.range' 0 rT.length)
      (hM3 : cT.map (ReachedRow.receipt lo hi) = receipts)
      (hMPaid : ∀ r ∈ cT, MainPaidSignedLedgerCm.PaidRow 0 MainSettledSettingCm.coordinates
        aKey.key lo hi aKey.s.Q aKey.s.r 20 W
        (top + MainResidentFloorWorkCm.fixed W (fuel N'))
        (MainHybridReaderCm.source cPlan aKey) r)
      (mcPicked : ConcreteMainOriginCert setupOut rowCount
        (((((hN ▸ cT : List (ReachedRow (u * v))).zip
          (MainOutcomeBitsCm.flags (hN ▸ nA : List (Record (u * v))))).filter Prod.snd).take
          (2 * minRows)).map Prod.fst) mask),
      let rT0 : List (Row (u * v)) := hN ▸ rT
      let nA0 : List (Record (u * v)) := hN ▸ nA
      let mR0 := (((nA0.zip (MainOutcomeBitsCm.flags nA0)).filter Prod.snd).take
        (2 * minRows)).map Prod.fst
      let origT := reconstructOriginal rT0 mR0
      Nonempty (ConcreteMainOriginCert setupOut rowCount origT mask) ∧
      (∀ raw ∈ DescendantExpandedSparseCm.selected origT mask,
        raw.index < rowCount ∧
        ∀ row, raw.sparse 0 = some row →
          ∃ recs, raw.answer = .row recs ∧
            row = InitialMainSignedRowCm.signedRow 0 raw.index recs ∧
            width (BitTape.Private.Log.recordsTree recs) ≤ M ∧
            (∀ line ∈ recs, line.1.2 ≤ (u * v).size ∧
              ∀ a ∈ line.2, ∀ pe ∈ a.rational,
                pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
                  pe.2 ≤ 3 * (u * v).size)) ∧
      (∀ r ∈ origT,
        CofinalMainStockReceiptCm.StockRecord (FifthOwnRationalPopulation.rationalCutoff (u * v)) r.answer) ∧
      (∀ r ∈ DescendantExpandedSparseCm.selected origT mask,
        ∀ data, r.answer = .row data →
          ∀ (p : ℕ) (sZ : ZMod p), p.Prime → LatePrivateCutoffs.units (B column) (u * v) < p →
            ¬ (p : ℤ) ∣ (hN ▸ aKey).bad →
            ∀ rec ∈ data, MainWordIdealParity.word rec.2 p sZ = 0) := by
    intro N' hN cPlan aKey geom hPlanEq hFloorCut' hRLe rT nA cT hRC hFT hFW hPA hM1 hM2 hM3 hMPaid mcPicked
    subst hN
    dsimp only at hPlanEq mcPicked ⊢
    have hRecEq := reconstructOriginal_eq_picked_zeroWork lo hi minRows rT cT nA
      hM1 hM2 (hM3.trans hPA)
    let certT : ConcreteMainOriginCert setupOut rowCount
        (reconstructOriginal rT
          ((((nA.zip (MainOutcomeBitsCm.flags nA)).filter Prod.snd).take (2 * minRows)).map Prod.fst))
        mask :=
      hRecEq.symm ▸ concreteMainOriginCert_map_zeroWorkRow mcPicked
    have hFloorEq : cPlan.floor = B column := by
      rw [hPlanEq]; rfl
    have hZeroMem : ∀ r ∈ reconstructOriginal rT
        ((((nA.zip (MainOutcomeBitsCm.flags nA)).filter Prod.snd).take (2 * minRows)).map Prod.fst),
        ∃ r0 ∈ cT, r = zeroWorkRow r0 := by
      intro r hr
      rw [hRecEq] at hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
      exact ⟨r0, (Wave3GConcreteTrimmedAlignmentCm.trimmed_sublist cT
        (MainOutcomeBitsCm.flags nA) (2 * minRows)).subset hr0, rfl⟩
    refine ⟨⟨certT⟩, ?_, ?_, ?_⟩
    · intro raw hrSel
      have hIdxLt := certT.indexLt raw hrSel
      refine ⟨hIdxLt, fun row hSp => ?_⟩
      have hRec := certT.receiptOf raw hrSel
      have hSpEq : raw.sparse 0 = some (InitialMainSignedRowCm.signedRow 0 raw.index hRec.records) := by
        simp [ReachedRow.sparse, hRec.saved]
      have hRowEq : row = InitialMainSignedRowCm.signedRow 0 raw.index hRec.records :=
        Option.some.inj (hSp.symm.trans hSpEq)
      obtain ⟨r0, hr0Mem, hRawZ⟩ := hZeroMem raw (Wave3GConcreteGoldenStage4ExecPackCm.selected_mem hrSel)
      have hPaidR0 := hMPaid r0 hr0Mem
      have hRowMem : raw.row ∈ rT := by
        rw [← hM1, hRawZ]
        change r0.row ∈ cT.map ReachedRow.row
        exact List.mem_map_of_mem hr0Mem
      have hRecW : width (BitTape.Private.Log.recordsTree hRec.records) ≤ M := by
        have hNumMem : (raw.index, raw.answer) ∈ nA := by
          have h1 : frame lo hi (raw.index, raw.answer) ∈ nA.map (frame lo hi) := by
            rw [← hPA, ← hM3, hRawZ]
            exact List.mem_map.mpr ⟨r0, hr0Mem, rfl⟩
          obtain ⟨rec', hRecMem, hFEq⟩ := List.mem_map.mp h1
          exact frame_inj lo hi hFEq ▸ hRecMem
        have hFW0 := hFW (raw.index, raw.answer) hNumMem
        rw [hRec.saved] at hFW0
        unfold HistoryDemandSurveyCm.mainFrame CappedPrivateDescendantDemandCm.frame
          PrivateDescendantTagsCm.output CappedPrivateDescendantSlotCm.output
          BitTape.Private.FactorScan.tree at hFW0
        simp only [TreeIO.pair_width] at hFW0
        omega
      obtain ⟨ans, cs, tl, hPrimes0, _, hAnsEq0, _⟩ := hPaidR0
      have hPrimes : BitDirectPrivateSlots.primes (MainHybridReaderCm.source cPlan aKey)
          raw.row.factors cs = some (ans, tl) := by
        rw [hRawZ]; exact hPrimes0
      have hAnsEq : raw.answer = CappedPrivateDescendantSlotCm.result aKey.s.Q aKey.s.r raw.row ans := by
        rw [hRawZ]; exact hAnsEq0
      have hAnsRow : ans = .row hRec.records := by
        have hSaved := hRec.saved
        rw [hAnsEq] at hSaved
        cases ans with
        | failed => cases hSaved
        | factor _ _ => cases hSaved
        | row rs =>
          dsimp only [CappedPrivateDescendantSlotCm.result] at hSaved
          split_ifs at hSaved with hAcc
          · exact congrArg Outcome.row (Outcome.row.inj hSaved)
      subst hAnsRow
      refine ⟨hRec.records, hRec.saved, hRowEq, hRecW, fun line hline => ?_⟩
      have hFacMem := primes_records_mem_factors (MainHybridReaderCm.source cPlan aKey)
        raw.row.factors cs tl hRec.records hPrimes line hline
      have hLineExp : line.1.2 ≤ (u * v).size :=
        factor_exp_le_size_of_value raw.row (hFT raw.row hRowMem) line.1 hFacMem
      refine ⟨hLineExp, fun a ha pe hpe => ?_⟩
      obtain ⟨_, hBox, hRatP⟩ := certT.atomCert raw hrSel hRec.records hRec.saved line hline a ha
      have hEachSrc : ∀ (fs : SmallPart.Factors) (w0 t0 : List Bool) (rs0 : PrivateWordProduct.Records),
          BitDirectPrivateSlots.primes (MainHybridReaderCm.source cPlan aKey) fs w0 = some (.row rs0, t0) →
          ∀ ln ∈ rs0, ∃ c1 t1, MainHybridReaderCm.source cPlan aKey ln.1.1 c1 = some (.row ln.2, t1) := by
        intro fs
        induction fs with
        | nil =>
          intro w0 t0 rs0 hP ln hLn
          simp only [BitDirectPrivateSlots.primes, Option.some.injEq, Prod.mk.injEq, Outcome.row.injEq] at hP
          rw [← hP.1] at hLn; cases hLn
        | cons q0 rest ih =>
          intro w0 t0 rs0 hP ln hLn
          unfold BitDirectPrivateSlots.primes at hP
          cases h1 : MainHybridReaderCm.source cPlan aKey q0.1 w0 with
          | none => rw [h1] at hP; cases hP
          | some p1 =>
            rw [h1] at hP
            cases hO1 : p1.1 with
            | failed => simp [hO1] at hP
            | factor _ _ => simp [hO1] at hP
            | row wd =>
              simp only [hO1, Option.bind_some] at hP
              cases h2 : BitDirectPrivateSlots.primes (MainHybridReaderCm.source cPlan aKey) rest p1.2 with
              | none => rw [h2] at hP; cases hP
              | some p2 =>
                rw [h2] at hP
                cases hO2 : p2.1 with
                | failed => simp [hO2, PrivateFactorSearchLoop.consReturned] at hP
                | factor _ _ => simp [hO2, PrivateFactorSearchLoop.consReturned] at hP
                | row rs2 =>
                  simp only [hO2, Option.map_some, Option.some.injEq, Prod.mk.injEq,
                    PrivateFactorSearchLoop.consReturned, Outcome.row.injEq] at hP
                  rw [← hP.1] at hLn
                  rcases List.mem_cons.mp hLn with rfl | htl
                  · exact ⟨w0, p1.2, by rw [h1, ← hO1]⟩
                  · exact ih p1.2 p2.2 rs2 (by rw [h2, ← hO2]) ln htl
      obtain ⟨c1, t1, hHitLine⟩ := hEachSrc raw.row.factors cs tl hRec.records hPrimes line hline
      have hPeExp0 := (main_source_rat_exp_le cPlan aKey geom hHitLine a ha pe hpe).2.2
      have hValSz : (aKey.s.r * a.point.2).size ≤ 3 * (u * v).size := by
        have hMul : aKey.s.r * a.point.2 ≤ (u * v) * 2 ^ (2 * (u * v).size) :=
          Nat.mul_le_mul hRLe hBox.2
        have hSub : u * v < 2 ^ (u * v).size := Nat.lt_size_self (u * v)
        have hLt : (u * v) * 2 ^ (2 * (u * v).size) < 2 ^ (3 * (u * v).size) := by
          rw [show 3 * (u * v).size = (u * v).size + 2 * (u * v).size by omega, Nat.pow_add]
          exact Nat.mul_lt_mul_of_pos_right hSub (Nat.pow_pos (by decide))
        exact (Nat.size_le_size hMul).trans (Nat.size_le.mpr hLt)
      exact ⟨(hRatP pe hpe).1, (hRatP pe hpe).2, hPeExp0.trans hValSz⟩
    · intro r hr
      obtain ⟨r0, hr0, rfl⟩ := hZeroMem r hr
      exact (paidRow_stock_and_parity geom hFloorCut' (hMPaid r0 hr0)).1
    · intro r hrSel data hData p sZ hp hAbv hNotDiv rec hRec
      obtain ⟨r0, hr0, hRZ⟩ := hZeroMem r (Wave3GConcreteGoldenStage4ExecPackCm.selected_mem hrSel)
      have hData0 : r0.answer = .row data := by rw [hRZ] at hData; exact hData
      exact ((paidRow_stock_and_parity geom hFloorCut' (hMPaid r0 hr0)).2 data hData0).1
        p sZ hp (hFloorEq ▸ hAbv) hNotDiv rec hRec
  -- Build `mcPicked` via `concreteMainOriginCert_of_stage12` after transporting `compT`, `numberedA` along `st1.hqN`!
  have hTransport : ∀ {N' : ℕ} (hN : N' = u * v)
      (cPlan : RetimedMainCallbackCm.Plan N')
      (aKey : BitTape.Private.Entry.Setting k N')
      (cT : List (ReachedRow N')) (nA : List (Record N')) (rT : List (Row N')),
      rowCount = rT.length →
      cT.map ReachedRow.index = List.range' 0 rT.length →
      cT.map (ReachedRow.receipt lo hi) = nA.map (frame lo hi) →
      (∀ r ∈ cT, MainPaidSignedLedgerCm.PaidRow 0 MainSettledSettingCm.coordinates
        aKey.key lo hi aKey.s.Q aKey.s.r 20 W
        (top + MainResidentFloorWorkCm.fixed W (fuel N'))
        (MainHybridReaderCm.source cPlan aKey) r) →
      (hN ▸ cT : List (ReachedRow (u * v))).map ReachedRow.index = List.range' 0 rowCount ∧
      (hN ▸ cT : List (ReachedRow (u * v))).map (ReachedRow.receipt lo hi) =
        (hN ▸ nA : List (Record (u * v))).map (frame lo hi) ∧
      (∀ r ∈ (hN ▸ cT : List (ReachedRow (u * v))),
        MainPaidSignedLedgerCm.PaidRow 0 MainSettledSettingCm.coordinates
          (hN ▸ aKey).key lo hi (hN ▸ aKey).s.Q (hN ▸ aKey).s.r 20 W
          (top + MainResidentFloorWorkCm.fixed W (fuel N'))
          (MainHybridReaderCm.source (hN ▸ cPlan) (hN ▸ aKey)) r) := by
    intro N' hN cPlan aKey cT nA rT hRC hI hR hP
    subst hN
    exact ⟨hRC ▸ hI, hR, hP⟩
  obtain ⟨hIdx0, hRecs0, hPaid0⟩ := hTransport st1.hqN st1.cPlan st1.aKey compT numberedA rowsT
    hRowCnt hCIdx (hCRecs.trans hPrintedA) hCPaid
  let mcPicked := concreteMainOriginCert_of_stage12 (minRows := minRows) odd pos s x hA afterA setupOut st1
    hGeo hFloorCut hTopV hLaterV hFloorV hSame hRoughCut
    (st1.hqN ▸ compT) (st1.hqN ▸ numberedA) hIdx0 hRecs0 hPaid0 mask
  exact hBody st1.qSplit.N st1.hqN st1.cPlan st1.aKey st1.geom st1.hPlanEq hFloorCut hRLeN
    rowsT numberedA compT hRowCnt hFitT hFrameW hPrintedA hCRows hCIdx hCRecs hCPaid mcPicked

end Wave3GConcreteGoldenMasterCloseFinalNeonTopSec5Cm
