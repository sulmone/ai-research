/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseFinalMid1Cm
import all Wave3GConcreteMainSetupBoundsCm
public import ExpandedSignedParityCm
import all InstalledSetupCopyCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
import all CofinalHistoryJobsMountCm
public import CofinalNativePrivateLandingCm
import all RelaxedAnchorWitnessCm
import all MainFloorReturnedParityCm
import all ExpandedLedgerSurveyCm
import all RetimedMainSigmaFrameCm
import all ExpandedPublicWalkCm
import all PrivateDescendantTagsCm
import all CofinalMainSignedSchedulerCm
import all PrivateThenSetupCm
import all ExpandedSignedParityCm
import all CofinalGroupedAndWideCm
import all GroupedAuxAfterMainCm
import all CofinalNativePrivateLandingCm
import all Wave3GConcreteGoldenMasterCloseFinalMid1Cm

@[expose] public section

/-! Final end-to-end conditional Coppersmith closure (Section 6b2):
`listArgmax`, rational multiplicity bounds (`main_source_rat_exp_le`),
`fibreWPrepCap_rate`, and `Rate 0` peeling / `concretePeelLimit` / `concreteCaps` /
`concreteSolverLimit` bounds on top of `Wave3GConcreteGoldenMasterCloseFinalMid1Cm`. -/

noncomputable section
namespace Wave3GConcreteGoldenMasterCloseFinalMid2Cm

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
open ReachedNarrowCRTSelectionCm (Aligned)
open MainHybridRunCm (Ready Paid desk fuel)
open CofinalMainSignedMountCm (capPort savedPlanPort)
open CofinalMainResidentFeedCm (clearSourceD)
open CofinalWinningDriverCm (Tape finishPort receipt)
open CofinalWinningMixedCm (Full FieldTrace)
open CofinalMixedCoreLiveCm (Snapshot SurveyFit snapshotInput readyFields)
open CofinalMixedInstallExecCm (installed)
open NativeMixedLedger (Family FieldSlot slotID)
open NativeInitializedField (Proposal)
open PostPeelSignedArchiveCm (SignedRow)
open PhysicalSignedPeelingCm (StampedAtom atomTree)
open PrivateVirtualUniform (indicator)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain nGrp MGrp nWide MWide auxCount auxGroups setupCoinsCap
   SetupScales SetupOpened pfxScreens pfxWidePool pfxAfterSetup pfxOfTail tailAfterSetup
   rMainPool rMainProbe rGroupedPool rGroupedProbe rWidePool rWideProbe)
open Wave3GConcreteAdmittedUnpackCm (ConcreteSetup)
open Wave3GConcreteGoldenStage1Cm (splitQuery stockAuxPlan)
open Wave3GConcreteGoldenStage1BridgeCm (Stage1BridgeData stage1_clearD_and_archives_eventual)
open Wave3GConcreteGoldenStages23Cm
  (SetupOut WidePoolOut cleanExcl admitOnTail Stage23Executed
   goldenCascadeBad not_goldenCascadeBad_unpack)
open Wave3GConcreteGoldenStage2InstCm
  (concreteMainJobOf concreteMainJobOf_eventual Stage2PrepPost)
open Wave3GConcreteGoldenStage2ReadyCm
  (stage2FrameCap stage2FrameCap_rate stage2_frameCap_ge_30 stage2_recFits_of_served
   stage2_pickFits_and_frameWidth_of_served compactIn_of_outPrelude_clearD
   prepReady_of_outPrelude preludeSetupBank initialSeedFirst)
open Wave3GConcreteGoldenStage3InstCm
  (wideRates wideLower wideTop wideColumns wideKeepConcrete wideMountConcrete
   concreteWideGood wideBudgetThird narrowTailBudget narrowBandBudget narrowBandThreshold
   PostStage2Stage3Inputs stage3_exec_from_mPrep
   afterNarrowRules afterNarrowRecipes stage3_fibre_invariance)
open Wave3GConcreteGoldenWideExecBridgeCm
  (receiptOfWideItem WideErasureConcreteResult buildWideErasureConcrete)
open Wave3GConcreteGoldenOddNarrowReachCm
  (BandReadOut NarrowAfterWideOut TwoPassOddNarrowData buildOddNarrowReach)
open Wave3GConcreteGoldenStage4InstCm
  (SetupProposalsMatched concreteFamilyOfOpened concreteRecipeSlots
   concreteRecipeSlots_batch_eq_recipeTokens concreteMergedBook mounted_direct_probes_eq)
open Wave3GConcreteGoldenStage4ExecPackCm
  (ExactMemberStage4Inputs projectedPayload project_call_exact concreteBodyOfOpened concreteCaps
   concreteFamily_ready concreteSolverLimit concreteSolveFit
   concreteRecoveryLimit concreteRecoverFit drawBits_eq_take_streamOfBits
   shiftedBook_slot_eq_concreteMergedBook narrow_request_probes_eq_of_slot_eq)
open Wave3GConcreteGoldenExecInstCm
  (ConcreteMainOriginCert ConcreteWideItemsCert ConcreteNarrowMultiCert ReadyPeelFits
   concreteCountCall concretePeelLimit concretePeelLimit_fits concreteWindowsLimit_fits
   wideItemsCert_of_book buildStage4ConcreteLedger Stage34ExecInstBundle)
open Wave3GConcreteGoldenFibreMemberCm
  (narrowScan2Store concretePresents_of_stage2 stage2ScanFeeCap stage4TotalStagesWorkCap
   scanFee_le_stage2ScanFeeCap landingBill_stage4TotalStagesWork_le_cap)
open Wave3GConcreteGoldenStage4ViewBridgeCm
  (postScan2MirroredStore buildPostScan2SnapshotAndTraces)
open Wave3GConcreteGoldenFibreCloseBridgeCm
  (reduced_a_lt_mul stage1_seed_properties installedWrittenPorts installed_raw_other
   installed_raw_radix signedTapePort viewEqExact_of_mMix resumeCopyWorkCap)
open Wave3GConcreteGoldenMasterCloseCm
open Wave3GConcreteGoldenMasterCloseWorkCm
open Wave3GConcreteGoldenMasterCloseFinalBaseCm
open Wave3GConcreteGoldenMasterCloseFinalMid1Cm

open private pair_width_rate bill_rate pair_cost_rate timeBits_rate num_width_rate token_size_rate
  from Wave3GConcreteMainSetupBoundsCm
open ExpandedSignedParityCm (keyFee)
open private feeList all from InstalledSetupCopyCm
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open private history from CofinalHistoryJobsMountCm
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest mainRest)

open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 190000
set_option linter.style.haveILetI false

local instance : DecidableEq Tape := Classical.decEq _

/-! ### Section 6b2.1. `listArgmax` & Elementary Tree / Multiplicity Helpers -/

def listArgmax {α : Type} (f : α → ℕ) (dflt : α) : List α → α
  | [] => dflt
  | x :: xs =>
    let y := listArgmax f dflt xs
    if f y ≤ f x then x else y

theorem listArgmax_mem_or_default {α : Type} (f : α → ℕ) (dflt : α) (xs : List α) :
    listArgmax f dflt xs = dflt ∨ listArgmax f dflt xs ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    dsimp only [listArgmax]
    split_ifs with h
    · exact Or.inr List.mem_cons_self
    · rcases ih with hEq | hMem
      · rw [hEq]; exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hMem)

theorem le_f_listArgmax {α : Type} (f : α → ℕ) (dflt : α) (xs : List α) :
    ∀ x ∈ xs, f x ≤ f (listArgmax f dflt xs) := by
  induction xs with
  | nil => intro _ h; cases h
  | cons a xs ih =>
    intro x hx
    dsimp only [listArgmax]
    rcases List.mem_cons.mp hx with rfl | htl
    · split_ifs with h
      · exact le_rfl
      · omega
    · have h1 := ih x htl
      split_ifs with h
      · exact h1.trans h
      · exact h1

theorem foldr_max_le_f_listArgmax {α : Type} (f : α → ℕ) (dflt : α) (xs : List α) :
    xs.foldr (fun y acc => max (f y) acc) 0 ≤ f (listArgmax f dflt xs) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    simp only [List.foldr_cons]
    exact max_le (le_f_listArgmax f dflt (a :: xs) a List.mem_cons_self)
      (ih.trans (by
        dsimp only [listArgmax]
        split_ifs with h
        · exact h
        · exact le_rfl))

theorem rowMax_le_f_listArgmax {α : Type} (f : α → ℕ) (dflt : α) (xs : List α) :
    rowMax xs f ≤ f (listArgmax f dflt xs) :=
  rowMax_le (fun x hx => le_f_listArgmax f dflt xs x hx)

theorem pair_cost_rate0_local {X : ℕ → Type}
    (code : T) (Nfun kfun visits afun bfun : Cost X)
    (nBits : Rate 0 (fun N x => (Nfun N x).size))
    (kBits : Rate 0 (fun N x => (kfun N x).size))
    (visitRate : Rate 0 visits)
    (aBits : Rate 0 (fun N x => (afun N x).size))
    (bBits : Rate 0 (fun N x => (bfun N x).size)) :
    Rate 0 (fun N x =>
      Pair.cost (Nfun N x) (kfun N x)
        (BitZGate.fuel code (Nfun N x) (kfun N x) (visits N x))
        (afun N x) (bfun N x)) :=
  pair_cost_rate code Nfun kfun visits afun bfun nBits kBits visitRate aBits bBits

theorem listTree_width_eq_sum {α : Type} (g : α → T) (xs : List α) :
    width (BitYPrivate.listTree g xs) = (xs.map fun x => width (g x) + 1).sum + 1 := by
  induction xs with
  | nil => simp [BitYPrivate.listTree, TreeIO.nil_width]
  | cons x tl ih =>
    change width (.pair (g x) (BitYPrivate.listTree g tl)) = _
    rw [TreeIO.pair_width, ih]
    simp only [List.map_cons, List.sum_cons]
    omega

theorem listTree_length_le_width {α : Type} (g : α → T) (xs : List α) :
    xs.length ≤ width (BitYPrivate.listTree g xs) := by
  rw [listTree_width_eq_sum]
  have h1 : xs.length ≤ (xs.map fun x => width (g x) + 1).sum := by
    induction xs with
    | nil => simp
    | cons a tl ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  omega

theorem listTree_elem_width_le {α : Type} (g : α → T) (xs : List α) :
    ∀ x ∈ xs, width (g x) ≤ width (BitYPrivate.listTree g xs) := by
  rw [listTree_width_eq_sum]
  intro x hx
  induction xs with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · omega
    · have h1 := ih htl
      omega

theorem size_le_width_num_local (n : ℕ) : n.size ≤ width (num n) := by
  have hPos : ∀ t : T, 1 ≤ width t := fun t => by
    cases t with
    | nil => decide
    | pair a b => rw [TreeIO.pair_width]; omega
  have hBits : ∀ bs : List Bool, bs.length ≤ width (T.bits bs) := by
    intro bs
    induction bs with
    | nil => exact Nat.zero_le _
    | cons b bs ih =>
      change bs.length + 1 ≤ width (.pair (.bit b) (T.bits bs))
      rw [TreeIO.pair_width]
      have hb := hPos (.bit b)
      omega
  have h := hBits (BitXHeap.encode n.size n)
  rwa [BitXHeap.encode_length] at h

theorem multiplicity_le_size_of_accepts {y n : ℕ} {fs : SmallPart.Factors}
    (h : FifthPrintedGateWiring.accepts y n fs) :
    fs.length ≤ n.size ∧ ∀ pe ∈ fs, pe.1.Prime ∧ pe.1 ≤ y ∧ pe.1 ≤ n ∧ pe.2 ≤ n.size := by
  obtain ⟨_, hOk, hVal⟩ := h
  have hPowLen : ∀ gs : SmallPart.Factors, (∀ p ∈ gs, p.1.Prime ∧ 0 < p.2) →
      2 ^ gs.length ≤ SmallPart.value gs := by
    intro gs
    induction gs with
    | nil => intro _; simp [SmallPart.value]
    | cons pe tl ih =>
      intro hL
      simp only [List.length_cons, pow_succ, SmallPart.value]
      have h1 := hL pe List.mem_cons_self
      have h2 : 2 ≤ pe.1 ^ pe.2 := by
        calc 2 ≤ pe.1 := h1.1.two_le
          _ = pe.1 ^ 1 := (pow_one _).symm
          _ ≤ pe.1 ^ pe.2 := Nat.pow_le_pow_right h1.1.pos h1.2
      have h3 := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
      calc 2 ^ tl.length * 2 = 2 * 2 ^ tl.length := mul_comm _ _
        _ ≤ pe.1 ^ pe.2 * SmallPart.value tl := Nat.mul_le_mul h2 h3
  have hLegal : ∀ pe ∈ fs, pe.1.Prime ∧ 0 < pe.2 := fun pe hpe => ⟨(hOk pe hpe).1, (hOk pe hpe).2.2⟩
  have hLen : fs.length ≤ n.size := by
    have hP := (hPowLen fs hLegal).trans hVal.le
    by_contra hGt
    have hLt : n < 2 ^ n.size := Nat.lt_size_self n
    have h2 : 2 ^ n.size ≤ 2 ^ fs.length := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨hLen, fun pe hpe => ?_⟩
  obtain ⟨hpPrime, hpY, hpPos⟩ := hOk pe hpe
  have hProdPos : ∀ gs : SmallPart.Factors, (∀ q ∈ gs, q.1.Prime ∧ 0 < q.2) → 1 ≤ SmallPart.value gs := by
    intro gs hgs
    induction gs with
    | nil => simp [SmallPart.value]
    | cons g gt ihg =>
      simp only [SmallPart.value]
      have hg := hgs g List.mem_cons_self
      have h1 : 1 ≤ g.1 ^ g.2 := Nat.one_le_pow _ _ hg.1.pos
      have h2 := ihg (fun q hq => hgs q (List.mem_cons_of_mem _ hq))
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hPePow : pe.1 ^ pe.2 ≤ n := by
    rw [← hVal]
    clear hVal hLen hPowLen hpPrime hpY hpPos
    induction fs with
    | nil => cases hpe
    | cons g gt ih =>
      simp only [SmallPart.value]
      rcases List.mem_cons.mp hpe with rfl | htl
      · exact Nat.le_mul_of_pos_right _ (hProdPos gt (fun q hq => hLegal q (List.mem_cons_of_mem _ hq)))
      · have hg := hLegal g List.mem_cons_self
        have h1 : 1 ≤ g.1 ^ g.2 := Nat.one_le_pow _ _ hg.1.pos
        have h2 := ih (fun q hq => hOk q (List.mem_cons_of_mem _ hq))
          (fun q hq => hLegal q (List.mem_cons_of_mem _ hq)) htl
        exact h2.trans (Nat.le_mul_of_pos_left _ h1)
  have hP1 : pe.1 ≤ n := by
    have h1 : pe.1 ≤ pe.1 ^ pe.2 := by
      calc pe.1 = pe.1 ^ 1 := (pow_one _).symm
        _ ≤ pe.1 ^ pe.2 := Nat.pow_le_pow_right hpPrime.pos hpPos
    omega
  have hP2 : pe.2 ≤ n.size := by
    have h2 : 2 ^ pe.2 ≤ pe.1 ^ pe.2 := Nat.pow_le_pow_left hpPrime.two_le pe.2
    by_contra hGt
    have hLt : n < 2 ^ n.size := Nat.lt_size_self n
    have h3 : 2 ^ n.size ≤ 2 ^ pe.2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨hpPrime, hpY, hP1, hP2⟩

/-! ### Section 6b2.2. Main Returned Rational Multiplicity Bound (`main_source_rat_exp_le`) -/

section MainRationalExpBound

open BitTape.Private.Entry (Setting)
open MainInternalChildLoop (orderedEntry)
open RetimedMainCallbackCm (Plan routes)
open MainHybridReaderCm (descend branch source withChild)
open RetimedMainFloorOrdinaryCm (request completed completed_eq restored reader_eq)
open BitTape.Trial.Auxiliary (task)
open BitYSource.Rank (Request)
open FifthIncoming (fieldPrimes offsets)
open FifthSourceIncidence (pointSlope)
open SmallFactorStreamedTrials (read_map)
open RelaxedAnchorWitnessCm (TracedWitness trial_trace)
open private bounded_row from RelaxedAnchorWitnessCm
open private noChildren from MainFloorReturnedParityCm

private def RatExpBounded (rCoeff : ℕ) (z : Atom) : Prop :=
  ∀ pe ∈ z.rational, pe.1.Prime ∧ 0 < pe.2 ∧ pe.2 ≤ (rCoeff * z.point.2).size

private theorem main_frame_rat_exp_le {N : ℕ} (r : Request N) (marked : Bool) (rCoeff : ℕ)
    (hrEq : r.s.r = rCoeff)
    {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {raw alg candidates : ℕ} {w tail : List Bool} {word : Word}
    (hit : BitYSource.Frame.run (r.trial rh grh marked) raw alg candidates w = some (.row word, tail))
    (child : ∀ p (s : ZMod p) (w t : List Bool) (L : Word), p.Prime →
      r.params.base < p → r.params.child p s w = some (.row L, t) → ∀ a ∈ L, RatExpBounded rCoeff a) :
    ∀ a ∈ word, RatExpBounded rCoeff a := by
  obtain ⟨_, v, rat, algebraic, children, _, _, ratOk, algOk, shape, trace⟩ :=
    MainReachedFrameTraceCm.frame r marked raw alg candidates hit
  intro a ha
  rw [shape] at ha
  rcases List.mem_cons.mp ha with rfl | old
  · intro pe hpe
    have hAcc := (multiplicity_le_size_of_accepts ratOk).2 pe hpe
    have hTaskALe : (r.task marked v).a ≤ rCoeff * v.2 := by
      rw [← hrEq]
      unfold Request.task
      dsimp only
      split_ifs
      · exact Nat.sub_le _ _
      · exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    exact ⟨hAcc.1, (ratOk.2.1 pe hpe).2.2, hAcc.2.2.2.trans (Nat.size_le_size hTaskALe)⟩
  · have all : ∀ a ∈ children.flatten, RatExpBounded rCoeff a := by
      apply AuxiliaryReturnedTrace.everyJoined _ trace
      intro p seen word' reached atom h
      obtain ⟨bits, left, hit'⟩ := reached
      obtain ⟨above, _, e, mem⟩ := orderedEntry seen
      exact child p (pointSlope p v) bits left word' (algOk.2.1 (p, e) mem).1 above hit' atom h
    exact all a old

private theorem main_floor_rat_exp_le {N k q : ℕ} (c : Plan N) (a : Setting k N)
    (s : ZMod q) (h j : ℕ) (prime : q.Prime)
    (hq : a.s.Q ∈ fieldPrimes (request c a s h j).s.M)
    (hr : a.s.r ∈ offsets (request c a s h j).s.M)
    (box : 16 ≤ (request c a s h j).s.M * (request c a s h j).s.V)
    {coins tail : List Bool} {W : Word}
    (hit : (completed c a s h j).read coins = some (.row W, tail)) :
    ∀ z ∈ W, RatExpBounded a.s.r z := by
  let r := request c a s h j
  rw [completed_eq, restored, read_map, reader_eq c a s h j prime.pos hq hr box] at hit
  have trace : TracedWitness r (.internal q s) W :=
    bounded_row (fun h' e => trial_trace h' e) _ _ _ hit
  obtain ⟨i, rat, alg, children, _, _, ratOk, _, shape, child⟩ := trace
  obtain ⟨_, empty⟩ := noChildren (fun _ => rfl) child
  subst children
  change W = [⟨q, (task r true i).v, rat, (q, 1) :: alg⟩] at shape
  subst W
  intro z hz
  rw [List.mem_singleton] at hz
  subst z
  intro pe hpe
  have hAcc := (multiplicity_le_size_of_accepts ratOk).2 pe hpe
  have hTaskALe : (task r true i).a ≤ a.s.r * (task r true i).v.2 := by
    have hrEq : (r.job i).p.r = a.s.r := rfl
    change BitTape.Trial.Auxiliary.left true (r.job i) ≤ a.s.r * (r.job i).v.2
    unfold BitTape.Trial.Auxiliary.left BitTape.Trial.Auxiliary.divide
    rw [hrEq]
    split_ifs <;> first | exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _) | exact Nat.zero_le _
  exact ⟨hAcc.1, (ratOk.2.1 pe hpe).2.2, hAcc.2.2.2.trans (Nat.size_le_size hTaskALe)⟩

private theorem main_internal_rat_exp_le {N k : ℕ} (c : Plan N) (a : Setting k N)
    (geometry : MainHybridParityCm.Geometry a) :
    ∀ h j q (s : ZMod q), q.Prime →
      ∀ coins tail W, descend c a h j q s coins = some (.row W, tail) →
      ∀ z ∈ W, RatExpBounded a.s.r z := by
  intro h
  induction h with
  | zero =>
    intro j q s _ coins tail W hit
    rw [descend] at hit; cases hit
  | succ h ih =>
    intro j q s entered coins tail W hit
    rw [MainHybridReaderCm.descend_step] at hit
    by_cases range : q ≤ 2 ^ (c.level (j + 1)).bits
    · rw [ite_eq_left range] at hit
      by_cases carry : q ≤ 2 ^ (c.level (j + 1)).frame.cut
      · rw [ite_eq_left carry] at hit
        exact ih _ q s entered coins tail W hit
      · rw [ite_eq_right carry] at hit
        by_cases terminal : (c.cut (j + 1)).next = c.schedule.terminal
        · rw [ite_eq_left terminal] at hit
          have box : 16 ≤ (request c a s h (j + 1)).s.M * (request c a s h (j + 1)).s.V :=
            geometry.height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
          exact main_floor_rat_exp_le c a s h (j + 1) entered geometry.Q geometry.r box hit
        · rw [ite_eq_right terminal] at hit
          let r := withChild (c.later a q s h (j + 1)) (branch c a true h (j + 1))
          apply main_frame_rat_exp_le r true a.s.r rfl hit
          intro p t bits suffix word prime above reach
          change branch c a true h (j + 1) p t bits = some (.row word, suffix) at reach
          change 2 ^ c.schedule.terminal < p at above
          rw [branch, ite_eq_right (not_le_of_gt above)] at reach
          split at reach
          · exact ih (j + 1) p t prime bits suffix word reach
          · cases reach
    · rw [ite_eq_right range] at hit; cases hit

/-- Every rational prime power `pe ∈ z.rational` in any Main atom `z ∈ W` returned by
`MainHybridReaderCm.source c a q` satisfies `pe.1.Prime`, `0 < pe.2`, and
`pe.2 ≤ (a.s.r * z.point.2).size`! -/
theorem main_source_rat_exp_le {N k : ℕ} (c : Plan N) (a : Setting k N)
    (geometry : MainHybridParityCm.Geometry a)
    {q : ℕ} {coins tail : List Bool} {W : Word}
    (hit : source c a q coins = some (.row W, tail)) :
    ∀ z ∈ W, ∀ pe ∈ z.rational, pe.1.Prime ∧ 0 < pe.2 ∧ pe.2 ≤ (a.s.r * z.point.2).size := by
  let r := withChild (c.first a q) (branch c a false N.size.size (routes (c.tag q)))
  apply main_frame_rat_exp_le r false a.s.r rfl hit
  intro p t bits suffix word prime above reach
  change branch c a false N.size.size (routes (c.tag q)) p t bits = some (.row word, suffix) at reach
  change 2 ^ c.schedule.terminal < p at above
  rw [branch, ite_eq_right (not_le_of_gt above)] at reach
  split at reach
  · exact main_internal_rat_exp_le c a geometry _ _ p t prime bits suffix word reach
  · cases reach

/-- Every atom `z ∈ rec.2` (`rec ∈ recs`) inside `BitTape.Private.FactorScan.tree (.row recs)`
has `z.point.2.size ≤ width (BitTape.Private.FactorScan.tree (.row recs))`! -/
theorem atom_point2_size_le_factorScan_tree {N : ℕ} (recs : PrivateWordProduct.Records) :
    ∀ rec ∈ recs, ∀ z ∈ rec.2,
      z.point.2.size ≤ width (BitTape.Private.FactorScan.tree (N := N) (.row recs)) := by
  intro rec hRec z hZ
  have h1 : z.point.2.size ≤ width (num z.point.2) := size_le_width_num_local z.point.2
  have h2 : width (num z.point.2) ≤ width (BitTape.Private.Log.atomTree z) := by
    unfold BitTape.Private.Log.atomTree BitTape.Private.Log.pointTree BitYPrivate.pairTree
    simp only [TreeIO.pair_width]
    omega
  have h3 : width (BitTape.Private.Log.atomTree z) ≤ width (BitTape.Private.Log.wordTree rec.2) :=
    listTree_elem_width_le BitTape.Private.Log.atomTree rec.2 z hZ
  have h4 : width (BitTape.Private.Log.wordTree rec.2) ≤ width (BitTape.Private.Log.recordTree rec) := by
    unfold BitTape.Private.Log.recordTree BitYPrivate.pairTree
    simp only [TreeIO.pair_width]
    omega
  have h5 : width (BitTape.Private.Log.recordTree rec) ≤ width (BitTape.Private.Log.recordsTree recs) :=
    listTree_elem_width_le BitTape.Private.Log.recordTree recs rec hRec
  have h6 : width (BitTape.Private.Log.recordsTree recs) ≤
      width (BitTape.Private.FactorScan.tree (N := N) (.row recs)) := by
    unfold BitTape.Private.FactorScan.tree
    simp only [TreeIO.pair_width]
    omega
  omega

theorem records_atoms_count_le_factorScan_tree {N : ℕ} (recs : PrivateWordProduct.Records) :
    (recs.map fun r => r.2.length).sum ≤ width (BitTape.Private.FactorScan.tree (N := N) (.row recs)) := by
  have h1 : (recs.map fun r => r.2.length).sum ≤ width (BitTape.Private.Log.recordsTree recs) := by
    unfold BitTape.Private.Log.recordsTree
    rw [listTree_width_eq_sum]
    have go : ∀ xs : PrivateWordProduct.Records,
        (xs.map fun r => r.2.length).sum ≤
          (xs.map fun r => width (BitTape.Private.Log.recordTree r) + 1).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons r tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hw1 := listTree_length_le_width BitTape.Private.Log.atomTree r.2
        have hw2 : width (BitTape.Private.Log.wordTree r.2) ≤ width (BitTape.Private.Log.recordTree r) := by
          unfold BitTape.Private.Log.recordTree BitTape.Private.Log.wordTree BitYPrivate.pairTree
          simp only [TreeIO.pair_width]
          omega
        unfold BitTape.Private.Log.wordTree at hw2
        omega
    have h := go recs
    omega
  have h2 : width (BitTape.Private.Log.recordsTree recs) ≤
      width (BitTape.Private.FactorScan.tree (N := N) (.row recs)) := by
    unfold BitTape.Private.FactorScan.tree
    simp only [TreeIO.pair_width]
    omega
  omega

end MainRationalExpBound

/-! ### Section 6b2.3. Uniform Port-Length Envelope & `fibreWPrepCap_rate` -/

/-- Uniform upper bound on every port of `st1.outPreludeOf hT` (and `clearSourceD (st1.outPreludeOf hT)`)
for ANY completed screen history `hT`! -/
theorem outPrelude_all_ports_le
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k wFirst wGrouped wPrelude wFeed : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    {odd : Odd (u * v)} {pos : 0 < u * v}
    {s : ConcreteSetup rh grh column privateRates margin k odd pos}
    {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh)}
    {hA : History} {afterA : List Bool}
    {setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA}
    (st1 : Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    {draws : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v}
    {coins afterH : List Bool} {hT : History}
    (hReadT : (screens rh (Link1AcceptedClosure.production_character_grh grh)
      (classEquiv.symm x.1) (fun i => classEquiv.symm (draws i)) empty).read coins =
        some (.complete hT, afterH)) :
    let E_pre := Wave3GConcretePrivMaxRateCm.sourceEnvelope k (u * v) +
      Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k (u * v) +
      wFirst + wGrouped + wPrelude
    (∀ p, (st1.outPreludeOf hT p).length ≤ E_pre) ∧
    (∀ p, (clearSourceD (st1.outPreludeOf hT) p).length ≤ E_pre) := by
  intro E_pre
  have h4 : 4 ≤ u * v := by
    have hu : 2 < u := Fact.out; have hv : 2 < v := Fact.out; nlinarith
  have hStartLe : Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos) ≤
      Wave3GConcretePrivMaxRateCm.sourceEnvelope k (u * v) :=
    Wave3GConcretePrivMaxRateCm.source_startMaxLen_le privateRates k pos
  have hStreamLe := Wave3GConcretePrivMaxRateCm.screens_empty_stream_len rh
    (Link1AcceptedClosure.production_character_grh grh) h4 (classEquiv.symm x.1)
    (fun i => classEquiv.symm (draws i)) hT coins afterH hReadT
  have hPrivLe : Wave3GConcreteRunsFromLandingCm.privMaxLen
      (privateOut column privateRates margin k pos (classEquiv.symm x.1) hT) ≤
      Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k (u * v) :=
    Wave3GConcretePrivMaxRateCm.privMaxLen_le column privateRates margin k pos
      (classEquiv.symm x.1) hT hStreamLe
  have hTapes := Wave3GConcreteRunsFromLandingCm.start_tapes_le (source privateRates k pos)
  let E0 := Wave3GConcretePrivMaxRateCm.sourceEnvelope k (u * v) +
    Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k (u * v)
  have hPrivPorts : ∀ i, (privateOut column privateRates margin k pos (classEquiv.symm x.1) hT i).length ≤ E0 := by
    intro i
    have hi : (privateOut column privateRates margin k pos (classEquiv.symm x.1) hT i).length ≤
        Wave3GConcreteRunsFromLandingCm.privMaxLen
          (privateOut column privateRates margin k pos (classEquiv.symm x.1) hT) :=
      Finset.le_sup (f := fun j => (privateOut column privateRates margin k pos (classEquiv.symm x.1) hT j).length)
        (Finset.mem_univ i)
    dsimp only [E0]; omega
  have hExecs := st1.hExecH hT
  have hIn1 : ∀ j, (overlay privateLink (firstStart (source privateRates k pos))
      (privateOut column privateRates margin k pos (classEquiv.symm x.1) hT) j).length ≤ E0 :=
    Wave3GConcreteRunsFromLandingCm.overlay_len_le _ _ _ E0
      (fun j => (hTapes.2.2.2.2 j).trans (by dsimp only [E0]; omega)) hPrivPorts
  have hOut1 : ∀ j, (st1.outFirstOf hT j).length ≤ E0 + wFirst :=
    Wave3GConcreteRunsFromLandingCm.exec_len_le hExecs.1 hIn1
  have hIn2 : ∀ j, (overlay front (groupedStart (source privateRates k pos)) (st1.outFirstOf hT) j).length ≤
      E0 + wFirst :=
    Wave3GConcreteRunsFromLandingCm.overlay_len_le _ _ _ (E0 + wFirst)
      (fun j => (hTapes.2.2.2.1 j).trans (by dsimp only [E0]; omega)) hOut1
  have hOut2 : ∀ j, (st1.outGroupedOf hT j).length ≤ E0 + wFirst + wGrouped :=
    Wave3GConcreteRunsFromLandingCm.exec_len_le hExecs.2.1 hIn2
  have hIn3 : ∀ j, (overlay oldLink (preludeStart (source privateRates k pos)) (st1.outGroupedOf hT) j).length ≤
      E0 + wFirst + wGrouped :=
    Wave3GConcreteRunsFromLandingCm.overlay_len_le _ _ _ (E0 + wFirst + wGrouped)
      (fun j => (hTapes.2.2.1 j).trans (by dsimp only [E0]; omega)) hOut2
  have hOut3 : ∀ j, (st1.outPreludeOf hT j).length ≤ E_pre :=
    Wave3GConcreteRunsFromLandingCm.exec_len_le hExecs.2.2.1 hIn3
  refine ⟨hOut3, fun p => ?_⟩
  by_cases hp : p = CofinalMainResidentFeedCm.sourceDPort
  · subst hp
    rw [CofinalMainResidentFeedCm.clearSourceD_d]
    exact Nat.zero_le _
  · rw [CofinalMainResidentFeedCm.clearSourceD_other _ hp]
    exact hOut3 p

/-- `Rate 0` bound on the `stockAuxPlan` job-mount fee (`feeB` inside `fibreWPrepCap`)! -/
theorem stockAuxPlan_feeB_rate0 {X : ℕ → Type} (column : Parameters) (margin : ℚ)
    (posOf : ∀ N, X N → 0 < N) :
    Rate 0 (fun N x =>
      let p := stockAuxPlan column margin N (posOf N x)
      let initialBands := tape (CofinalAuxInputCm.output p).left
      let encodedJobs := tape (ExactAuxJobListCm.output p.numeric p.bands)
      let firstJ := (ExactAuxJobListCm.jobs p.numeric p.bands).headD
        ⟨0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, false⟩⟩
      ((3 * initialBands.length + 4) + 1 + ExactAuxPlanMountCm.fee p + 1 +
        (encodedJobs.length + 2)) + 1 + CorrectedRuntimeBandQueueCm.readFee firstJ) := by
  let c := Rate.c (X := X)
  let bits := Rate.bits (X := X)
  let pOf : ∀ N, X N → CofinalAuxInputCm.Plan := fun N x => stockAuxPlan column margin N (posOf N x)
  have hNGrp : Rate 0 (fun N (_ : X N) => Wave3GExactAuxDegree.degree N) := by
    refine (bits.add (c 4)).mono ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      NativeProbeActualMetadata.degree_half_eventually Coppersmith.kappa_u_pos.le] with N hPos hHalf _
    have hEx := Wave3GExactAuxDegree.exact N hPos
    omega
  have hSeekLe : ∀ (count : ℕ → ℕ) (rank fuel lo hi : ℕ), lo ≤ hi →
      PhysicalPrefixRank.seek count rank fuel lo hi ≤ hi := by
    intro count rank fuel
    induction fuel with
    | zero => intro _ _ h; exact h
    | succ fuel ih =>
      intro lo hi h
      unfold PhysicalPrefixRank.seek
      by_cases h1 : hi ≤ lo + 1
      · rw [ite_eq_left h1]; exact h
      · rw [ite_eq_right h1]
        dsimp only
        by_cases h2 : rank < count ((lo + hi) / 2)
        · rw [ite_eq_left h2]
          exact (ih lo ((lo + hi) / 2) (by omega)).trans (by omega)
        · rw [ite_eq_right h2]
          exact ih ((lo + hi) / 2) hi (by omega)
  have hMGrpSz : Rate 0 (fun N (x : X N) => (ExactAuxDegreeMountCm.height (pOf N x).numeric).size) := by
    refine (bits.add (c 4)).mono ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N _ x
    have hEqN : (pOf N x).numeric.N = N := rfl
    unfold ExactAuxDegreeMountCm.height BitSeedSelection.IntegerSchedule.height
      BitSeedSelection.IntegerSchedule.lastTrue
    rw [hEqN]
    dsimp only
    have hLe0 := hSeekLe
      (fun n => if decide (n ^ Wave3GExactAuxDegree.degree N ≤ N) = true then 0 else 1)
      0 (N + 1).size 0 (N + 1) (Nat.zero_le _)
    apply Nat.size_le.mpr
    have h1 := Nat.lt_size_self N
    have h3 : 16 ≤ 2 ^ (N.size + 4) := by
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ (N.size + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ (N.size + 4) = 16 * 2 ^ N.size := by rw [Nat.pow_add]; ring
    omega
  have hCntCutSz : Rate 0 (fun N (x : X N) =>
      (ScheduledThresholdCm.cutoff N (pOf N x).numeric.countNumerator
        (pOf N x).numeric.countDenominator).size) := by
    refine (((c 4).left timeBits_rate).add (c 4)).mono ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N _ x
    unfold ScheduledThresholdCm.cutoff
    have hle := ScheduledThresholdCm.exponent_le N (pOf N x).numeric.countNumerator
      (pOf N x).numeric.countDenominator (pOf N x).numeric.countDenominatorPos
      (pOf N x).numeric.countBound
    have hsize : (2 ^ ScheduledThresholdCm.exponent N (pOf N x).numeric.countNumerator
        (pOf N x).numeric.countDenominator).size ≤
        ScheduledThresholdCm.exponent N (pOf N x).numeric.countNumerator
          (pOf N x).numeric.countDenominator + 1 :=
      Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    omega
  have hDegPktW : Rate 0 (fun N x => width (ExactAuxDegreeMountCm.packet (pOf N x).numeric)) := by
    unfold ExactAuxDegreeMountCm.packet Stage3NumericMountCm.fields
    have h1 : Rate 0 (fun N (x : X N) => (pOf N x).numeric.N.size) := bits
    have h2 : Rate 0 (fun N (x : X N) => (Wave3GExactAuxDegree.degree (pOf N x).numeric.N - 2).size) :=
      hNGrp.size.mono (Eventually.of_forall fun N x => Nat.size_le_size (Nat.sub_le _ _))
    exact pair_width_rate (num_width_rate h1)
      (pair_width_rate (num_width_rate h2)
        (pair_width_rate (num_width_rate hMGrpSz) (num_width_rate hCntCutSz)))
  have hBandsConst : Rate 0 (fun N x => width (ScaleBandPlanCm.specs (pOf N x).bands)) :=
    c (width (ScaleBandPlanCm.specs column.descending))
  have hInW : Rate 0 (fun N x => width (ExactAuxJobListCm.input (pOf N x).numeric (pOf N x).bands)) :=
    pair_width_rate hDegPktW hBandsConst
  have hAlphSz : ∀ cf : ScaleBandJobCm.Coefficient,
      Rate 0 (fun N (x : X N) => (ExactAuxJobCodecCm.alphabet (pOf N x).numeric cf).size) := by
    intro cf
    refine ((((c 3).left hNGrp).left bits).add (c 4)).mono ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N _ x
    have hEqN : (pOf N x).numeric.N = N := rfl
    unfold ExactAuxJobCodecCm.alphabet Wave3GExactAuxAlphabet.alphabetWord
      Wave3GExactAuxAlphabet.width Wave3GExactAuxAlphabet.times
      BitSeedSelection.IntegerSchedule.firstTrue
    rw [hEqN, Nat.size_pow]
    have hSzLe : N.size.size ≤ N.size := Nat.size_le.mpr Nat.lt_two_pow_self
    have hMulLe : 3 * (Wave3GExactAuxDegree.degree N * N.size.size) ≤
        3 * Wave3GExactAuxDegree.degree N * N.size := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hSzLe)
    split_ifs
    · omega
    · dsimp only
      have hs := hSeekLe
        (fun n => if Wave3GExactAuxAlphabet.enough
          (cf.numerator * (Wave3GExactAuxDegree.degree N * N.size.size))
          (cf.denominator * n) = true then 1 else 0)
        0 (3 * (Wave3GExactAuxDegree.degree N * N.size.size)).size
        0 (3 * (Wave3GExactAuxDegree.degree N * N.size.size)) (Nat.zero_le _)
      omega
  have hBaseCutSz : ∀ cf : ScaleBandJobCm.Coefficient,
      Rate 0 (fun N (_ : X N) => (cf.cutoff N).size) := by
    intro cf
    refine (((c 4).left timeBits_rate).add (c 4)).mono ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N _ _
    unfold ScaleBandJobCm.Coefficient.cutoff ScheduledThresholdCm.cutoff
    have hle := ScheduledThresholdCm.exponent_le N cf.numerator cf.denominator cf.positive cf.bounded
    have hsize : (2 ^ ScheduledThresholdCm.exponent N cf.numerator cf.denominator).size ≤
        ScheduledThresholdCm.exponent N cf.numerator cf.denominator + 1 :=
      Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    omega
  have hSpecJobTreeW : ∀ sp : ScaleBandJobCm.Spec,
      Rate 0 (fun N x => width (RuntimeBandJobFramesCm.Job.tree (ExactAuxJobCodecCm.job (pOf N x).numeric sp))) := by
    intro sp
    have hLo := num_width_rate (hAlphSz sp.targetLower)
    have hHi := num_width_rate (hAlphSz sp.targetUpper)
    have hHt := num_width_rate hMGrpSz
    have hSrc := num_width_rate (hAlphSz sp.sourceSpan)
    have hBlk := num_width_rate (hAlphSz sp.bulkSpan)
    have hRat := num_width_rate (hAlphSz sp.rational)
    have hALo := num_width_rate (hAlphSz sp.algebraicLower)
    have hAHi := num_width_rate (hAlphSz sp.algebraicUpper)
    have hBs := num_width_rate (hBaseCutSz sp.base)
    have hFast : Rate 0 (fun N (_ : X N) => width (T.bit sp.fast)) := c (width (T.bit sp.fast))
    exact pair_width_rate (pair_width_rate hLo hHi)
      (pair_width_rate hHt (pair_width_rate hSrc (pair_width_rate hBlk
        (pair_width_rate hRat (pair_width_rate hALo (pair_width_rate hAHi (pair_width_rate hBs hFast)))))))
  have hJobsW : ∀ xs : List ScaleBandJobCm.Spec,
      Rate 0 (fun N x => width (RuntimeBandJobFramesCm.jobs (ExactAuxJobListCm.jobs (pOf N x).numeric xs))) := by
    intro xs
    induction xs with
    | nil => exact c (width T.nil)
    | cons sp tl ih => exact pair_width_rate (hSpecJobTreeW sp) ih
  have hEncW : Rate 0 (fun N x => width (ExactAuxJobListCm.encoded (pOf N x).numeric column.descending)) :=
    hJobsW column.descending
  have hOutW : Rate 0 (fun N x => width (ExactAuxJobListCm.output (pOf N x).numeric (pOf N x).bands)) :=
    pair_width_rate (num_width_rate bits) hEncW
  have hVisits : Rate 0 (fun N x => ExactAuxJobListCm.visits (pOf N x).numeric (pOf N x).bands) := by
    unfold ExactAuxJobListCm.visits ExactAuxJobListCm.item ExactAuxJobCodecCm.charge
    exact ((c column.descending.length).left (((hInW.add (c 2)).pow _).add (c 32))).add (c 20)
  have hBill1 := bill_rate ExactAuxJobListCm.program
    (fun N x => ExactAuxJobListCm.input (pOf N x).numeric (pOf N x).bands)
    (fun N x => ExactAuxJobListCm.output (pOf N x).numeric (pOf N x).bands)
    (fun _ _ => false)
    (fun N x => ExactAuxJobListCm.visits (pOf N x).numeric (pOf N x).bands)
    hInW hOutW hVisits
  have hBill2 := bill_rate (RunBandPlanCm.select [true])
    (fun N x => ExactAuxJobListCm.output (pOf N x).numeric (pOf N x).bands)
    (fun N x => RunBandPlanCm.jobs (ExactAuxJobListCm.jobs (pOf N x).numeric (pOf N x).bands))
    (fun _ _ => false)
    (fun _ _ => RunBandPlanCm.selectFee [true])
    hOutW hEncW (c (RunBandPlanCm.selectFee [true]))
  have hFramesFee : Rate 0 (fun N x =>
      RuntimeBandJobFramesCm.fee (ExactAuxJobListCm.jobs (pOf N x).numeric (pOf N x).bands)) := by
    refine (((c 16).left hEncW).add ((c (60 * column.descending.length + 60)))).mono
      (Eventually.of_forall fun N x => ?_)
    have hGen : ∀ js : List Job,
        RuntimeBandJobFramesCm.rowsFee js + (CorrectedRuntimeBandQueueCm.schedule js).length ≤
          16 * width (RuntimeBandJobFramesCm.jobs js) + 60 * js.length := by
      intro js
      induction js with
      | nil => simp [RuntimeBandJobFramesCm.rowsFee, CorrectedRuntimeBandQueueCm.schedule]
      | cons j tl ih =>
        have hRowsStep : RuntimeBandJobFramesCm.rowsFee (j :: tl) =
            RuntimeBandJobFramesCm.rowFee j + RuntimeBandJobFramesCm.rowsFee tl := rfl
        have hSchedStep : (CorrectedRuntimeBandQueueCm.schedule (j :: tl)).length =
            (CorrectedRuntimeBandQueueCm.Job.frame j).length +
              (CorrectedRuntimeBandQueueCm.schedule tl).length := by
          unfold CorrectedRuntimeBandQueueCm.schedule
          rw [List.flatMap_cons, List.length_append]
        have hJobsStep : width (RuntimeBandJobFramesCm.jobs (j :: tl)) =
            width (RuntimeBandJobFramesCm.Job.tree j) + width (RuntimeBandJobFramesCm.jobs tl) + 1 := by
          change width (T.pair (RuntimeBandJobFramesCm.Job.tree j) (RuntimeBandJobFramesCm.jobs tl)) = _
          rw [TreeIO.pair_width]
        rw [hRowsStep, hSchedStep, hJobsStep, List.length_cons]
        have hOne : RuntimeBandJobFramesCm.rowFee j + (CorrectedRuntimeBandQueueCm.Job.frame j).length ≤
            16 * width (RuntimeBandJobFramesCm.Job.tree j) + 60 := by
          unfold RuntimeBandJobFramesCm.rowFee RuntimeBandJobFramesCm.Job.tree
            CorrectedRuntimeBandQueueCm.Job.frame CorrectedRuntimeBandQueueCm.Job.context
            BitTape.Packing.Survey.state BitTape.Packing.segment
          simp only [List.length_append, TreeIO.tape_len, TreeIO.pair_width, List.length_singleton]
          have h0 : width (num 0) ≤ 5 := by decide
          omega
        omega
    unfold RuntimeBandJobFramesCm.fee
    have h1 := hGen (ExactAuxJobListCm.jobs (pOf N x).numeric (pOf N x).bands)
    have hL : (ExactAuxJobListCm.jobs (pOf N x).numeric (pOf N x).bands).length = column.descending.length :=
      List.length_map _
    have hEncEq : width (ExactAuxJobListCm.encoded (pOf N x).numeric column.descending) =
        width (RuntimeBandJobFramesCm.jobs (ExactAuxJobListCm.jobs (pOf N x).numeric (pOf N x).bands)) := rfl
    rw [hL] at h1
    rw [hEncEq]
    omega
  have hReadFee : Rate 0 (fun N x =>
      CorrectedRuntimeBandQueueCm.readFee
        ((ExactAuxJobListCm.jobs (pOf N x).numeric (pOf N x).bands).headD
          ⟨0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, false⟩⟩)) := by
    refine (((c 8).left hEncW).add (c 400)).mono (Eventually.of_forall fun N x => ?_)
    have hEncEq : width (ExactAuxJobListCm.encoded (pOf N x).numeric column.descending) =
        width (RuntimeBandJobFramesCm.jobs (ExactAuxJobListCm.jobs (pOf N x).numeric (pOf N x).bands)) := rfl
    rw [hEncEq]
    cases hJ : ExactAuxJobListCm.jobs (pOf N x).numeric (pOf N x).bands with
    | nil =>
      dsimp only [List.headD]
      unfold CorrectedRuntimeBandQueueCm.readFee CorrectedRuntimeBandQueueCm.Job.context
        BitTape.Packing.Survey.state BandLowerDependenciesCm.bounds CompactSourceTemplateCm.Window.tree
      dsimp only [T.right]
      simp only [TreeIO.pair_width]
      have h0 : width (num 0) ≤ 5 := by decide
      have hb : width (T.bit false) ≤ 3 := by decide
      omega
    | cons j tl =>
      dsimp only [List.headD]
      have hJW : width (BandLowerDependenciesCm.bounds j.lower j.upper) + width j.band.tree.right ≤
          width (RuntimeBandJobFramesCm.jobs (j :: tl)) := by
        change _ ≤ width (T.pair (RuntimeBandJobFramesCm.Job.tree j) (RuntimeBandJobFramesCm.jobs tl))
        unfold RuntimeBandJobFramesCm.Job.tree
        simp only [TreeIO.pair_width]
        omega
      unfold CorrectedRuntimeBandQueueCm.readFee CorrectedRuntimeBandQueueCm.Job.context
        BitTape.Packing.Survey.state
      simp only [TreeIO.pair_width]
      have h0 : width (num 0) ≤ 5 := by decide
      omega
  have hRunFee : Rate 0 (fun N x =>
      RunBandPlanCm.fee [true] (ExactAuxJobListCm.output (pOf N x).numeric (pOf N x).bands)
        (ExactAuxJobListCm.jobs (pOf N x).numeric (pOf N x).bands)) := by
    unfold RunBandPlanCm.fee
    exact (((((c 3).left hOutW).add (c 7)).add hBill2).add (c 1)).add (hFramesFee.add (c 2))
  have hPlanFee : Rate 0 (fun N x => ExactAuxPlanMountCm.fee (pOf N x)) := by
    unfold ExactAuxPlanMountCm.fee
    exact ((((c 2).add hBill1).add (c 1)).add hRunFee)
  simp only [TreeIO.tape_len]
  exact ((((((c 3).left hInW).add (c 5)).add hPlanFee).add (c 1)).add (hOutW.add (c 3))).add hReadFee |>.mono
    (Eventually.of_forall fun N x => by
      dsimp only [pOf]
      have hInitEq : (CofinalAuxInputCm.output (stockAuxPlan column margin N (posOf N x))).left =
          ExactAuxJobListCm.input (stockAuxPlan column margin N (posOf N x)).numeric
            (stockAuxPlan column margin N (posOf N x)).bands := rfl
      rw [hInitEq]
      omega)

private theorem cast_record_list_len {N₁ N₂ : ℕ} (h : N₁ = N₂) (xs : List (Record N₁)) :
    (h ▸ xs).length = xs.length := by
  subst h; rfl

private theorem cast_reachedRow_list_len {N₁ N₂ : ℕ} (h : N₁ = N₂) (xs : List (ReachedRow N₁)) :
    (h ▸ xs).length = xs.length := by
  subst h; rfl

private theorem cast_batch_mainFrame_len {N₁ N₂ : ℕ} (h : N₁ = N₂) (lo hi : ℕ) (xs : List (Record N₁)) :
    (batch (HistoryDemandSurveyCm.mainFrame lo hi) (h ▸ xs)).length =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) xs).length := by
  subst h; rfl

private theorem cast_batch_output_len {N₁ N₂ : ℕ} (h : N₁ = N₂) (lo hi : ℕ) (xs : List (ReachedRow N₁)) :
    (batch (ReachedRow.output 0 lo hi) (h ▸ xs)).length =
      (batch (ReachedRow.output 0 lo hi) xs).length := by
  subst h; rfl

private theorem cast_batch_receipt_len {N₁ N₂ : ℕ} (h : N₁ = N₂) (lo hi : ℕ) (xs : List (ReachedRow N₁)) :
    (batch (ReachedRow.receipt lo hi) (h ▸ xs)).length =
      (batch (ReachedRow.receipt lo hi) xs).length := by
  subst h; rfl

private theorem cast_trim_work_eq {N₁ N₂ : ℕ} (h : N₁ = N₂)
    (m : Store Tape Cell) (lo hi M minRows : ℕ)
    (rs : List (Record N₁)) (ss : List (ReachedRow N₁)) :
    CofinalOversampleMainTrimCm.work m lo hi M minRows (h ▸ rs) (h ▸ ss) =
      CofinalOversampleMainTrimCm.work m lo hi M minRows rs ss := by
  subst h; rfl

private theorem stockAuxPlan_eq_of_eq {N₁ N₂ : ℕ} (h : N₁ = N₂)
    (column : Parameters) (margin : ℚ) (p₁ : 0 < N₁) (p₂ : 0 < N₂) :
    stockAuxPlan column margin N₁ p₁ = stockAuxPlan column margin N₂ p₂ := by
  subst h; rfl

/-- Complete `Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2)` proof for `fibreWPrepCap` across
ALL fibre screen histories `hT`! -/
theorem fibreWPrepCap_rate
    {X : ℕ → Type}
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (z margin : ℚ) (kClock : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (hPrivLo : (19 / 20 : ℝ) ≤ (B privateRates : ℝ))
    (privateSlack : value privateRates.slack = z)
    (uOf vOf : Cost X)
    (hu : ∀ N x, Fact (2 < uOf N x))
    (hv : ∀ N x, Fact (2 < vOf N x))
    (huv : ∀ N x, uOf N x * vOf N x = N)
    (oddOf : ∀ N x, Odd (uOf N x * vOf N x))
    (posOf : ∀ N x, 0 < uOf N x * vOf N x)
    (sOf : ∀ N (x : X N), @ConcreteSetup rh grh column privateRates margin kClock
      (uOf N x) (vOf N x) (hu N x) (hv N x) (oddOf N x) (posOf N x))
    (xOf : ∀ N (x : X N), Seeded (Classes (uOf N x) (vOf N x))
      (raw (uOf N x * vOf N x) (B privateRates) (ζ privateRates))
      ((sOf N x).toAdmitted.before + (sOf N x).toAdmitted.fresh))
    (hAOf : ∀ N, X N → History)
    (afterAOf : ∀ N, X N → List Bool)
    (setupOf : ∀ N (x : X N),
      @SetupOpened rh grh (uOf N x) (vOf N x) (hu N x) (hv N x) ⟨(posOf N x).ne'⟩
        column (B privateRates) (ζ privateRates)
        (sOf N x).toAdmitted.before (sOf N x).toAdmitted.fresh (xOf N x) (hAOf N x) (afterAOf N x))
    (wFirst wGrouped wPrelude wFeed : Cost X)
    (st1Of : ∀ N (x : X N),
      @Stage1BridgeData rh grh column privateRates margin kClock (uOf N x) (vOf N x)
        (hu N x) (hv N x) (oddOf N x) (posOf N x) (sOf N x) (xOf N x) (hAOf N x) (afterAOf N x)
        (setupOf N x) (wFirst N x) (wGrouped N x) (wPrelude N x) (wFeed N x))
    (_hqId : ∀ N x, (st1Of N x).qSplit = splitQuery column privateRates margin (uOf N x * vOf N x) (posOf N x))
    (hpId : ∀ N x, (st1Of N x).pStock = stockAuxPlan column margin (uOf N x * vOf N x) (posOf N x))
    (lo hi M minRows : Cost X)
    (rowsTOf : ∀ N (x : X N), List (Row (st1Of N x).qSplit.N))
    (numberedAOf : ∀ N (x : X N), List (Record (st1Of N x).qSplit.N))
    (hTOf : ∀ N, X N → History)
    (drawsOf : ∀ N (x : X N),
      Fin (raw (uOf N x * vOf N x) (B privateRates) (ζ privateRates)) → Classes (uOf N x) (vOf N x))
    (coinsOf afterHOf : ∀ N, X N → List Bool)
    (hReadTOf : ∀ N (x : X N),
      letI := hu N x
      letI := hv N x
      (screens rh (Link1AcceptedClosure.production_character_grh grh)
        (classEquiv.symm (xOf N x).1)
        (fun i => classEquiv.symm (drawsOf N x i))
        empty).read (coinsOf N x) =
      some (CofinalIdealPrivatePrefixCm.Result.complete (hTOf N x), afterHOf N x))
    (hFirst : Rate (15 / 8) wFirst)
    (hGrouped : Rate (15 / 8) wGrouped)
    (hPrelude : Rate (15 / 8) wPrelude)
    (hLo : Rate 0 (fun N x => (lo N x).size))
    (hHi : Rate 0 (fun N x => (hi N x).size))
    (hM : Rate 0 M)
    (hMin : Rate (B privateRates) minRows)
    (hKeyW : Rate 0 (fun N x => width (st1Of N x).aKey.key))
    (hSavedW : Rate 0 (fun N x => width (ProbePlanNumbersCm.saved (st1Of N x).qSplit)))
    (hRowsLen : Rate ((B privateRates : ℝ) + (z : ℝ) / 2) (fun N x => (rowsTOf N x).length))
    (hNumLen : ∀ N x, (numberedAOf N x).length = (rowsTOf N x).length)
    (hFrameW : ∀ N x, ∀ r ∈ numberedAOf N x, width (HistoryDemandSurveyCm.mainFrame (lo N x) (hi N x) r) ≤ M N x)
    (hOutW : ∀ N x, ∀ r ∈ canonicalCompleted0 (rowsTOf N x) (numberedAOf N x),
      (Packing.segment (r.output 0 (lo N x) (hi N x))).length ≤ M N x + 1 ∧
      (Packing.segment (r.receipt (lo N x) (hi N x))).length ≤ M N x + 1) :
    Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) (fun N x =>
      @fibreWPrepCap rh grh column privateRates margin kClock
        (wFirst N x) (wGrouped N x) (wPrelude N x) (wFeed N x)
        (uOf N x) (vOf N x) (hu N x) (hv N x) (oddOf N x) (posOf N x)
        (sOf N x) (xOf N x) (hAOf N x) (afterAOf N x) (setupOf N x) (st1Of N x)
        (lo N x) (hi N x) (M N x) (minRows N x) (rowsTOf N x) (numberedAOf N x) (hTOf N x)) := by
  let a : ℝ := 2 * (B privateRates : ℝ) + (z : ℝ) / 2
  let bPre : ℝ := (B privateRates : ℝ) + (z : ℝ) / 2
  have hZetaEq : (ζ privateRates : ℝ) = (z : ℝ) := by
    change (value privateRates.slack : ℝ) = (z : ℝ); rw [privateSlack]
  have hZetaPos : (0 : ℝ) < ζ privateRates := by linarith
  have hZetaSmall : (ζ privateRates : ℝ) ≤ 1 / 4000 := by linarith
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith
  have hbPreA : bPre ≤ a := by dsimp only [bPre, a]; linarith
  have hba : (B privateRates : ℝ) ≤ a := by dsimp only [a]; linarith
  have h158 : (15 / 8 : ℝ) ≤ a := by dsimp only [a]; linarith
  have hRawA : (Wave3GPrivateTenCenteredVisit.rawRate (B privateRates) (ζ privateRates) : ℝ) ≤ a := by
    unfold Wave3GPrivateTenCenteredVisit.rawRate; push_cast; dsimp only [a]; linarith
  let c := Rate.c (X := X)
  let bits := Rate.bits (X := X)
  -- Uniform `Rate a` envelope `E_all` bounding EVERY port of `mRec0T` and `mTrim0T`!
  have hSrcEnv : Rate a (fun N (_ : X N) => Wave3GConcretePrivMaxRateCm.sourceEnvelope kClock N) :=
    (Wave3GConcretePrivMaxRateCm.sourceEnvelope_rate (X := X) kClock).widen ha0
  have hPrivEnv : Rate a (fun N (_ : X N) =>
      Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin kClock N) :=
    (Wave3GConcretePrivMaxRateCm.privEnvelope_rate (X := X) column privateRates margin kClock
      hPrivLo hZetaPos hZetaSmall).widen hRawA
  have hEpre : Rate a (fun N x =>
      Wave3GConcretePrivMaxRateCm.sourceEnvelope kClock N +
      Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin kClock N +
      wFirst N x + wGrouped N x + wPrelude N x) :=
    (((hSrcEnv.add hPrivEnv).add (hFirst.widen h158)).add (hGrouped.widen h158)).add (hPrelude.widen h158)
  have hBoundsW : Rate 0 (fun N x => width (BandLowerDependenciesCm.bounds (lo N x) (hi N x))) :=
    pair_width_rate (num_width_rate hLo) (num_width_rate hHi)
  have hCtxW : Rate 0 (fun N x => width (CappedPrivateDescendantWalkCm.context
      (st1Of N x).qSplit.N (lo N x) (hi N x) (st1Of N x).aKey.key (rowsTOf N x).length)) := by
    have hqNBits : Rate 0 (fun N x => (st1Of N x).qSplit.N.size) :=
      bits.mono (Eventually.of_forall fun N x => by rw [(st1Of N x).hqN, huv N x])
    exact pair_width_rate (num_width_rate hqNBits)
      (pair_width_rate (pair_width_rate (num_width_rate hRowsLen.size) hKeyW) hBoundsW)
  have hBatchCap : Rate bPre (fun N x => (rowsTOf N x).length * (M N x + 1)) :=
    hRowsLen.right (hM.add (c 1))
  let E_all : Cost X := fun N x =>
    (Wave3GConcretePrivMaxRateCm.sourceEnvelope kClock N +
      Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin kClock N +
      wFirst N x + wGrouped N x + wPrelude N x) +
    (rowsTOf N x).length * (M N x + 1) +
    width (CappedPrivateDescendantWalkCm.context
      (st1Of N x).qSplit.N (lo N x) (hi N x) (st1Of N x).aKey.key (rowsTOf N x).length) +
    width (st1Of N x).aKey.key +
    width (BandLowerDependenciesCm.bounds (lo N x) (hi N x)) + 10
  have hEall : Rate a E_all :=
    ((((hEpre.add (hBatchCap.widen hbPreA)).add (hCtxW.widen ha0)).add (hKeyW.widen ha0)).add
      (hBoundsW.widen ha0)).add ((c 10).widen ha0)
  -- Show EVERY port of `mRec0T` and `mTrim0T` has length `≤ E_all N x`!
  have hPortsLe : ∀ N (x : X N),
      let st1 := st1Of N x
      let completed0T := canonicalCompleted0 (rowsTOf N x) (numberedAOf N x)
      let outPreludeT := st1.outPreludeOf (hTOf N x)
      let outPreludeT' := clearSourceD outPreludeT
      let outMain0T := CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore outPreludeT' st1.qSplit.N (lo N x) (hi N x) (rowsTOf N x).length
          st1.aKey.key (batch (ReachedRow.output 0 (lo N x) (hi N x)) completed0T).reverse)
        (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds (lo N x) (hi N x)))
      let mS0T := overlay CofinalWinningDriverCm.main
        (searchStart (source privateRates kClock (posOf N x))) outMain0T
      let mRec0T := overlay receipt mS0T
        (CofinalMainReceiptMountCm.installed (fun p => mS0T (.inr p))
          (batch (ReachedRow.receipt (lo N x) (hi N x)) completed0T).reverse)
      let picked0T := ((completed0T.zip (MainOutcomeBitsCm.flags (numberedAOf N x))).filter Prod.snd).take
        (2 * minRows N x)
      let newSigned0T := (batch (ReachedRow.output 0 (lo N x) (hi N x) ∘ Prod.fst) picked0T).reverse
      let newReceipt0T := (batch (ReachedRow.receipt (lo N x) (hi N x) ∘ Prod.fst) picked0T).reverse
      let mTrim0T := CofinalOversampleMainTrimCm.installed mRec0T newSigned0T newReceipt0T
      (batch (HistoryDemandSurveyCm.mainFrame (lo N x) (hi N x)) (numberedAOf N x)).length ≤
        (rowsTOf N x).length * (M N x + 1) ∧
      (batch (ReachedRow.output 0 (lo N x) (hi N x)) completed0T).length ≤
        (rowsTOf N x).length * (M N x + 1) ∧
      (batch (ReachedRow.receipt (lo N x) (hi N x)) completed0T).length ≤
        (rowsTOf N x).length * (M N x + 1) ∧
      (∀ p : Tape, (mRec0T p).length ≤ E_all N x) ∧
      (∀ p : Tape, (mTrim0T p).length ≤ E_all N x) := by
    intro N x st1 completed0T outPreludeT outPreludeT' outMain0T mS0T mRec0T picked0T newSigned0T newReceipt0T mTrim0T
    letI := hu N x; letI := hv N x
    have hCompLen : completed0T.length = (rowsTOf N x).length := by
      dsimp only [completed0T, canonicalCompleted0]
      rw [List.length_zipWith, hNumLen N x, min_self]
    have hSegBatch : ∀ {α : Type} (g : α → T) (xs : List α) (B0 : ℕ),
        (∀ y ∈ xs, (Packing.segment (g y)).length ≤ B0) →
        (batch g xs).length ≤ xs.length * B0 := by
      intro α g xs B0 hg
      induction xs with
      | nil => simp [batch]
      | cons y tl ih =>
        simp only [batch, List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul] at ih ⊢
        have h1 := hg y List.mem_cons_self
        have h2 := ih (fun z hz => hg z (List.mem_cons_of_mem _ hz))
        omega
    have hBFrame : (batch (HistoryDemandSurveyCm.mainFrame (lo N x) (hi N x)) (numberedAOf N x)).length ≤
        (rowsTOf N x).length * (M N x + 1) := by
      rw [← hNumLen N x]
      exact batch_length _ (numberedAOf N x) (hFrameW N x)
    have hBOut : (batch (ReachedRow.output 0 (lo N x) (hi N x)) completed0T).length ≤
        (rowsTOf N x).length * (M N x + 1) := by
      rw [← hCompLen]
      exact hSegBatch _ completed0T (M N x + 1) (fun r hr => (hOutW N x r hr).1)
    have hBRcp : (batch (ReachedRow.receipt (lo N x) (hi N x)) completed0T).length ≤
        (rowsTOf N x).length * (M N x + 1) := by
      rw [← hCompLen]
      exact hSegBatch _ completed0T (M N x + 1) (fun r hr => (hOutW N x r hr).2)
    have hPrePorts := (outPrelude_all_ports_le st1 (hReadTOf N x)).2
    have hStartLe : Wave3GConcreteRunsFromLandingCm.startMaxLen
        (source privateRates kClock (posOf N x)) ≤ E_all N x := by
      have h1 := Wave3GConcretePrivMaxRateCm.source_startMaxLen_le privateRates kClock (posOf N x)
      rw [huv N x] at h1
      dsimp only [E_all]; omega
    have hOutMainPorts : ∀ q, (outMain0T q).length ≤ E_all N x := by
      intro q
      rcases q with (qCof | (qReg | qUnit)) | (qCfg | qPair)
      · have h1 := hPrePorts qCof; rw [huv N x] at h1; dsimp only [outMain0T, st1, E_all]; exact h1.trans (by omega)
      · by_cases hCtx : qReg = .ctx
        · subst hCtx
          change (tape (CappedPrivateDescendantWalkCm.context st1.qSplit.N (lo N x) (hi N x)
            st1.aKey.key (rowsTOf N x).length)).length ≤ E_all N x
          rw [TreeIO.tape_len]; dsimp only [st1, E_all]; omega
        · by_cases hRev : qReg = .rev
          · subst hRev
            change (batch (ReachedRow.output 0 (lo N x) (hi N x)) completed0T).reverse.length ≤ E_all N x
            rw [List.length_reverse]; dsimp only [st1, E_all]; omega
          · cases qReg <;> first
              | exact (hCtx rfl).elim
              | exact (hRev rfl).elim
              | simp [outMain0T, CofinalMainSignedContextCm.bank, CofinalMainSignedMountCm.finishStore,
                  CofinalMainSignedMountCm.readyStore, CofinalMainSignedMountCm.bank,
                  BitTape.Packing.Queue.place, BitTape.Packing.Queue.mem]
      · cases qUnit; simp [outMain0T, CofinalMainSignedContextCm.bank, CofinalMainSignedMountCm.finishStore,
          CofinalMainSignedMountCm.readyStore, CofinalMainSignedMountCm.bank]
      · cases qCfg with
        | key => change (tape st1.aKey.key).length ≤ E_all N x; rw [TreeIO.tape_len]; dsimp only [st1, E_all]; omega
        | bounds =>
          change (tape (BandLowerDependenciesCm.bounds (lo N x) (hi N x))).length ≤ E_all N x
          rw [TreeIO.tape_len]; dsimp only [st1, E_all]; omega
      · simp [outMain0T, CofinalMainSignedContextCm.bank]
    have hMS0Ports : ∀ p : Tape, (mS0T p).length ≤ E_all N x :=
      Wave3GConcreteRunsFromLandingCm.overlay_len_le _ _ _ (E_all N x)
        (fun p => ((Wave3GConcreteRunsFromLandingCm.start_tapes_le _).1 p).trans hStartLe) hOutMainPorts
    have hRec0Ports : ∀ p : Tape, (mRec0T p).length ≤ E_all N x :=
      Wave3GConcreteRunsFromLandingCm.overlay_len_le _ _ _ (E_all N x) hMS0Ports (fun pR => by
        dsimp only [CofinalMainReceiptMountCm.installed]
        split_ifs
        · rw [List.length_reverse]; dsimp only [E_all]; omega
        · exact hMS0Ports (.inr pR))
    have hSubPicked : (picked0T.map Prod.fst).Sublist completed0T :=
      Wave3GConcreteTrimmedAlignmentCm.trimmed_sublist completed0T (MainOutcomeBitsCm.flags (numberedAOf N x))
        (2 * minRows N x)
    have hNewSgnLe : newSigned0T.length ≤ E_all N x := by
      dsimp only [newSigned0T]
      rw [List.length_reverse]
      have h1 : batch (ReachedRow.output 0 (lo N x) (hi N x) ∘ Prod.fst) picked0T =
          batch (ReachedRow.output 0 (lo N x) (hi N x)) (picked0T.map Prod.fst) := by
        unfold batch; rw [List.flatMap_map]; rfl
      rw [h1]
      have h2 := hSegBatch _ (picked0T.map Prod.fst) (M N x + 1)
        (fun r hr => (hOutW N x r (hSubPicked.subset hr)).1)
      have h3 := Nat.mul_le_mul_right (M N x + 1) hSubPicked.length_le
      rw [hCompLen] at h3
      dsimp only [E_all]; omega
    have hNewRcpLe : newReceipt0T.length ≤ E_all N x := by
      dsimp only [newReceipt0T]
      rw [List.length_reverse]
      have h1 : batch (ReachedRow.receipt (lo N x) (hi N x) ∘ Prod.fst) picked0T =
          batch (ReachedRow.receipt (lo N x) (hi N x)) (picked0T.map Prod.fst) := by
        unfold batch; rw [List.flatMap_map]; rfl
      rw [h1]
      have h2 := hSegBatch _ (picked0T.map Prod.fst) (M N x + 1)
        (fun r hr => (hOutW N x r (hSubPicked.subset hr)).2)
      have h3 := Nat.mul_le_mul_right (M N x + 1) hSubPicked.length_le
      rw [hCompLen] at h3
      dsimp only [E_all]; omega
    have hTrim0Ports : ∀ p : Tape, (mTrim0T p).length ≤ E_all N x := by
      intro p
      dsimp only [mTrim0T, CofinalOversampleMainTrimCm.installed]
      split_ifs
      · exact hNewSgnLe
      · exact hNewRcpLe
      · exact hRec0Ports p
    exact ⟨hBFrame, hBOut, hBRcp, hRec0Ports, hTrim0Ports⟩
  -- Now prove `Rate a` on every component of `fibreWPrepCap`: `wTrim`, `feeA`, `feeB`, `feeC`, `surveyWork`, `wPrep`!
  have hWTrim : Rate a (fun N x =>
      let st1 := st1Of N x
      let completed0T := canonicalCompleted0 (rowsTOf N x) (numberedAOf N x)
      let outPreludeT' := clearSourceD (st1.outPreludeOf (hTOf N x))
      let outMain0T := CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore outPreludeT' st1.qSplit.N (lo N x) (hi N x) (rowsTOf N x).length
          st1.aKey.key (batch (ReachedRow.output 0 (lo N x) (hi N x)) completed0T).reverse)
        (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds (lo N x) (hi N x)))
      let mS0T := overlay CofinalWinningDriverCm.main
        (searchStart (source privateRates kClock (posOf N x))) outMain0T
      let mRec0T := overlay receipt mS0T
        (CofinalMainReceiptMountCm.installed (fun p => mS0T (.inr p))
          (batch (ReachedRow.receipt (lo N x) (hi N x)) completed0T).reverse)
      CofinalOversampleMainTrimCm.work mRec0T (lo N x) (hi N x) (M N x) (minRows N x)
        (numberedAOf N x) completed0T) := by
    have hqEqN : ∀ N x, (st1Of N x).qSplit.N = N := fun N x => (st1Of N x).hqN.trans (huv N x)
    let rsCast : ∀ N, X N → List (Record N) := fun N x => hqEqN N x ▸ numberedAOf N x
    let ssCast : ∀ N, X N → List (ReachedRow N) :=
      fun N x => hqEqN N x ▸ canonicalCompleted0 (rowsTOf N x) (numberedAOf N x)
    let mRecOf : ∀ N, X N → Store Tape Cell := fun N x =>
      let st1 := st1Of N x
      let completed0T := canonicalCompleted0 (rowsTOf N x) (numberedAOf N x)
      let outPreludeT' := clearSourceD (st1.outPreludeOf (hTOf N x))
      let outMain0T := CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore outPreludeT' st1.qSplit.N (lo N x) (hi N x) (rowsTOf N x).length
          st1.aKey.key (batch (ReachedRow.output 0 (lo N x) (hi N x)) completed0T).reverse)
        (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds (lo N x) (hi N x)))
      let mS0T := overlay CofinalWinningDriverCm.main
        (searchStart (source privateRates kClock (posOf N x))) outMain0T
      overlay receipt mS0T
        (CofinalMainReceiptMountCm.installed (fun p => mS0T (.inr p))
          (batch (ReachedRow.receipt (lo N x) (hi N x)) completed0T).reverse)
    have hRawR : Rate a (fun N x => (batch (HistoryDemandSurveyCm.mainFrame (lo N x) (hi N x)) (rsCast N x)).length) :=
      (hBatchCap.widen hbPreA).mono (Eventually.of_forall fun N x => by
        dsimp only [rsCast]
        rw [cast_batch_mainFrame_len]
        exact (hPortsLe N x).1)
    have hSgnR : Rate a (fun N x => (batch (ReachedRow.output 0 (lo N x) (hi N x)) (ssCast N x)).length) :=
      (hBatchCap.widen hbPreA).mono (Eventually.of_forall fun N x => by
        dsimp only [ssCast]
        rw [cast_batch_output_len]
        exact (hPortsLe N x).2.1)
    have hRcpR : Rate a (fun N x => (batch (ReachedRow.receipt (lo N x) (hi N x)) (ssCast N x)).length) :=
      (hBatchCap.widen hbPreA).mono (Eventually.of_forall fun N x => by
        dsimp only [ssCast]
        rw [cast_batch_receipt_len]
        exact (hPortsLe N x).2.2.1)
    have hRsLenR : Rate a (fun N x => (rsCast N x).length) :=
      (hRowsLen.widen hbPreA).mono (Eventually.of_forall fun N x => by
        dsimp only [rsCast]
        rw [cast_record_list_len, hNumLen N x])
    have hSsLenR : Rate a (fun N x => (ssCast N x).length) :=
      (hRowsLen.widen hbPreA).mono (Eventually.of_forall fun N x => by
        dsimp only [ssCast]
        rw [cast_reachedRow_list_len]
        dsimp only [canonicalCompleted0]
        rw [List.length_zipWith, hNumLen N x, min_self])
    have hOld1 : Rate a (fun N x => (mRecOf N x CofinalOversampleMainTrimCm.driverSignedAt).length) :=
      hEall.mono (Eventually.of_forall fun N x => (hPortsLe N x).2.2.2.1 _)
    have hOld2 : Rate a (fun N x => (mRecOf N x CofinalOversampleMainTrimCm.driverHistoryAt).length) :=
      hEall.mono (Eventually.of_forall fun N x => (hPortsLe N x).2.2.2.1 _)
    have hOld3 : Rate a (fun N x => (mRecOf N x CofinalOversampleMainTrimCm.driverWideAt).length) :=
      hEall.mono (Eventually.of_forall fun N x => (hPortsLe N x).2.2.2.1 _)
    have hBase := Wave3GConcreteStages23ExecCm.stage2_trim_work_rate mRecOf lo hi M minRows rsCast ssCast
      (hMin.widen hba) hRawR hSgnR hRcpR hRsLenR hSsLenR hOld1 hOld2 hOld3 hM
    refine hBase.mono (Eventually.of_forall fun N x => ?_)
    dsimp only [rsCast, ssCast, mRecOf]
    rw [cast_trim_work_eq]
  have hFeeA : Rate a (fun N x =>
      let st1 := st1Of N x
      let completed0T := canonicalCompleted0 (rowsTOf N x) (numberedAOf N x)
      let outPreludeT' := clearSourceD (st1.outPreludeOf (hTOf N x))
      let outMain0T := CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore outPreludeT' st1.qSplit.N (lo N x) (hi N x) (rowsTOf N x).length
          st1.aKey.key (batch (ReachedRow.output 0 (lo N x) (hi N x)) completed0T).reverse)
        (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds (lo N x) (hi N x)))
      let mS0T := overlay CofinalWinningDriverCm.main
        (searchStart (source privateRates kClock (posOf N x))) outMain0T
      let mRec0T := overlay receipt mS0T
        (CofinalMainReceiptMountCm.installed (fun p => mS0T (.inr p))
          (batch (ReachedRow.receipt (lo N x) (hi N x)) completed0T).reverse)
      let picked0T := ((completed0T.zip (MainOutcomeBitsCm.flags (numberedAOf N x))).filter Prod.snd).take
        (2 * minRows N x)
      let newSigned0T := (batch (ReachedRow.output 0 (lo N x) (hi N x) ∘ Prod.fst) picked0T).reverse
      let newReceipt0T := (batch (ReachedRow.receipt (lo N x) (hi N x) ∘ Prod.fst) picked0T).reverse
      let mTrim0T := CofinalOversampleMainTrimCm.installed mRec0T newSigned0T newReceipt0T
      InstalledSetupCopyCm.fee (CofinalHistoryResidentMountCm.view mTrim0T) + 1 +
      InstalledSetupCopyCm.fee (CofinalHistoryResidentMountCm.view mTrim0T)) := by
    let K_all : ℕ := all.length
    refine (((c (6 * K_all)).left hEall).add ((c (10 * K_all + 10)).widen ha0)).mono
      (Eventually.of_forall fun N x => ?_)
    have hPort := (hPortsLe N x).2.2.2.2
    have hFeeLe : ∀ (v : CofinalHistoryResidentMountCm.Setup → List Cell) (ls : List CofinalHistoryResidentMountCm.Setup),
        (∀ i, (v i).length ≤ E_all N x) →
        feeList v ls ≤ ls.length * (3 * E_all N x + 5) + 1 := by
      intro v ls hv
      induction ls with
      | nil => simp [feeList]
      | cons i tl ih =>
        have h1 := hv i
        have h2 := ih
        change (3 * (v i).length + 4) + 1 + feeList v tl ≤ (tl.length + 1) * (3 * E_all N x + 5) + 1
        rw [Nat.add_mul, Nat.one_mul]
        omega
    dsimp only [K_all]
    let mTrim0T :=
      let st1 := st1Of N x
      let completed0T := canonicalCompleted0 (rowsTOf N x) (numberedAOf N x)
      let outPreludeT' := clearSourceD (st1.outPreludeOf (hTOf N x))
      let outMain0T := CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore outPreludeT' st1.qSplit.N (lo N x) (hi N x) (rowsTOf N x).length
          st1.aKey.key (batch (ReachedRow.output 0 (lo N x) (hi N x)) completed0T).reverse)
        (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds (lo N x) (hi N x)))
      let mS0T := overlay CofinalWinningDriverCm.main
        (searchStart (source privateRates kClock (posOf N x))) outMain0T
      let mRec0T := overlay receipt mS0T
        (CofinalMainReceiptMountCm.installed (fun p => mS0T (.inr p))
          (batch (ReachedRow.receipt (lo N x) (hi N x)) completed0T).reverse)
      let picked0T := ((completed0T.zip (MainOutcomeBitsCm.flags (numberedAOf N x))).filter Prod.snd).take
        (2 * minRows N x)
      let newSigned0T := (batch (ReachedRow.output 0 (lo N x) (hi N x) ∘ Prod.fst) picked0T).reverse
      let newReceipt0T := (batch (ReachedRow.receipt (lo N x) (hi N x) ∘ Prod.fst) picked0T).reverse
      CofinalOversampleMainTrimCm.installed mRec0T newSigned0T newReceipt0T
    have h1 := hFeeLe (CofinalHistoryResidentMountCm.view mTrim0T) all
      (fun i => hPort (CofinalHistoryResidentMountCm.source i))
    change InstalledSetupCopyCm.fee (CofinalHistoryResidentMountCm.view mTrim0T) + 1 +
      InstalledSetupCopyCm.fee (CofinalHistoryResidentMountCm.view mTrim0T) ≤
      (6 * all.length) * E_all N x + (10 * all.length + 10)
    have hFeeEq : InstalledSetupCopyCm.fee (CofinalHistoryResidentMountCm.view mTrim0T) =
        feeList (CofinalHistoryResidentMountCm.view mTrim0T) all := rfl
    rw [hFeeEq]
    linarith only [h1]
  have hFeeB : Rate a (fun N x =>
      let st1 := st1Of N x
      let initialBands := tape (CofinalAuxInputCm.output st1.pStock).left
      let encodedJobs := tape (ExactAuxJobListCm.output st1.pStock.numeric st1.pStock.bands)
      ((3 * initialBands.length + 4) + 1 + ExactAuxPlanMountCm.fee st1.pStock + 1 +
        (encodedJobs.length + 2)) + 1 + CorrectedRuntimeBandQueueCm.readFee st1.firstJob) := by
    have hPosN : ∀ N x, 0 < N := fun N x => huv N x ▸ posOf N x
    have h0 := (stockAuxPlan_feeB_rate0 column margin hPosN).widen ha0
    refine h0.mono (Eventually.of_forall fun N x => ?_)
    have hp := hpId N x
    have hJobs := (st1Of N x).hJobs
    have hFirstEq : (st1Of N x).firstJob =
        (ExactAuxJobListCm.jobs (st1Of N x).pStock.numeric (st1Of N x).pStock.bands).headD
          ⟨0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, false⟩⟩ := by
      rw [hJobs]; rfl
    dsimp only
    rw [hFirstEq, hp, stockAuxPlan_eq_of_eq (huv N x) column margin (posOf N x) (hPosN N x)]
  have hEmptyWidePorts : Rate 0 (fun N x =>
      widePortsWork (fun _ => []) N (lo N x) (hi N x) (rowsTOf N x).length (st1Of N x).aKey.key) :=
    widePortsWork_rate0 (fun _ _ _ => []) lo hi (fun N x => (rowsTOf N x).length)
      (fun N x => (st1Of N x).aKey.key) (c 0) (c 0) (c 0) hLo hHi hRowsLen.size hKeyW
  have hFeeC : Rate a (fun N x =>
      let st1 := st1Of N x
      let completed0T := canonicalCompleted0 (rowsTOf N x) (numberedAOf N x)
      let outPreludeT := st1.outPreludeOf (hTOf N x)
      let outPreludeT' := clearSourceD outPreludeT
      let outMain0T := CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore outPreludeT' st1.qSplit.N (lo N x) (hi N x) (rowsTOf N x).length
          st1.aKey.key (batch (ReachedRow.output 0 (lo N x) (hi N x)) completed0T).reverse)
        (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds (lo N x) (hi N x)))
      let mS0T := overlay CofinalWinningDriverCm.main
        (searchStart (source privateRates kClock (posOf N x))) outMain0T
      let mRec0T := overlay receipt mS0T
        (CofinalMainReceiptMountCm.installed (fun p => mS0T (.inr p))
          (batch (ReachedRow.receipt (lo N x) (hi N x)) completed0T).reverse)
      let picked0T := ((completed0T.zip (MainOutcomeBitsCm.flags (numberedAOf N x))).filter Prod.snd).take
        (2 * minRows N x)
      let newSigned0T := (batch (ReachedRow.output 0 (lo N x) (hi N x) ∘ Prod.fst) picked0T).reverse
      let newReceipt0T := (batch (ReachedRow.receipt (lo N x) (hi N x) ∘ Prod.fst) picked0T).reverse
      let mTrim0T := CofinalOversampleMainTrimCm.installed mRec0T newSigned0T newReceipt0T
      let sSetup := preludeSetupBank outPreludeT
      let seedFirst := initialSeedFirst newReceipt0T
      let historyFirstT := HistoryDemandEmitCm.surveyState
        (HistoryOpenedBandCm.state seedFirst (fun _ => []) sSetup [] st1.firstJob st1.restJobs
          [] [] [] [] [] false) [] []
      let mRes := CofinalHistoryResidentMountCm.installed
        (CofinalHistoryResidentMountCm.installed mTrim0T false) true
      let rQueue := CorrectedRuntimeBandQueueCm.input (fun _ => []) sSetup [] (st1.firstJob :: st1.restJobs) [] [] []
      let mHist := CofinalHistoryJobsMountCm.historyOut
        (CofinalHistoryJobsMountCm.loadedWith mRes rQueue) historyFirstT
      widePortsWork mHist st1.qSplit.N (lo N x) (hi N x) (rowsTOf N x).length st1.aKey.key) := by
    refine (((c 9).left hEall).add (hEmptyWidePorts.widen ha0)).mono
      (Eventually.of_forall fun N x => ?_)
    let st1 := st1Of N x
    let completed0T := canonicalCompleted0 (rowsTOf N x) (numberedAOf N x)
    let outPreludeT := st1.outPreludeOf (hTOf N x)
    let outPreludeT' := clearSourceD outPreludeT
    let outMain0T := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore outPreludeT' st1.qSplit.N (lo N x) (hi N x) (rowsTOf N x).length
        st1.aKey.key (batch (ReachedRow.output 0 (lo N x) (hi N x)) completed0T).reverse)
      (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds (lo N x) (hi N x)))
    let mS0T := overlay CofinalWinningDriverCm.main
      (searchStart (source privateRates kClock (posOf N x))) outMain0T
    let mRec0T := overlay receipt mS0T
      (CofinalMainReceiptMountCm.installed (fun p => mS0T (.inr p))
        (batch (ReachedRow.receipt (lo N x) (hi N x)) completed0T).reverse)
    let picked0T := ((completed0T.zip (MainOutcomeBitsCm.flags (numberedAOf N x))).filter Prod.snd).take
      (2 * minRows N x)
    let newSigned0T := (batch (ReachedRow.output 0 (lo N x) (hi N x) ∘ Prod.fst) picked0T).reverse
    let newReceipt0T := (batch (ReachedRow.receipt (lo N x) (hi N x) ∘ Prod.fst) picked0T).reverse
    let mTrim0T := CofinalOversampleMainTrimCm.installed mRec0T newSigned0T newReceipt0T
    let sSetup := preludeSetupBank outPreludeT
    let seedFirst := initialSeedFirst newReceipt0T
    let historyFirstT := HistoryDemandEmitCm.surveyState
      (HistoryOpenedBandCm.state seedFirst (fun _ => []) sSetup [] st1.firstJob st1.restJobs
        [] [] [] [] [] false) [] []
    let mRes := CofinalHistoryResidentMountCm.installed
      (CofinalHistoryResidentMountCm.installed mTrim0T false) true
    let rQueue := CorrectedRuntimeBandQueueCm.input (fun _ => []) sSetup [] (st1.firstJob :: st1.restJobs) [] [] []
    let mHist := CofinalHistoryJobsMountCm.historyOut
      (CofinalHistoryJobsMountCm.loadedWith mRes rQueue) historyFirstT
    have hPres : ∀ p : Tape,
        (p = CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt ∨
         p = CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt ∨
         p = CofinalWidePortsMountCm.savedAt) →
        mHist p = mTrim0T p := by
      intro p hp
      have hnotH : ∀ i, CofinalHistoryJobsMountCm.historyAt i ≠ p := by
        rcases hp with rfl | rfl | rfl <;> intro i h <;> cases h
      have hnotR : ∀ i, CofinalHistoryJobsMountCm.runtimeAt i ≠ p :=
        fun i => hnotH (.inl (.inl (.inr i)))
      have hnotT : ∀ b i, CofinalHistoryResidentMountCm.target b i ≠ p := by
        rcases hp with rfl | rfl | rfl <;> intro b i <;> cases b <;> nofun
      have h1 : mHist p = CofinalHistoryJobsMountCm.loadedWith mRes rQueue p :=
        overlay_off _ _ _ (injection_off _ _ hnotH)
      have h2 : CofinalHistoryJobsMountCm.loadedWith mRes rQueue p = mRes p :=
        overlay_off _ _ _ (injection_off _ _ hnotR)
      have h3 := CofinalHistoryResidentMountCm.aside (CofinalHistoryResidentMountCm.installed mTrim0T false)
        true (hnotT true)
      have h4 := CofinalHistoryResidentMountCm.aside mTrim0T false (hnotT false)
      exact h1.trans (h2.trans (h3.trans h4))
    have hPort := (hPortsLe N x).2.2.2.2
    have hVg : (mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt)).length ≤ E_all N x := by
      rw [hPres _ (Or.inl rfl)]; exact hPort _
    have hVr : (mHist (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt)).length ≤ E_all N x := by
      rw [hPres _ (Or.inr (Or.inl rfl))]; exact hPort _
    have hVs : (mHist CofinalWidePortsMountCm.savedAt).length ≤ E_all N x := by
      rw [hPres _ (Or.inr (Or.inr rfl))]; exact hPort _
    have hqEq : (st1Of N x).qSplit.N = N := (st1Of N x).hqN.trans (huv N x)
    change widePortsWork mHist (st1Of N x).qSplit.N (lo N x) (hi N x) (rowsTOf N x).length (st1Of N x).aKey.key ≤
      9 * E_all N x + widePortsWork (fun _ => []) N (lo N x) (hi N x) (rowsTOf N x).length (st1Of N x).aKey.key
    generalize (rowsTOf N x).length = rLen
    generalize (st1Of N x).aKey.key = kTree
    unfold widePortsWork
    rw [hqEq]
    dsimp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
    omega
  have hSurvey : Rate a (fun N x =>
      CofinalPublicReceiptCostCm.surveyWork ⟨(st1Of N x).qSplit, lo N x, hi N x⟩) :=
    (Wave3GConcreteGoldenStage2InstCm.survey_work_rate
      (fun N x => ⟨(st1Of N x).qSplit, lo N x, hi N x⟩)
      (fun N x => (st1Of N x).hqN.trans (huv N x))
      hSavedW hLo hHi).widen ha0
  have hMWideSrc : ∀ srcPort : Tape,
      (srcPort = CofinalPrepareReceiptsCm.signedSource ∨
       srcPort = CofinalPrepareReceiptsCm.stockSource ∨
       srcPort = CofinalPrepareReceiptsCm.quotaSource) →
      Rate a (fun N x =>
        let st1 := st1Of N x
        let completed0T := canonicalCompleted0 (rowsTOf N x) (numberedAOf N x)
        let outPreludeT := st1.outPreludeOf (hTOf N x)
        let outPreludeT' := clearSourceD outPreludeT
        let outMain0T := CofinalMainSignedContextCm.bank
          (CofinalMainSignedMountCm.finishStore outPreludeT' st1.qSplit.N (lo N x) (hi N x) (rowsTOf N x).length
            st1.aKey.key (batch (ReachedRow.output 0 (lo N x) (hi N x)) completed0T).reverse)
          (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds (lo N x) (hi N x)))
        let mS0T := overlay CofinalWinningDriverCm.main
          (searchStart (source privateRates kClock (posOf N x))) outMain0T
        let mRec0T := overlay receipt mS0T
          (CofinalMainReceiptMountCm.installed (fun p => mS0T (.inr p))
            (batch (ReachedRow.receipt (lo N x) (hi N x)) completed0T).reverse)
        let picked0T := ((completed0T.zip (MainOutcomeBitsCm.flags (numberedAOf N x))).filter Prod.snd).take
          (2 * minRows N x)
        let newSigned0T := (batch (ReachedRow.output 0 (lo N x) (hi N x) ∘ Prod.fst) picked0T).reverse
        let newReceipt0T := (batch (ReachedRow.receipt (lo N x) (hi N x) ∘ Prod.fst) picked0T).reverse
        let mTrim0T := CofinalOversampleMainTrimCm.installed mRec0T newSigned0T newReceipt0T
        let sSetup := preludeSetupBank outPreludeT
        let seedFirst := initialSeedFirst newReceipt0T
        let historyFirstT := HistoryDemandEmitCm.surveyState
          (HistoryOpenedBandCm.state seedFirst (fun _ => []) sSetup [] st1.firstJob st1.restJobs
            [] [] [] [] [] false) [] []
        let mRes := CofinalHistoryResidentMountCm.installed
          (CofinalHistoryResidentMountCm.installed mTrim0T false) true
        let rQueue := CorrectedRuntimeBandQueueCm.input (fun _ => []) sSetup [] (st1.firstJob :: st1.restJobs) [] [] []
        let mHist := CofinalHistoryJobsMountCm.historyOut
          (CofinalHistoryJobsMountCm.loadedWith mRes rQueue) historyFirstT
        let mWide := CofinalWidePortsMountCm.installed mHist st1.qSplit.N (rowsTOf N x).length
        (mWide srcPort).length) := by
    intro srcPort hSrc
    refine hEall.mono (Eventually.of_forall fun N x => ?_)
    let st1 := st1Of N x
    let completed0T := canonicalCompleted0 (rowsTOf N x) (numberedAOf N x)
    let outPreludeT := st1.outPreludeOf (hTOf N x)
    let outPreludeT' := clearSourceD outPreludeT
    let outMain0T := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore outPreludeT' st1.qSplit.N (lo N x) (hi N x) (rowsTOf N x).length
        st1.aKey.key (batch (ReachedRow.output 0 (lo N x) (hi N x)) completed0T).reverse)
      (tape st1.aKey.key) (tape (BandLowerDependenciesCm.bounds (lo N x) (hi N x)))
    let mS0T := overlay CofinalWinningDriverCm.main
      (searchStart (source privateRates kClock (posOf N x))) outMain0T
    let mRec0T := overlay receipt mS0T
      (CofinalMainReceiptMountCm.installed (fun p => mS0T (.inr p))
        (batch (ReachedRow.receipt (lo N x) (hi N x)) completed0T).reverse)
    let picked0T := ((completed0T.zip (MainOutcomeBitsCm.flags (numberedAOf N x))).filter Prod.snd).take
      (2 * minRows N x)
    let newSigned0T := (batch (ReachedRow.output 0 (lo N x) (hi N x) ∘ Prod.fst) picked0T).reverse
    let newReceipt0T := (batch (ReachedRow.receipt (lo N x) (hi N x) ∘ Prod.fst) picked0T).reverse
    let mTrim0T := CofinalOversampleMainTrimCm.installed mRec0T newSigned0T newReceipt0T
    let sSetup := preludeSetupBank outPreludeT
    let seedFirst := initialSeedFirst newReceipt0T
    let historyFirstT := HistoryDemandEmitCm.surveyState
      (HistoryOpenedBandCm.state seedFirst (fun _ => []) sSetup [] st1.firstJob st1.restJobs
        [] [] [] [] [] false) [] []
    let mRes := CofinalHistoryResidentMountCm.installed
      (CofinalHistoryResidentMountCm.installed mTrim0T false) true
    let rQueue := CorrectedRuntimeBandQueueCm.input (fun _ => []) sSetup [] (st1.firstJob :: st1.restJobs) [] [] []
    let mHist := CofinalHistoryJobsMountCm.historyOut
      (CofinalHistoryJobsMountCm.loadedWith mRes rQueue) historyFirstT
    let mWide := CofinalWidePortsMountCm.installed mHist st1.qSplit.N (rowsTOf N x).length
    change (mWide srcPort).length ≤ E_all N x
    have hnotCtx : srcPort ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt ∧
        srcPort ≠ CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt ∧
        srcPort ≠ CofinalWidePortsMountCm.planAt ∧
        srcPort ≠ CofinalWidePortsMountCm.stampAt := by
      rcases hSrc with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> nofun
    have hnotH : ∀ i, CofinalHistoryJobsMountCm.historyAt i ≠ srcPort := by
      rcases hSrc with rfl | rfl | rfl <;> intro i h <;> cases h
    have hnotR : ∀ i, CofinalHistoryJobsMountCm.runtimeAt i ≠ srcPort :=
      fun i => hnotH (.inl (.inl (.inr i)))
    have hnotT : ∀ b i, CofinalHistoryResidentMountCm.target b i ≠ srcPort := by
      rcases hSrc with rfl | rfl | rfl <;> intro b i <;> cases b <;> nofun
    have h1 : mWide srcPort = mHist srcPort := by
      dsimp only [mWide, CofinalWidePortsMountCm.installed, CofinalWidePortsMountCm.write]
      simp only [ite_eq_right hnotCtx.2.2.2, ite_eq_right hnotCtx.2.2.1,
        ite_eq_right hnotCtx.2.1, ite_eq_right hnotCtx.1]
    have h2 : mHist srcPort = CofinalHistoryJobsMountCm.loadedWith mRes rQueue srcPort :=
      overlay_off _ _ _ (injection_off _ _ hnotH)
    have h3 : CofinalHistoryJobsMountCm.loadedWith mRes rQueue srcPort = mRes srcPort :=
      overlay_off _ _ _ (injection_off _ _ hnotR)
    have h4 := CofinalHistoryResidentMountCm.aside (CofinalHistoryResidentMountCm.installed mTrim0T false)
      true (hnotT true)
    have h5 := CofinalHistoryResidentMountCm.aside mTrim0T false (hnotT false)
    rw [h1, h2, h3]
    dsimp only [mRes]
    rw [h4, h5]
    exact (hPortsLe N x).2.2.2.2 srcPort
  have hWPrep := CofinalPublicReceiptCostCm.preparedSurvey_rate
    hFeeA hFeeB hFeeC
    (hMWideSrc _ (Or.inl rfl))
    (hMWideSrc _ (Or.inr (Or.inl rfl)))
    (hMWideSrc _ (Or.inr (Or.inr rfl)))
    hSurvey
  exact ((hWTrim.add ((c 1).widen ha0)).add hWPrep).mono
    (Eventually.of_forall fun _ _ => by unfold fibreWPrepCap; exact le_rfl)

/-! ### Section 6b2.4. `Rate 0` Peeling / `concretePeelLimit` / `concreteCaps` / `concreteSolverLimit` Bounds -/

/-- Explicit `Rate 0` cap on `concretePeelLimit` from multi-band prefix bounds! -/
def peelLimitCap (numBands ruleMaxW maxRuleLen maxRuleExp initRowLen initRowExp idW codeSz atomW : ℕ) : ℕ :=
  let maxEntries := maxRuleLen ^ numBands * initRowLen
  let maxExp := maxRuleExp ^ numBands * initRowExp
  let entW := max (8 * codeSz + 30) (atomW + 5) + 4 * maxExp.size + 15
  let stepMax := max ruleMaxW (max (idW + maxEntries * (entW + 1) + 2)
    (maxEntries * (76 * codeSz + maxRuleLen * (BitYArithmetic.intMulCost maxRuleExp.size maxExp.size + 35) + 160) + 30))
  stepMax + 30

theorem peelLimitCap_rate0 {X : ℕ → Type} (numBands : ℕ)
    {ruleMaxW maxRuleLen maxRuleExp initRowLen initRowExp idW codeSz atomW : Cost X}
    (hRW : Rate 0 ruleMaxW) (hRL : Rate 0 maxRuleLen) (hRE : Rate 0 maxRuleExp)
    (hIL : Rate 0 initRowLen) (hIE : Rate 0 initRowExp) (hId : Rate 0 idW)
    (hCS : Rate 0 codeSz) (hAW : Rate 0 atomW) :
    Rate 0 (fun N x => peelLimitCap numBands (ruleMaxW N x) (maxRuleLen N x) (maxRuleExp N x)
      (initRowLen N x) (initRowExp N x) (idW N x) (codeSz N x) (atomW N x)) := by
  let c := Rate.c (X := X)
  have hMaxEnt : Rate 0 (fun N x => (maxRuleLen N x) ^ numBands * initRowLen N x) :=
    (hRL.pow numBands).left hIL
  have hMaxExp : Rate 0 (fun N x => (maxRuleExp N x) ^ numBands * initRowExp N x) :=
    (hRE.pow numBands).left hIE
  have hEntW : Rate 0 (fun N x =>
      max (8 * codeSz N x + 30) (atomW N x + 5) +
        4 * ((maxRuleExp N x) ^ numBands * initRowExp N x).size + 15) := by
    have hM1 : Rate 0 (fun N x => max (8 * codeSz N x + 30) (atomW N x + 5)) :=
      ((((c 8).left hCS).add (c 30)).add (hAW.add (c 5))).mono (Eventually.of_forall fun _ _ => by omega)
    exact ((hM1.add ((c 4).left hMaxExp.size)).add (c 15))
  have hTreePart : Rate 0 (fun N x =>
      idW N x + ((maxRuleLen N x) ^ numBands * initRowLen N x) *
        ((max (8 * codeSz N x + 30) (atomW N x + 5) +
          4 * ((maxRuleExp N x) ^ numBands * initRowExp N x).size + 15) + 1) + 2) :=
    ((hId.add (hMaxEnt.left (hEntW.add (c 1)))).add (c 2))
  have hMulCost : Rate 0 (fun N x =>
      BitYArithmetic.intMulCost (maxRuleExp N x).size ((maxRuleExp N x) ^ numBands * initRowExp N x).size) := by
    unfold BitYArithmetic.intMulCost
    exact ((hRE.size.left (((c 64).left hMaxExp.size).add (c 60))).add
      ((c 30).left (hRE.size.add hMaxExp.size))).add (c 96)
  have hFeePart : Rate 0 (fun N x =>
      ((maxRuleLen N x) ^ numBands * initRowLen N x) *
        (76 * codeSz N x + maxRuleLen N x *
          (BitYArithmetic.intMulCost (maxRuleExp N x).size
            ((maxRuleExp N x) ^ numBands * initRowExp N x).size + 35) + 160) + 30) :=
    (hMaxEnt.left ((((c 76).left hCS).add (hRL.left (hMulCost.add (c 35)))).add (c 160))).add (c 30)
  unfold peelLimitCap
  exact (((hRW.add hTreePart).add hFeePart).add (c 30)).mono (Eventually.of_forall fun _ _ => by
    dsimp only
    omega)

theorem concretePeelLimit_le_cap {N : ℕ}
    (original : List (ReachedRow N)) (mask : List Bool)
    (bands : List (ℕ × List (OrderedPhysicalPeelCm.Rule StampedAtom)))
    (rs : List (OrderedPhysicalPeelCm.Rule StampedAtom))
    (hRsEq : rs = bands.flatMap Prod.snd)
    (ruleMaxW maxRuleLen maxRuleExp initRowLen initRowExp idW codeSz atomW : ℕ)
    (hLenPos : 1 ≤ maxRuleLen) (hExpPos : 1 ≤ maxRuleExp)
    (hBands : ∀ b ∈ bands, ∀ r ∈ b.2,
      (∃ p, r.1 = .prime p ∧ b.1 < p) ∧
      width (OrderedPhysicalPeelCm.ruleTree atomTree r) ≤ ruleMaxW ∧
      r.2.length ≤ maxRuleLen ∧
      (∀ w ∈ r.2, w.2.natAbs ≤ maxRuleExp) ∧
      (∀ w ∈ r.2, ∀ q, w.1 = .inl (.prime q) → q ≤ b.1) ∧
      (LiteralPublicRational.code r.1).size ≤ codeSz ∧
      (∀ w ∈ r.2, (∀ k, w.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
        (∀ a, w.1 = .inr a → width (atomTree a) ≤ atomW)))
    (hOrig : ∀ raw ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, raw.sparse 0 = some row →
        width row.identity ≤ idW ∧
        row.entries.length ≤ initRowLen ∧
        (∀ e ∈ row.entries, e.2.natAbs ≤ initRowExp ∧
          (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
          (∀ a, e.1 = .inr a → width (atomTree a) ≤ atomW))) :
    concretePeelLimit rs (DescendantExpandedSparseCm.selected original mask) ≤
      peelLimitCap bands.length ruleMaxW maxRuleLen maxRuleExp initRowLen initRowExp idW codeSz atomW ∧
    ∀ raw ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, raw.sparse 0 = some row →
        let peeled := SignedPeelingSubstitutionCm.peel rs row.entries
        peeled.length ≤ maxRuleLen ^ bands.length * initRowLen ∧
        (∀ e ∈ peeled, e.2.natAbs ≤ maxRuleExp ^ bands.length * initRowExp ∧
          (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
          (∀ a, e.1 = .inr a → width (atomTree a) ≤ atomW)) ∧
        width (PhysicalSignedPeelingCm.wordTree atomTree peeled) ≤
          (maxRuleLen ^ bands.length * initRowLen) *
            (max (8 * codeSz + 30) (atomW + 5) +
              4 * (maxRuleExp ^ bands.length * initRowExp).size + 16) + 1 := by
  subst hRsEq
  let maxEntries := maxRuleLen ^ bands.length * initRowLen
  let maxExp := maxRuleExp ^ bands.length * initRowExp
  let entW := max (8 * codeSz + 30) (atomW + 5) + 4 * maxExp.size + 15
  have hRuleIn : ∀ r ∈ bands.flatMap Prod.snd,
      width (OrderedPhysicalPeelCm.ruleTree atomTree r) ≤ ruleMaxW ∧
      (LiteralPublicRational.code r.1).size ≤ codeSz ∧
      r.2.length ≤ maxRuleLen ∧
      (∀ w ∈ r.2, w.2.natAbs.size ≤ maxRuleExp.size) ∧
      (∀ w ∈ r.2, (∀ k, w.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
        (∀ a, w.1 = .inr a → width (atomTree a) ≤ atomW)) := by
    intro r hr
    obtain ⟨b, hb, hrb⟩ := List.mem_flatMap.mp hr
    obtain ⟨_, h1, h2, h3, _, h5, h6⟩ := hBands b hb r hrb
    exact ⟨h1, h5, h2, fun w hw => Nat.size_le_size (h3 w hw), h6⟩
  have hKeyAtomPres : ∀ (pfx : List (OrderedPhysicalPeelCm.Rule StampedAtom))
      (es : List (SignedPeelingSubstitutionCm.Entry StampedAtom)),
      (∀ r ∈ pfx, ∀ w ∈ r.2,
        (∀ k, w.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
        (∀ a, w.1 = .inr a → width (atomTree a) ≤ atomW)) →
      (∀ e ∈ es, (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
        (∀ a, e.1 = .inr a → width (atomTree a) ≤ atomW)) →
      ∀ e ∈ SignedPeelingSubstitutionCm.peel pfx es,
        (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
        (∀ a, e.1 = .inr a → width (atomTree a) ≤ atomW) := by
    intro pfx
    induction pfx with
    | nil => intro es _ hEs; exact hEs
    | cons r tl ih =>
      intro es hR hEs
      refine ih (SignedPeelingSubstitutionCm.substitute r.1 r.2 es)
        (fun r' hr' => hR r' (List.mem_cons_of_mem _ hr')) ?_
      have hSub : ∀ xs : List (SignedPeelingSubstitutionCm.Entry StampedAtom),
          (∀ e ∈ xs, (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
            (∀ a, e.1 = .inr a → width (atomTree a) ≤ atomW)) →
          ∀ e ∈ SignedPeelingSubstitutionCm.substitute r.1 r.2 xs,
            (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
            (∀ a, e.1 = .inr a → width (atomTree a) ≤ atomW) := by
        intro xs
        induction xs with
        | nil => intro _ _ h; cases h
        | cons x xtl ihx =>
          intro hX e he
          change e ∈ SignedPeelingSubstitutionCm.replace r.1 r.2 x ++
            SignedPeelingSubstitutionCm.substitute r.1 r.2 xtl at he
          rcases List.mem_append.mp he with hRep | hTl
          · rcases x with ⟨(k | a), c⟩
            · simp only [SignedPeelingSubstitutionCm.replace] at hRep
              split_ifs at hRep
              · obtain ⟨w, hw, hEq⟩ := List.mem_map.mp hRep
                have hKeyEq : e.1 = w.1 := by rw [← hEq]
                rw [hKeyEq]
                exact hR r List.mem_cons_self w hw
              · rw [List.mem_singleton.mp hRep]
                exact hX _ List.mem_cons_self
            · simp only [SignedPeelingSubstitutionCm.replace, List.mem_singleton] at hRep
              rw [hRep]
              exact hX _ List.mem_cons_self
          · exact ihx (fun y hy => hX y (List.mem_cons_of_mem _ hy)) e hTl
      exact hSub es hEs
  have hLabelKeyW : ∀ k : FifthSignedSourceWord.RationalKey,
      (LiteralPublicRational.code k).size ≤ codeSz →
      width (PhysicalSignedPeelingCm.label atomTree (.inl k)) ≤ 8 * codeSz + 30 := by
    intro k hk
    unfold PhysicalSignedPeelingCm.label
    simp only [TreeIO.pair_width]
    have h1 := BitTape.Genus.width_num (LiteralPublicRational.code k)
    have h2 : width (T.bit false) ≤ 3 := by decide
    have h3 : width (BitYReconstruct.keyTree k) ≤ 4 * codeSz + 16 := by
      cases k with
      | sign =>
        have : width (BitYReconstruct.keyTree .sign) ≤ 16 := by decide
        omega
      | prime p =>
        unfold BitYReconstruct.keyTree
        rw [TreeIO.pair_width]
        have ht : width (T.tag 1) ≤ 12 := by decide
        have hpLe : p.size ≤ codeSz :=
          (Nat.size_le_size (Nat.right_le_pair 1 p)).trans hk
        have hpW := BitTape.Genus.width_num p
        omega
      | denominator j =>
        unfold BitYReconstruct.keyTree
        rw [TreeIO.pair_width]
        have ht : width (T.tag 2) ≤ 12 := by decide
        have hjLe : j.size ≤ codeSz :=
          (Nat.size_le_size (Nat.right_le_pair 2 j)).trans hk
        have hjW := BitTape.Genus.width_num j
        omega
    omega
  have hBandsSimple : ∀ b ∈ bands, ∀ r ∈ b.2,
      (∃ p, r.1 = .prime p ∧ b.1 < p) ∧ r.2.length ≤ maxRuleLen ∧
      (∀ w ∈ r.2, w.2.natAbs ≤ maxRuleExp) ∧
      (∀ w ∈ r.2, ∀ q, w.1 = .inl (.prime q) → q ≤ b.1) :=
    fun b hb r hrb =>
      let ⟨h1, _, h3, h4, h5, _, _⟩ := hBands b hb r hrb
      ⟨h1, h3, h4, h5⟩
  have hPerRow : ∀ raw ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, raw.sparse 0 = some row →
        Wave3GConcreteGoldenExecInstCm.peelStepMax atomTree (bands.flatMap Prod.snd) row ≤
          max ruleMaxW (max (idW + maxEntries * (entW + 1) + 2)
            (maxEntries * (76 * codeSz + maxRuleLen *
              (BitYArithmetic.intMulCost maxRuleExp.size maxExp.size + 35) + 160) + 30)) ∧
        let peeled := SignedPeelingSubstitutionCm.peel (bands.flatMap Prod.snd) row.entries
        peeled.length ≤ maxEntries ∧
        (∀ e ∈ peeled, e.2.natAbs ≤ maxExp ∧
          (∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) ∧
          (∀ a, e.1 = .inr a → width (atomTree a) ≤ atomW)) ∧
        width (PhysicalSignedPeelingCm.wordTree atomTree peeled) ≤ maxEntries * (entW + 1) + 1 := by
    intro raw hRaw row hSp
    obtain ⟨hId, hRowLen, hRowEnt⟩ := hOrig raw hRaw row hSp
    have hMulti := peel_multi_band_prefix_bound maxRuleLen maxRuleExp hLenPos hExpPos bands hBandsSimple
      row.entries initRowExp (fun e he => (hRowEnt e he).1)
    have hPfxAll : ∀ k : ℕ,
        let es := SignedPeelingSubstitutionCm.peel ((bands.flatMap Prod.snd).take k) row.entries
        es.length ≤ maxEntries ∧
        (∀ e ∈ es, e.2.natAbs ≤ maxExp ∧
          (∀ k', e.1 = .inl k' → (LiteralPublicRational.code k').size ≤ codeSz) ∧
          (∀ a, e.1 = .inr a → width (atomTree a) ≤ atomW) ∧
          width (PhysicalSignedPeelingCm.entryTree atomTree e) ≤ entW) := by
      intro k
      have hkB := hMulti k
      have hkKA := hKeyAtomPres ((bands.flatMap Prod.snd).take k) row.entries
        (fun r hr => (hRuleIn r (List.mem_of_mem_take hr)).2.2.2.2)
        (fun e he => (hRowEnt e he).2)
      refine ⟨hkB.1.trans (Nat.mul_le_mul_left _ hRowLen), fun e he => ?_⟩
      have hExpE : e.2.natAbs ≤ maxExp := hkB.2 e he
      have hKAE := hkKA e he
      have hEW := entryTree_width_le atomTree (8 * codeSz + 30) atomW maxExp.size e
        (fun k' hk' => hLabelKeyW k' (hKAE.1 k' hk'))
        (fun a ha => hKAE.2 a ha)
        (Nat.size_le_size hExpE)
      exact ⟨hExpE, hKAE.1, hKAE.2, hEW⟩
    have hStep := peelStepMax_le_of_prefix_bounds atomTree (bands.flatMap Prod.snd) row
      idW ruleMaxW maxEntries codeSz maxRuleLen maxRuleExp.size maxExp.size entW hId
      (fun r hr => let ⟨h1, h2, h3, h4, _⟩ := hRuleIn r hr; ⟨h1, h2, h3, h4⟩)
      (fun k => ⟨(hPfxAll k).1, fun e he =>
        let ⟨hE1, hE2, _, hE4⟩ := (hPfxAll k).2 e he
        ⟨Nat.size_le_size hE1, hE4, hE2⟩⟩)
    have hFullEq : (bands.flatMap Prod.snd).take (bands.flatMap Prod.snd).length = bands.flatMap Prod.snd :=
      List.take_length
    have hFull := hPfxAll (bands.flatMap Prod.snd).length
    dsimp only at hFull
    rw [hFullEq] at hFull
    have hWT := (wordTree_width_le atomTree entW _
      (fun e he => ((hFull.2 e he).2.2.2))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right (entW + 1) hFull.1) 1)
    exact ⟨hStep, hFull.1, fun e he => ⟨(hFull.2 e he).1, (hFull.2 e he).2.1, (hFull.2 e he).2.2.1⟩, hWT⟩
  refine ⟨?_, fun raw hRaw row hSp => (hPerRow raw hRaw row hSp).2⟩
  unfold peelLimitCap
  dsimp only
  have hFoldLe : ∀ xs : List (ReachedRow N),
      (∀ raw ∈ xs, raw ∈ DescendantExpandedSparseCm.selected original mask) →
      concretePeelLimit (bands.flatMap Prod.snd) xs ≤
      max ruleMaxW (max (idW + maxEntries * (entW + 1) + 2)
        (maxEntries * (76 * codeSz + maxRuleLen *
          (BitYArithmetic.intMulCost maxRuleExp.size maxExp.size + 35) + 160) + 30)) := by
    intro xs hxs
    induction xs with
    | nil => exact Nat.zero_le _
    | cons raw tl ih =>
      unfold concretePeelLimit
      simp only [List.foldr_cons]
      have hTl : concretePeelLimit (bands.flatMap Prod.snd) tl ≤ _ :=
        ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      unfold concretePeelLimit at hTl
      cases hSp : raw.sparse 0 with
      | none => exact hTl
      | some row =>
        exact max_le ((hPerRow raw (hxs raw List.mem_cons_self) row hSp).1) hTl
  have h1 := hFoldLe (DescendantExpandedSparseCm.selected original mask) (fun _ h => h)
  dsimp only [maxEntries, maxExp, entW] at h1
  exact h1.trans (Nat.le_add_right _ 30)

/-- `Rate 0` bound on `(concreteCaps F ref)` (`budget.size`, `width`, `rowLength`) whenever
`ref.signed.length` has `Rate b` and each peeled row has `≤ maxEntries` entries with
`|e.2| ≤ maxExp` and rational key code size `≤ codeSz` (`Rate 0`)! -/
theorem concreteCaps_bounds_le {N k : ℕ} (F : Family N k) (ref : Ledger N)
    (maxEntries maxExp codeSz : ℕ)
    (hSigned : ∀ s ∈ ref.signed,
      s.entries.length ≤ maxEntries ∧
      ∀ e ∈ s.entries, e.2.natAbs ≤ maxExp ∧
        ∀ rk, e.1 = .inl rk → (LiteralPublicRational.code rk).size ≤ codeSz) :
    (concreteCaps F ref).budget = N.size ∧
    (concreteCaps F ref).rowLength ≤ maxEntries ∧
    (concreteCaps F ref).width ≤
      max (max 1 codeSz) ((ref.signed.length * maxEntries * maxExp).size) := by
  have hRowsLen : (ReachedSignedRationalArchiveCm.rows ref.signed).length = ref.signed.length := by
    simp [ReachedSignedRationalArchiveCm.rows]
  have hRowProps : ∀ r ∈ ReachedSignedRationalArchiveCm.rows ref.signed,
      (ReachedSignedEvaluatorCm.entries r).length ≤ maxEntries ∧
      ∀ p ∈ ReachedSignedEvaluatorCm.entries r,
        p.2.natAbs ≤ maxExp ∧ (LiteralPublicRational.code p.1).size ≤ codeSz := by
    intro r hr
    unfold ReachedSignedRationalArchiveCm.rows at hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hL, hE⟩ := hSigned s hs
    have hRatSub : ∀ es : List (SignedPeelingSubstitutionCm.Entry StampedAtom),
        (ExpandedSignedSplitCm.rationalPart es).length ≤ es.length ∧
        ∀ p ∈ ExpandedSignedSplitCm.rationalPart es, p ∈ es.filterMap (fun e =>
          match e.1 with | .inl rk => some (rk, e.2) | .inr _ => none) := by
      intro es
      induction es with
      | nil => simp [ExpandedSignedSplitCm.rationalPart]
      | cons e tl ih =>
        rcases e with ⟨(rk | a), c⟩
        · simp only [ExpandedSignedSplitCm.rationalPart, List.length_cons, List.filterMap_cons]
          exact ⟨Nat.succ_le_succ ih.1, fun p hp => by
            rcases List.mem_cons.mp hp with rfl | htl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih.2 p htl)⟩
        · simp only [ExpandedSignedSplitCm.rationalPart, List.length_cons, List.filterMap_cons]
          exact ⟨ih.1.trans (Nat.le_succ _), ih.2⟩
    unfold ReachedSignedRationalRowCm.source ReachedSignedEvaluatorCm.entries
    obtain ⟨hSubL, hSubM⟩ := hRatSub s.entries
    refine ⟨hSubL.trans hL, fun p hp => ?_⟩
    obtain ⟨e, he, hOpt⟩ := List.mem_filterMap.mp (hSubM p hp)
    cases hk : e.1 with
    | inl rk =>
      rw [hk] at hOpt
      cases Option.some.inj hOpt
      exact ⟨(hE e he).1, (hE e he).2 rk hk⟩
    | inr _ => rw [hk] at hOpt; cases hOpt
  refine ⟨rfl, ?_, ?_⟩
  · unfold concreteCaps
    dsimp only
    have go : ∀ rs : List ReachedSignedEvaluatorCm.Source,
        (∀ r ∈ rs, (ReachedSignedEvaluatorCm.entries r).length ≤ maxEntries) →
        rs.foldr (fun r acc => max (ReachedSignedEvaluatorCm.entries r).length acc) 0 ≤ maxEntries := by
      intro rs hrs
      induction rs with
      | nil => exact Nat.zero_le _
      | cons r tl ih =>
        exact max_le (hrs r List.mem_cons_self) (ih fun y hy => hrs y (List.mem_cons_of_mem _ hy))
    exact go _ (fun r hr => (hRowProps r hr).1)
  · unfold concreteCaps
    dsimp only
    let WCap := max (max 1 codeSz) ((ref.signed.length * maxEntries * maxExp).size)
    have hSubAll : ∀ sub ∈ Wave3GConcreteGoldenStage4ExecPackCm.allSublists
        (ReachedSignedRationalArchiveCm.rows ref.signed),
        sub.Sublist (ReachedSignedRationalArchiveCm.rows ref.signed) := by
      have gen : ∀ {α : Type} (xs : List α),
          ∀ sub ∈ Wave3GConcreteGoldenStage4ExecPackCm.allSublists xs, sub.Sublist xs := by
        intro α xs
        induction xs with
        | nil =>
          intro sub h
          simp only [Wave3GConcreteGoldenStage4ExecPackCm.allSublists, List.mem_singleton] at h
          rw [h]
        | cons a tl ih =>
          intro sub h
          simp only [Wave3GConcreteGoldenStage4ExecPackCm.allSublists, List.mem_append, List.mem_map] at h
          rcases h with h1 | ⟨s0, hs0, rfl⟩
          · exact List.Sublist.cons _ (ih sub h1)
          · exact List.Sublist.cons_cons _ (ih s0 hs0)
      exact gen _
    have hOneSub : ∀ sub : List ReachedSignedEvaluatorCm.Source,
        sub.Sublist (ReachedSignedRationalArchiveCm.rows ref.signed) →
        max (BitPublicBackendClock.keyWidths (ReachedSignedEvaluatorCm.signed sub))
          (BitPublicRationalReserve.exponentMass (ReachedSignedEvaluatorCm.signed sub)).size ≤ WCap := by
      intro sub hSub
      have hSubMem : ∀ r ∈ sub, r ∈ ReachedSignedRationalArchiveCm.rows ref.signed := fun r hr => hSub.subset hr
      have hSubLen : sub.length ≤ ref.signed.length := hSub.length_le.trans hRowsLen.le
      have hSignedSub : ∀ p ∈ ReachedSignedEvaluatorCm.signed sub,
          p.2.natAbs ≤ maxExp ∧ (LiteralPublicRational.code p.1).size ≤ codeSz := by
        intro p hp
        unfold ReachedSignedEvaluatorCm.signed at hp
        obtain ⟨r, hr, hpr⟩ := List.mem_flatMap.mp hp
        exact (hRowProps r (hSubMem r hr)).2 p hpr
      have hSignedLen : (ReachedSignedEvaluatorCm.signed sub).length ≤ ref.signed.length * maxEntries := by
        unfold ReachedSignedEvaluatorCm.signed
        rw [List.length_flatMap]
        exact (sum_list_le_mul_max (fun r : ReachedSignedEvaluatorCm.Source => (ReachedSignedEvaluatorCm.entries r).length)
          sub maxEntries (fun r hr => (hRowProps r (hSubMem r hr)).1)).trans (Nat.mul_le_mul_right _ hSubLen)
      have hKW : BitPublicBackendClock.keyWidths (ReachedSignedEvaluatorCm.signed sub) ≤ max 1 codeSz := by
        unfold BitPublicBackendClock.keyWidths
        have go : ∀ (xs : List (FifthSignedSourceWord.RationalKey × ℤ)) (acc : ℕ),
            acc ≤ max 1 codeSz →
            (∀ p ∈ xs, (LiteralPublicRational.code p.1).size ≤ codeSz) →
            xs.foldl (fun w p => max w (LiteralPublicRational.code p.1).size) acc ≤ max 1 codeSz := by
          intro xs
          induction xs with
          | nil => intro acc hAcc _; exact hAcc
          | cons p tl ih =>
            intro acc hAcc hP
            simp only [List.foldl_cons]
            exact ih _ (max_le hAcc ((hP p List.mem_cons_self).trans (le_max_right _ _)))
              (fun q hq => hP q (List.mem_cons_of_mem _ hq))
        exact go _ 1 (le_max_left _ _) (fun p hp => (hSignedSub p hp).2)
      have hMass : BitPublicRationalReserve.exponentMass (ReachedSignedEvaluatorCm.signed sub) ≤
          ref.signed.length * maxEntries * maxExp := by
        unfold BitPublicRationalReserve.exponentMass
        exact (sum_list_le_mul_max (fun p : FifthSignedSourceWord.RationalKey × ℤ => p.2.natAbs)
          (ReachedSignedEvaluatorCm.signed sub) maxExp (fun p hp => (hSignedSub p hp).1)).trans
          (Nat.mul_le_mul_right _ hSignedLen)
      exact max_le (hKW.trans (le_max_left _ _))
        ((Nat.size_le_size hMass).trans (le_max_right _ _))
    have hLMax : (Wave3GConcreteGoldenStage4ExecPackCm.allSublists
        (ReachedSignedRationalArchiveCm.rows ref.signed)).foldr
          (fun sub acc => max (BitPublicBackendClock.keyWidths (ReachedSignedEvaluatorCm.signed sub)) acc) 0 ≤ WCap := by
      have go : ∀ subs : List (List ReachedSignedEvaluatorCm.Source),
          (∀ s ∈ subs, s.Sublist (ReachedSignedRationalArchiveCm.rows ref.signed)) →
          subs.foldr (fun sub acc =>
            max (BitPublicBackendClock.keyWidths (ReachedSignedEvaluatorCm.signed sub)) acc) 0 ≤ WCap := by
        intro subs hsubs
        induction subs with
        | nil => exact Nat.zero_le _
        | cons s tl ih =>
          exact max_le ((le_max_left _ _).trans (hOneSub s (hsubs s List.mem_cons_self)))
            (ih fun y hy => hsubs y (List.mem_cons_of_mem _ hy))
      exact go _ hSubAll
    have hRMax : (Wave3GConcreteGoldenStage4ExecPackCm.allSublists
        (ReachedSignedRationalArchiveCm.rows ref.signed)).foldr
          (fun sub acc => max (BitPublicRationalReserve.exponentMass (ReachedSignedEvaluatorCm.signed sub)).size acc) 0 ≤ WCap := by
      have go : ∀ subs : List (List ReachedSignedEvaluatorCm.Source),
          (∀ s ∈ subs, s.Sublist (ReachedSignedRationalArchiveCm.rows ref.signed)) →
          subs.foldr (fun sub acc =>
            max (BitPublicRationalReserve.exponentMass (ReachedSignedEvaluatorCm.signed sub)).size acc) 0 ≤ WCap := by
        intro subs hsubs
        induction subs with
        | nil => exact Nat.zero_le _
        | cons s tl ih =>
          exact max_le ((le_max_right _ _).trans (hOneSub s (hsubs s List.mem_cons_self)))
            (ih fun y hy => hsubs y (List.mem_cons_of_mem _ hy))
      exact go _ hSubAll
    exact max_le hLMax hRMax

/-- `Common reference ledgerT` transfers peeled signed rows AND sparse parity rows/widths from
`reference` to `ledgerT` identically, and bounds `concreteSolverLimit ledgerT` in `Rate 0`! -/
theorem common_signed_and_solverLimit_le {N : ℕ} (reference ledgerT : Ledger N)
    (hCommon : Common reference ledgerT)
    (maxTerms maxColCodeSz maxOrigIdW : ℕ)
    (hTerms : ∀ r ∈ reference.records, r.expanded.terms.length ≤ maxTerms ∧
      ∀ e ∈ r.expanded.terms, e.1.size ≤ maxColCodeSz)
    (hBoundLe : ∀ r ∈ ledgerT.records,
      (∀ e ∈ r.expanded.terms, e.1.size ≤ maxColCodeSz) → r.bound ≤ maxColCodeSz)
    (hOrigId : ∀ r ∈ ledgerT.records, width r.expanded.original ≤ maxOrigIdW) :
    ledgerT.signed = reference.signed ∧
    ExpandedLedgerSurveyCm.rows ledgerT.records = ExpandedLedgerSurveyCm.rows reference.records ∧
    ledgerT.count = reference.count ∧
    ledgerT.records.length = reference.records.length ∧
    (∀ r ∈ ledgerT.records,
      r.expanded.terms.length ≤ maxTerms ∧
      r.bound ≤ maxColCodeSz ∧
      BitTape.Packing.Survey.wr (ExpandedLedgerSurveyCm.row r) ≤
        (maxTerms + 1) * (4 * (2 * maxColCodeSz + 6) + 5) + 1 ∧
      width (ExpandedLedgerSurveyCm.frame r) ≤
        maxOrigIdW + maxTerms * (4 * (2 * maxColCodeSz + 6) + 10) + 4 * maxColCodeSz + 20) ∧
    concreteSolverLimit ledgerT ≤
      max 1 (max reference.records.length.size
        (max (BitYFlag.reduceCost maxTerms maxColCodeSz + 35)
          (max ((maxTerms + 1) * (4 * (2 * maxColCodeSz + 6) + 5) + 1)
            (maxOrigIdW + maxTerms * (4 * (2 * maxColCodeSz + 6) + 10) + 4 * maxColCodeSz + 20)))) := by
  have hInv := ReachedNarrowCRTPublicCm.inventory hCommon
  have hSigned := hInv.1
  have hRows := hInv.2.1
  have hCount := hInv.2.2.2
  have hRecLenEq : ledgerT.records.length = reference.records.length := by
    have hL : (ExpandedLedgerSurveyCm.rows reference.records).length = reference.records.length :=
      List.length_map _
    have hR : (ExpandedLedgerSurveyCm.rows ledgerT.records).length = ledgerT.records.length :=
      List.length_map _
    rw [← hR, ← hRows, hL]
  have hPair : ∀ {f g : ℕ} (hfg : f = g)
      {cA cB : MixedMainFrameCallbackCm.Resident} {repA repB : List Bool} {pA pB : ℕ}
      (hRules : WideCompletionGateCm.eligible repA cA.wide ++ cA.narrow =
        WideCompletionGateCm.eligible repB cB.wide ++ cB.narrow)
      (hProbes : cA.probes.tree = cB.probes.tree)
      {xs : List (ReachedMixedLedgerCm.Ready (N := N) cA f repA pA)}
      {ys : List (ReachedMixedLedgerCm.Ready (N := N) cB g repB pB)},
      List.Forall₂ (fun a b => a.source.index = b.source.index ∧ a.source.answer = b.source.answer) xs ys →
      ∀ b ∈ ys, ∃ a ∈ xs, a.expanded.expanded.terms = b.expanded.expanded.terms := by
    intro f g hfg cA cB repA repB pA pB hRules hProbes xs ys hF
    subst hfg
    induction hF with
    | nil => intro _ h; cases h
    | @cons a b xtl ytl hHd _ ih =>
      intro y hy
      rcases List.mem_cons.mp hy with hEqY | htl
      · subst y
        refine ⟨a, List.mem_cons_self, ?_⟩
        have hEq := ReachedNarrowCRTPublicCm.row_same a b hHd.1 hHd.2 hRules hProbes
        have hFirst := a.reached
        change MixedExpandedFlagsCm.Trace cA.probes
          (ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result a).entries) a.terms a.visits at hFirst
        rw [hEq.1] at hFirst
        have hFlags : a.terms = b.terms :=
          ReachedNarrowCRTPublicCm.flags_same hProbes hFirst b.reached
        have hResEq : OrderedPhysicalPeelCm.peeled a.signed (WideCompletionGateCm.eligible repA cA.wide ++ cA.narrow) =
            OrderedPhysicalPeelCm.peeled b.signed (WideCompletionGateCm.eligible repB cB.wide ++ cB.narrow) := hEq.1
        simp only [ReachedMixedLedgerCm.Ready.expanded, ExpandedSignedParityCm.expanded, hResEq, hFlags]
      · obtain ⟨a', ha', hEqT⟩ := ih y htl
        exact ⟨a', List.mem_cons_of_mem _ ha', hEqT⟩
  have hPerRec : ∀ r ∈ ledgerT.records,
      r.expanded.terms.length ≤ maxTerms ∧
      r.bound ≤ maxColCodeSz ∧
      BitTape.Packing.Survey.wr (ExpandedLedgerSurveyCm.row r) ≤
        (maxTerms + 1) * (4 * (2 * maxColCodeSz + 6) + 5) + 1 ∧
      width (ExpandedLedgerSurveyCm.frame r) ≤
        maxOrigIdW + maxTerms * (4 * (2 * maxColCodeSz + 6) + 10) + 4 * maxColCodeSz + 20 := by
    intro r hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    obtain ⟨a, ha, hTEq⟩ := hPair hCommon.mainField hCommon.rules hCommon.probes hCommon.retained b hb
    have haRec : a.expanded ∈ reference.records := List.mem_map_of_mem ha
    have hTB := hTerms a.expanded haRec
    have hTL : b.expanded.expanded.terms.length ≤ maxTerms := hTEq ▸ hTB.1
    have hTermSzB : ∀ e ∈ b.expanded.expanded.terms, e.1.size ≤ maxColCodeSz := by
      intro e he; rw [← hTEq] at he; exact hTB.2 e he
    have hBL : b.expanded.bound ≤ maxColCodeSz := hBoundLe b.expanded hr hTermSzB
    have hColSz : ∀ e ∈ b.expanded.expanded.terms, (id e.1).size ≤ 2 * maxColCodeSz + 6 := by
      intro e he
      have hFit : e.1.size ≤ b.expanded.bound := b.expanded.fit e he
      dsimp only [id]
      omega
    have hRowCodes : ∀ c ∈ ExpandedLedgerSurveyCm.row b.expanded, c.size ≤ 2 * maxColCodeSz + 6 := by
      intro c hc
      unfold ExpandedLedgerSurveyCm.row ExpandedRelationParityCm.codes ExpandedRelationParityCm.keys at hc
      split_ifs at hc with h0
      · rcases List.mem_cons.mp hc with rfl | htl
        · have : (0 : ℕ).size = 0 := rfl; omega
        · unfold SparseParityRuns.flags at htl
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp htl
          have heComb := (List.mem_filter.mp he).1
          obtain ⟨e', he', heq'⟩ := List.mem_map.mp (SparseParityRuns.combined_keys id heComb)
          have heOrig : e' ∈ b.expanded.expanded.terms := (List.mergeSort_perm _ _).mem_iff.mp he'
          have hSz := hColSz e' heOrig
          dsimp only [id] at heq' hSz ⊢
          rw [heq'] at hSz
          exact hSz
      · unfold SparseParityRuns.flags at hc
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
        have heComb := (List.mem_filter.mp he).1
        obtain ⟨e', he', heq'⟩ := List.mem_map.mp (SparseParityRuns.combined_keys id heComb)
        have heOrig : e' ∈ b.expanded.expanded.terms := (List.mergeSort_perm _ _).mem_iff.mp he'
        have hSz := hColSz e' heOrig
        dsimp only [id] at heq' hSz ⊢
        rw [heq'] at hSz
        exact hSz
    have hCombLen : ∀ (xs : List (SparseParityRuns.Entry ℕ)),
        (SparseParityRuns.combine id xs).length ≤ xs.length := by
      intro xs
      induction xs with
      | nil => simp [SparseParityRuns.combine]
      | cons x tl ih =>
        simp only [SparseParityRuns.combine]
        split
        · simp
        · rename_i q rest hEq
          rw [hEq] at ih
          split_ifs <;> (simp only [List.length_cons] at ih ⊢; omega)
    have hRowLen : (ExpandedLedgerSurveyCm.row b.expanded).length ≤ maxTerms + 1 := by
      unfold ExpandedLedgerSurveyCm.row ExpandedRelationParityCm.codes ExpandedRelationParityCm.keys
      have hFl : (SparseParityRuns.flags id b.expanded.expanded.terms).length ≤
          b.expanded.expanded.terms.length := by
        unfold SparseParityRuns.flags
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans ((hCombLen _).trans (by rw [List.length_mergeSort]))
      split_ifs
      · simp only [List.length_cons]; omega
      · omega
    have hWr : BitTape.Packing.Survey.wr (ExpandedLedgerSurveyCm.row b.expanded) ≤
        (maxTerms + 1) * (4 * (2 * maxColCodeSz + 6) + 5) + 1 := by
      unfold BitTape.Packing.Survey.wr
      rw [listTree_width_eq_sum]
      have hSum := (sum_list_le_mul_max (fun x : ℕ => width (num x) + 1) (ExpandedLedgerSurveyCm.row b.expanded)
        (4 * (2 * maxColCodeSz + 6) + 5) (fun x hx => by
          have h1 := BitTape.Genus.width_num x
          have h2 := hRowCodes x hx
          omega)).trans (Nat.mul_le_mul_right _ hRowLen)
      omega
    have hFrm : width (ExpandedLedgerSurveyCm.frame b.expanded) ≤
        maxOrigIdW + maxTerms * (4 * (2 * maxColCodeSz + 6) + 10) + 4 * maxColCodeSz + 20 := by
      unfold ExpandedLedgerSurveyCm.frame ExpandedRelationParityCm.input
      simp only [TreeIO.pair_width]
      have hO := hOrigId b.expanded hr
      have hBitW : width (T.bit b.expanded.expanded.retained) ≤ 5 := by
        cases b.expanded.expanded.retained <;> decide
      have hPack := (width_flagPack_le id b.expanded.expanded.terms
        (2 * maxColCodeSz + 6) hColSz).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hTL) 1)
      omega
    exact ⟨hTL, hBL, hWr, hFrm⟩
  refine ⟨hSigned.symm, hRows.symm, hCount.symm, hRecLenEq, hPerRec, ?_⟩
  let SCap := max 1 (max reference.records.length.size
    (max (BitYFlag.reduceCost maxTerms maxColCodeSz + 35)
      (max ((maxTerms + 1) * (4 * (2 * maxColCodeSz + 6) + 5) + 1)
        (maxOrigIdW + maxTerms * (4 * (2 * maxColCodeSz + 6) + 10) + 4 * maxColCodeSz + 20))))
  have hReduceMono : ∀ {n₁ n₂ m₁ m₂ : ℕ}, n₁ ≤ n₂ → m₁ ≤ m₂ →
      BitYFlag.reduceCost n₁ m₁ ≤ BitYFlag.reduceCost n₂ m₂ := by
    intro n₁ n₂ m₁ m₂ hn hm
    unfold BitYFlag.reduceCost BitYSparseMount.unit
    exact Nat.add_le_add_right
      (Nat.mul_le_mul hn (Nat.add_le_add_right (Nat.mul_le_mul hn (by omega)) 55)) 6
  unfold concreteSolverLimit
  rw [hRecLenEq]
  refine max_le (le_max_left _ _) (max_le ((le_max_left _ _).trans (le_max_right _ _)) ?_)
  have go : ∀ rs : List ExpandedLedgerSurveyCm.Record,
      (∀ r ∈ rs, r ∈ ledgerT.records) →
      rs.foldr (fun r acc =>
        max (width (ExpandedLedgerSurveyCm.frame r))
          (max (BitTape.Packing.Survey.wr (ExpandedLedgerSurveyCm.row r))
            (max (ExpandedLedgerSurveyCm.cost r) acc))) 0 ≤ SCap := by
    intro rs hrs
    induction rs with
    | nil => exact Nat.zero_le _
    | cons r tl ih =>
      obtain ⟨hTL, hBL, hWr, hFrm⟩ := hPerRec r (hrs r List.mem_cons_self)
      have hPr : ExpandedLedgerSurveyCm.cost r ≤
          BitYFlag.reduceCost maxTerms maxColCodeSz + 35 := by
        unfold ExpandedLedgerSurveyCm.cost ExpandedRelationParityCm.price
        have hR := hReduceMono hTL hBL
        omega
      have hPrSCap : ExpandedLedgerSurveyCm.cost r ≤ SCap :=
        hPr.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hWrSCap : BitTape.Packing.Survey.wr (ExpandedLedgerSurveyCm.row r) ≤ SCap :=
        hWr.trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      have hFrmSCap : width (ExpandedLedgerSurveyCm.frame r) ≤ SCap :=
        hFrm.trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      exact max_le hFrmSCap (max_le hWrSCap (max_le hPrSCap (ih fun y hy => hrs y (List.mem_cons_of_mem _ hy))))
  exact go ledgerT.records (fun _ h => h)

end Wave3GConcreteGoldenMasterCloseFinalMid2Cm
