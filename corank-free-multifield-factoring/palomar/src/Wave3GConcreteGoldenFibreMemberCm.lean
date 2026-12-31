/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage2ReadyCm
public import Wave3GConcreteGoldenStage3ExecPackCm_draft
public import Wave3GConcreteGoldenOddNarrowReachCm
public import Wave3GConcreteGoldenStage4ExecPackCm_draft
public import Wave3GConcreteGoldenExecInstCm_draft
public import Wave3GConcreteGoldenPostScan2WorkCm
public import CofinalMainStockReceiptCm
public import MainHybridReturnedNormCm
public import MainHybridReturnedRationalCm
public import MainFloorReturnedParityCm
public import Batteries.Tactic.OpenPrivate
import all MainFloorReturnedParityCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
public import RelaxedAnchorWitnessCm
import all RelaxedAnchorWitnessCm
public import MainReachedFrameParityCm
import all MainReachedFrameParityCm
import all Wave3GConcreteGoldenExecInstCm_draft
import all MainPaidSignedLedgerCm

public section

/-! Concrete Stage-2/3/4 anchor certificates and per-fibre Stage 1->2->3->4 replay helpers
populating `Wave3GConcreteGoldenExecInstCm.Stage34ExecInstBundle`:

1. `concreteMainOriginCert_of_stage2`: builds `ConcreteMainOriginCert` directly from Stage-2
   `completed` / `numbered` / `picked` + `PaidRow` + `MainHybridReturnedNormCm.Geometry` +
   `CofinalMainStockReceiptCm` + box bounds.
2. `preTrimSource_of_stage2` & `concretePresents_of_stage2`: builds `PreTrimSource` and discharges
   the exact `presents` field of `Stage34ExecInstBundle` on `buildStage4ConcreteLedger`.
3. `concreteMaskCount32_of_stage23` & `concreteQuota_of_maskCount`: discharges
   `32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ mask.count true` and
   `CofinalFormedSparseQuotaCm.Quota ref.records ref.count`.
4. `stage23_fibre_executed_replay_clearD`, `buildExactMemberStage4Inputs_for_fibre`, and
   `buildExactMemberStage4Inputs_anchorLedgerEq`: builds `ExactMemberStage4Inputs` for every
   fibre member `t : Fibre x.1 (endpointClasses x.1 x.2.1)` using `stage2_fibre_replay_clearD`,
   `buildOddNarrowReach`, `wide_first_mixed_exec_exact`, `concreteSolveFit`, `concreteRecoverFit`,
   and `drawBits_eq_take_streamOfBits`, and proves `anchorLedgerEq` at `selfFibre x.1 x.2.1`.
-/

noncomputable section
namespace Wave3GConcreteGoldenFibreMemberCm

open BitTape BitXCode BitYCost BitTape.Packing BitTape.TreeIO
open Filter
open BitTape.Private.Entry (Setting)
open BitYSource.Rank (Request)
open MainInternalChildLoop (Outcome orderedEntry)
open MainInternalRequestLoop (Word Atom)
open PrivateWordProduct (Records)
open RetimedMainCallbackCm (Plan routes)
open MainHybridReaderCm (descend branch source withChild)
open RetimedMainFloorOrdinaryCm (request completed completed_eq restored reader_eq)
open BitTape.Trial.Auxiliary (task)
open FifthIncoming (fieldPrimes offsets)
open FifthSourceIncidence (pointSlope)
open SmallFactorStreamedTrials (read_map)
open RelaxedAnchorWitnessCm (TracedWitness trial_trace)
open CappedPrivateDescendantDemandCm (Record frame)
open CappedPrivateDescendantSlotCm (Row)
open InitialMainSignedLedgerCm (ReachedRow)
open PrivateMixedDriverTailCm (Ledger Exit chosen drawBits)
open ReachedNarrowCRTLiveSquareCm (MainReceipt)
open ReachedNarrowCRTFieldProductsCm (residue slot_exact)
open ReachedNarrowCRTPublicCm (Common)
open ReachedNarrowCRTSelectionCm (Aligned)
open NativeMixedLedger (Family FieldSlot slotID)
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalIdealWinningFloorCm (Seeded)
open ProbePlanNumbersCm (Query saved)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open KalaiClassLaw (Reduced)
open ScheduledPrivateTraceCm (Visit)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GCRTEndpointCertificate (Fibre)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalOversampleProductionObservedCm (privateOut)
open CofinalMainSignedMountCm (capPort savedPlanPort)
open CofinalWinningDriverCm (receipt)
open CofinalMixedCoreLiveCm (Snapshot SurveyFit snapshotInput readyFields)
open CofinalWinningMixedCm (FieldTrace)
open CofinalMixedInstallExecCm (installed)
open ReachedBandPrivateDriverCm (Bands compactAt bandFailure erasureBand)
open CofinalScheduleBudgetSplitCm (publicBudget)
open Wave3GConcreteOpeningWiringCm (SetupOpened nMain nWide nGrp pfxWidePool pfxAfterSetup rWideProbe)
open Wave3GConcreteGoldenStages23Cm (WidePoolOut admitOnTail Stage23Executed goldenWidePool)
open Wave3GConcreteGoldenStage2InstCm (Stage2PrepPost)
open Wave3GConcreteGoldenStage2ReadyCm (stage2_fibre_replay_clearD)
open Wave3GConcreteGoldenStage3InstCm
  (wideRates wideLower wideTop wideColumns wideKeepConcrete wideMountConcrete
   concreteWideGood wideBudgetThird narrowTailBudget narrowBandBudget narrowBandThreshold
   concreteAuxBad PostStage2Stage3Inputs stage3_exec_from_mPrep
   afterNarrowRecipes stage3_fibre_invariance)
open Wave3GConcreteGoldenStage3ExecPackCm
  (PhysicalStage34Readers concreteStage34RawReaders concreteWideMidStep concreteTailN
   stage3_aux_to_count_and_no_miss)
open Wave3GConcreteGoldenStage4Cm (stage4TotalStagesWork)
open Wave3GConcreteGoldenStage4InstCm (SetupProposalsMatched concreteFamilyOfOpened)
open Wave3GConcreteGoldenStage4ExecPackCm
  (ExactMemberStage4Inputs concreteCaps concreteSolverLimit concreteSolveFit
   concreteRecoveryLimit concreteRecoverFit projectedPayload project_call_exact
   wide_first_mixed_exec_exact drawBits_eq_take_streamOfBits)
open Wave3GConcreteGoldenExecInstCm
  (ConcreteMainOriginCert ConcreteWideItemsCert ConcreteNarrowMultiCert ReadyPeelFits
   buildStage4ConcreteLedger concreteCountCall)
open MainHybridRunCm (Ready Paid desk fuel)
open CofinalMainResidentFeedCm (clearSourceD)
open ExpandedRadixRecoveryCm (overlay)
open RamifiedTranslation (A)
open PrivateChronological (canonPair)
open Wave3GRealizedCRTViewCm (selfFibre)
open PrivateVirtualUniform (indicator)
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest)
open private bounded_row from RelaxedAnchorWitnessCm
open private noChildren point_in_box from MainFloorReturnedParityCm
open private box_point from MainReachedFrameParityCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 100000

local instance : DecidableEq CofinalWinningDriverCm.Tape := Classical.decEq _

/-! ## Section 1. Main Hybrid Box Bound & `concreteMainOriginCert_of_stage2` -/

private theorem mainHybrid_frame_box {N V q : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    (r : Request N) (marked : Bool) (prime : q.Prime) (s : ZMod q)
    (hV : r.s.V ≤ V) (strip : r.s.q = q) (slope : r.s.slope = s.val)
    (hq : r.s.Q ∈ fieldPrimes r.s.M) (hr : r.s.r ∈ offsets r.s.M)
    (room : 16 ≤ r.s.M * r.s.V)
    {rawC algC candC : ℕ} {w tail : List Bool} {word : Word}
    (hit : BitYSource.Frame.run (r.trial rh grh marked) rawC algC candC w = some (.row word, tail))
    (child : ∀ p (t : ZMod p) (bits suffix : List Bool) (L : Word), p.Prime →
      r.params.base < p → r.params.child p t bits = some (.row L, suffix) →
      NativeReturnedBox.Within V L) :
    NativeReturnedBox.Within V word := by
  obtain ⟨_, v, rat, algebraic, children, rank, _, _, algOk, shape, trace⟩ :=
    MainReachedFrameTraceCm.frame r marked rawC algC candC hit
  have rawPoint := box_point r prime s hq hr room strip slope rank
  have hBoxV : NativeReturnedBox.Box V v := by
    have hb := NativeReturnedBox.raw_box rawPoint
    exact ⟨hb.1.trans hV, hb.2.trans hV⟩
  intro a ha
  rw [shape] at ha
  rcases List.mem_cons.mp ha with rfl | hOld
  · exact hBoxV
  · have hAll : NativeReturnedBox.Within V children.flatten := by
      apply AuxiliaryReturnedTrace.everyJoined _ trace
      intro p seen wChild reached atom hatom
      obtain ⟨bits, left, found⟩ := reached
      obtain ⟨above, _, e, mem⟩ := orderedEntry seen
      exact child p (pointSlope p v) bits left wChild (algOk.2.1 (p, e) mem).1 above found atom hatom
    exact hAll a hOld

private theorem mainHybrid_floor_box {N k q V : ℕ}
    (c : Plan N) (a : Setting k N) (s : ZMod q) (h j : ℕ) (prime : q.Prime)
    (hq : a.s.Q ∈ fieldPrimes (request c a s h j).s.M)
    (hr : a.s.r ∈ offsets (request c a s h j).s.M)
    (box : 16 ≤ (request c a s h j).s.M * (request c a s h j).s.V)
    (hFloorV : RetimedMainFloorOverrideCm.search N c.floor ≤ V)
    {coins tail : List Bool} {W : Word}
    (hit : (completed c a s h j).read coins = some (.row W, tail)) :
    NativeReturnedBox.Within V W := by
  let r := request c a s h j
  rw [completed_eq, restored, read_map, reader_eq c a s h j prime.pos hq hr box] at hit
  have trace : TracedWitness r (.internal q s) W := bounded_row (fun u e => trial_trace u e) _ _ _ hit
  obtain ⟨i, rat, alg, children, got, _, _, _, shape, child⟩ := trace
  obtain ⟨_, empty⟩ := noChildren (fun _ => rfl) child
  subst children
  change W = [⟨q, (task r true i).v, rat, (q, 1) :: alg⟩] at shape
  subst W
  have inside := point_in_box c a s h j prime hq hr box i got
  have hb := NativeReturnedBox.raw_box inside
  intro z hz
  rw [List.mem_singleton] at hz
  subst z
  exact ⟨hb.1.trans hFloorV, hb.2.trans hFloorV⟩

private theorem mainHybrid_internal_box {N k V : ℕ}
    (c : Plan N) (a : Setting k N) (geometry : MainHybridParityCm.Geometry a)
    (hLaterV : ∀ h j q (s : ZMod q), (c.later a q s h j).s.V ≤ V)
    (hFloorV : RetimedMainFloorOverrideCm.search N c.floor ≤ V) :
    ∀ h j q (s : ZMod q), q.Prime →
      ∀ coins tail W, descend c a h j q s coins = some (.row W, tail) →
      NativeReturnedBox.Within V W := by
  intro h
  induction h with
  | zero =>
    intro j q s _ coins tail W hit
    rw [descend] at hit
    cases hit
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
          exact mainHybrid_floor_box c a s h (j + 1) entered geometry.Q geometry.r box hFloorV hit
        · rw [ite_eq_right terminal] at hit
          let r := withChild (c.later a q s h (j + 1)) (branch c a true h (j + 1))
          have box : 16 ≤ r.s.M * r.s.V :=
            geometry.height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
          apply mainHybrid_frame_box r true entered s (hLaterV h (j + 1) q s) rfl rfl
            geometry.Q geometry.r box hit
          intro p t bits suffix word prime above reach
          change branch c a true h (j + 1) p t bits = some (.row word, suffix) at reach
          change 2 ^ c.schedule.terminal < p at above
          rw [branch, ite_eq_right (not_le_of_gt above)] at reach
          split at reach
          · exact ih (j + 1) p t prime bits suffix word reach
          · cases reach
    · rw [ite_eq_right range] at hit
      cases hit

/-- Box bound for every atom returned by `MainHybridReaderCm.source c a q`. -/
theorem mainHybrid_source_box {N k V : ℕ}
    (c : Plan N) (a : Setting k N) (geometry : MainHybridParityCm.Geometry a)
    (hTopV : ∀ p, (c.first a p).s.V ≤ V)
    (hLaterV : ∀ h j q (s : ZMod q), (c.later a q s h j).s.V ≤ V)
    (hFloorV : RetimedMainFloorOverrideCm.search N c.floor ≤ V)
    {q : ℕ} (entered : q.Prime) {coins tail : List Bool} {W : Word}
    (hit : source c a q coins = some (.row W, tail)) :
    NativeReturnedBox.Within V W := by
  let r := withChild (c.first a q) (branch c a false N.size.size (routes (c.tag q)))
  let s := BitPrivateTopInput.slope q a.s.Q a.s.r
  have box : 16 ≤ r.s.M * r.s.V :=
    geometry.height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
  apply mainHybrid_frame_box r false entered s (hTopV q) rfl rfl geometry.Q geometry.r box hit
  intro p t bits suffix word prime above reach
  change branch c a false N.size.size (routes (c.tag q)) p t bits = some (.row word, suffix) at reach
  change 2 ^ c.schedule.terminal < p at above
  rw [branch, ite_eq_right (not_le_of_gt above)] at reach
  split at reach
  · exact mainHybrid_internal_box c a geometry hLaterV hFloorV _ _ p t prime bits suffix word reach
  · cases reach

/-- Combine `MainHybridReturnedNormCm.source_norm`, `mainHybrid_source_box`,
`MainHybridReturnedRationalCm.source_factors`, and `CofinalMainStockReceiptCm.source_bound`
across `BitDirectPrivateSlots.primes (source c a) fs`. -/
theorem mainHybrid_primes_atoms {N k V : ℕ}
    (c : Plan N) (a : Setting k N)
    (geometry : MainHybridReturnedNormCm.Geometry c a)
    (hFloorCut : RetimedMainFloorOverrideCm.rational N ≤ FifthOwnRationalPopulation.rationalCutoff N)
    (hTopV : ∀ p, (c.first a p).s.V ≤ V)
    (hLaterV : ∀ h j q (s : ZMod q), (c.later a q s h j).s.V ≤ V)
    (hFloorV : RetimedMainFloorOverrideCm.search N c.floor ≤ V)
    {fs : SmallPart.Factors} (hPrimeFs : ∀ pe ∈ fs, pe.1.Prime)
    {coins tail : List Bool} {records : Records}
    (hit : BitDirectPrivateSlots.primes (source c a) fs coins = some (.row records, tail)) :
    ∀ line ∈ records, ∀ at_ ∈ line.2,
      MainReturnedNormFactors.ValidNorm (BitYSetup.Field.Guard.F a.s) at_ ∧
      NativeReturnedBox.Box V at_.point ∧
      ∀ pe ∈ at_.rational,
        pe.1.Prime ∧ pe.1 ≤ FifthOwnRationalPopulation.rationalCutoff N := by
  induction fs generalizing coins tail records with
  | nil =>
    rw [BitDirectPrivateSlots.primes] at hit
    cases hit
    intro line hline
    cases hline
  | cons pe rest ih =>
    rw [BitDirectPrivateSlots.primes] at hit
    rcases hSingle : source c a pe.1 coins with _ | ⟨val, left⟩
    · rw [hSingle] at hit
      cases hit
    rw [hSingle, Option.bind_some] at hit
    cases val with
    | failed => cases hit
    | factor _ _ => cases hit
    | row word =>
      obtain ⟨⟨o, next⟩, hRest, hEq⟩ := Option.map_eq_some_iff.mp hit
      change (PrivateFactorSearchLoop.consReturned pe word o, next) = (.row records, tail) at hEq
      have hOutEq : PrivateFactorSearchLoop.consReturned pe word o = .row records :=
        congrArg Prod.fst hEq
      cases o with
      | failed => cases hOutEq
      | factor _ _ => cases hOutEq
      | row lower =>
        have hRecEq : (pe, word) :: lower = records := Outcome.row.inj hOutEq
        subst hRecEq
        have hPePrime : pe.1.Prime := hPrimeFs pe List.mem_cons_self
        have hRestPrime : ∀ q ∈ rest, q.1.Prime := fun q hq => hPrimeFs q (List.mem_cons_of_mem _ hq)
        intro line hline at_ hat_
        rcases List.mem_cons.mp hline with rfl | hInLower
        · refine ⟨MainHybridReturnedNormCm.source_norm c a geometry hPePrime hSingle at_ hat_,
            mainHybrid_source_box c a geometry.field hTopV hLaterV hFloorV hPePrime hSingle at_ hat_,
            fun q hq => ⟨(MainHybridReturnedRationalCm.source_factors c a geometry.field hSingle at_ hat_ q hq).1,
              CofinalMainStockReceiptCm.source_bound c a geometry.field hFloorCut hSingle at_ hat_ q hq⟩⟩
        · exact ih hRestPrime hRest line hInLower at_ hat_

private theorem validNorm_of_heq {d1 d2 : ℕ}
    {F1 : FieldIncidences.Form d1} {F2 : FieldIncidences.Form d2} {a : Atom}
    (hd : d1 = d2) (hF : HEq F1 F2) (h : MainReturnedNormFactors.ValidNorm F1 a) :
    MainReturnedNormFactors.ValidNorm F2 a := by
  subst hd
  cases eq_of_heq hF
  exact h

private theorem successful_eq_of_frame_eq {N lo hi : ℕ} {r : ReachedRow N} {nr : Record N}
    (h : r.receipt lo hi = frame lo hi nr) :
    MainOutcomeBitsCm.successful r.answer = MainOutcomeBitsCm.successful nr.2 := by
  change PrivateDescendantTagsCm.output lo hi r.index r.answer =
    PrivateDescendantTagsCm.output lo hi nr.1 nr.2 at h
  unfold PrivateDescendantTagsCm.output CappedPrivateDescendantSlotCm.output at h
  have hOut := (T.pair.inj h).1
  have hTree := (T.pair.inj hOut).2
  cases hr : r.answer <;> cases hn : nr.2 <;>
    simp [hr, hn, MainOutcomeBitsCm.successful, BitTape.Private.FactorScan.tree, T.tag] at hTree ⊢

private theorem mem_picked_props {N lo hi minRows : ℕ}
    {completed : List (ReachedRow N)} {numbered : List (Record N)}
    (hRecs : completed.map (ReachedRow.receipt lo hi) = numbered.map (frame lo hi))
    {r : ReachedRow N}
    (hr : r ∈ (((completed.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take
      (2 * minRows)).map Prod.fst) :
    r ∈ completed ∧ ∃ records, r.answer = .row records := by
  obtain ⟨p, hpTake, rfl⟩ := List.mem_map.mp hr
  have hpFilt : p ∈ (completed.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd :=
    List.mem_of_mem_take hpTake
  obtain ⟨hpZip, hpTrue⟩ := List.mem_filter.mp hpFilt
  have hLenEq : completed.length = numbered.length := by
    have h := congrArg List.length hRecs
    simpa only [List.length_map] using h
  obtain ⟨i, hiZip, hget⟩ := List.mem_iff_getElem.mp hpZip
  have hiC : i < completed.length :=
    lt_of_lt_of_le (by simpa only [List.length_zip] using hiZip) (Nat.min_le_left _ _)
  have hiF : i < (MainOutcomeBitsCm.flags numbered).length :=
    lt_of_lt_of_le (by simpa only [List.length_zip] using hiZip) (Nat.min_le_right _ _)
  rw [List.getElem_zip] at hget
  have hEqC : completed[i]'hiC = p.1 := congrArg Prod.fst hget
  have hEqF : (MainOutcomeBitsCm.flags numbered)[i]'hiF = p.2 := congrArg Prod.snd hget
  have hiN : i < numbered.length := hLenEq ▸ hiC
  have hFrameEq : (completed[i]'hiC).receipt lo hi = frame lo hi (numbered[i]'hiN) := by
    have hget' := List.getElem_of_eq hRecs (i := i) (by simpa only [List.length_map] using hiC)
    simpa only [List.getElem_map] using hget'
  have hFlagEq : MainOutcomeBitsCm.successful (numbered[i]'hiN).2 = true := by
    have h1 : (MainOutcomeBitsCm.flags numbered)[i]'hiF = MainOutcomeBitsCm.successful (numbered[i]'hiN).2 := by
      simp [MainOutcomeBitsCm.flags]
    rw [← h1, hEqF]
    exact hpTrue
  have hSucc : MainOutcomeBitsCm.successful p.1.answer = true := by
    rw [← hEqC, successful_eq_of_frame_eq hFrameEq, hFlagEq]
  refine ⟨hEqC ▸ List.getElem_mem hiC, ?_⟩
  cases hAns : p.1.answer with
  | row records => exact ⟨records, rfl⟩
  | failed => simp [MainOutcomeBitsCm.successful, hAns] at hSucc
  | factor _ _ => simp [MainOutcomeBitsCm.successful, hAns] at hSucc

private theorem result_eq_row_inv {N Q r : ℕ} {row : Row N} {cand : Outcome N Records}
    {records : Records}
    (h : CappedPrivateDescendantSlotCm.result Q r row cand = .row records) :
    cand = .row records ∧
    BitPrivateRowVerify.passes N Q r row.original.endpoint.a row.factors records = true := by
  cases cand with
  | failed => cases h
  | factor _ _ => cases h
  | row rs =>
    change (if CappedPrivateDescendantSlotCm.accepted Q r row rs then Outcome.row rs else .failed) =
      Outcome.row records at h
    by_cases hAcc : CappedPrivateDescendantSlotCm.accepted Q r row rs = true
    · rw [ite_eq_left hAcc] at h
      have hrs : rs = records := Outcome.row.inj h
      subst hrs
      exact ⟨rfl, hAcc⟩
    · rw [ite_eq_right hAcc] at h
      cases h

/-- Construct `ConcreteMainOriginCert setupOut rowCount original mask` directly from Stage-2
`completed` / `numbered` / `picked` + `PaidRow` + `MainHybridReturnedNormCm.Geometry` +
`SameMainField` + box bounds + rough cutoff! -/
def concreteMainOriginCert_of_stage2
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v k : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (c : Plan (u * v)) (a : Setting k (u * v))
    (hSameQ : (setupOut.main.PMain none).Q = a.s.Q)
    (hSameR : (setupOut.main.PMain none).r = a.s.r)
    (hSameD : a.s.n + 2 = nMain (u * v) + 2)
    (hSameF : HEq (BitYSetup.Field.Guard.F a.s) (setupOut.main.PMain none).form)
    (geometry : MainHybridReturnedNormCm.Geometry c a)
    (hFloorCut : RetimedMainFloorOverrideCm.rational (u * v) ≤
      FifthOwnRationalPopulation.rationalCutoff (u * v))
    (hTopV : ∀ p, (c.first a p).s.V ≤ LateUniformProbeFamily.width (u * v))
    (hLaterV : ∀ h j q (s : ZMod q), (c.later a q s h j).s.V ≤ LateUniformProbeFamily.width (u * v))
    (hFloorV : RetimedMainFloorOverrideCm.search (u * v) c.floor ≤ LateUniformProbeFamily.width (u * v))
    (hRoughCut : ∀ pr : ℕ, pr.Prime →
      pr ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) → ¬ pr ∣ u * v)
    {lo hi W fare minRows rowCount : ℕ}
    (completed : List (ReachedRow (u * v))) (numbered : List (Record (u * v)))
    (hIdx : completed.map ReachedRow.index = List.range' 0 rowCount)
    (hRecs : completed.map (ReachedRow.receipt lo hi) = numbered.map (frame lo hi))
    (hPaid : ∀ r ∈ completed, MainPaidSignedLedgerCm.PaidRow 0 MainSettledSettingCm.coordinates a.key
      lo hi a.s.Q a.s.r 20 W fare (source c a) r)
    (mask : List Bool) :
    ConcreteMainOriginCert setupOut rowCount
      ((((completed.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take
        (2 * minRows)).map Prod.fst) mask :=
  let original := (((completed.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take
    (2 * minRows)).map Prod.fst
  let F := concreteFamilyOfOpened setupOut
  { indexLt := fun r hrSel => by
      have hrOrig : r ∈ original := Wave3GConcreteGoldenStage4ExecPackCm.selected_mem hrSel
      have hrComp : r ∈ completed := (mem_picked_props hRecs hrOrig).1
      have hInRange : r.index ∈ List.range' 0 rowCount := hIdx ▸ List.mem_map_of_mem hrComp
      rcases List.mem_range'.mp hInRange with ⟨i, hi, hEq⟩
      omega
    receiptOf := fun r hrSel => by
      have hrOrig : r ∈ original := Wave3GConcreteGoldenStage4ExecPackCm.selected_mem hrSel
      have hProps := mem_picked_props hRecs hrOrig
      have hrComp : r ∈ completed := hProps.1
      have hAnsEx : ∃ records, r.answer = .row records := hProps.2
      let records := Classical.choose hAnsEx
      have hSaved : r.answer = .row records := Classical.choose_spec hAnsEx
      have hPaidEx := hPaid r hrComp
      let cand := Classical.choose hPaidEx
      have hCandSpec := Classical.choose_spec hPaidEx
      have hVerifiedA : CappedPrivateDescendantSlotCm.result a.s.Q a.s.r r.row cand = .row records := by
        obtain ⟨coins, tail, _, _, hAnsEq, _⟩ := hCandSpec
        exact hAnsEq.symm.trans hSaved
      have hVerifiedF : CappedPrivateDescendantSlotCm.result (F.proposal none).Q (F.proposal none).r
          r.row cand = .row records := by
        change CappedPrivateDescendantSlotCm.result (setupOut.main.PMain none).Q
          (setupOut.main.PMain none).r r.row cand = .row records
        rw [hSameQ, hSameR]
        exact hVerifiedA
      refine
        { records := records
          candidate := cand
          saved := hSaved
          verified := hVerifiedF
          units := ?_ }
      obtain ⟨coins, tail, hPrimes, _, _, _⟩ := hCandSpec
      obtain ⟨hCandRow, hPasses⟩ := result_eq_row_inv hVerifiedA
      have hPrimesRow : BitDirectPrivateSlots.primes (source c a) r.row.factors coins =
          some (.row records, tail) := by
        simpa only [show Classical.choose hPaidEx = .row records from hCandRow] using hPrimes
      have hUnits := ((BitPrivateRowVerify.passes_iff _ _ _ _ _ _).mp hPasses).2.1
      have hAtoms := mainHybrid_primes_atoms c a geometry hFloorCut hTopV hLaterV hFloorV
        (fun pe hpe => (r.row.legal pe hpe).1) hPrimesRow
      intro line hline at_ hat_
      refine ⟨?_, ?_⟩
      · have hEval : IsUnit (FifthRationalLedger.evalAtom (u * v) a.s.Q a.s.r at_) :=
          hUnits line hline at_ hat_
        have hResEq : ReachedNarrowCRTFieldProductsCm.residue F
            ⟨slotID (k := setupOut.groupedPool.aTailGrp.length + 2) none, r.index, at_⟩ =
            FifthRationalLedger.evalAtom (u * v) a.s.Q a.s.r at_ := by
          unfold ReachedNarrowCRTFieldProductsCm.residue
          rw [slot_exact]
          unfold Wave3GCRTFieldPacketLink.atAtom FifthRationalLedger.evalAtom
          change _ - _ * PublicAnchorGuards.point (u * v) (setupOut.main.PMain none).r
            (setupOut.main.PMain none).Q = _
          rw [hSameQ, hSameR]
        exact hResEq.symm ▸ hEval
      · intro e he
        obtain ⟨hPr, hLe⟩ := (hAtoms line hline at_ hat_).2.2 e he
        have hNotDiv : ¬ e.1 ∣ u * v := hRoughCut e.1 hPr hLe
        have hCop : e.1.Coprime (u * v) := hPr.coprime_iff_not_dvd.mpr hNotDiv
        exact (ZMod.isUnit_iff_coprime e.1 (u * v)).mpr hCop
    atomCert := fun r hrSel records hSaved line hline at_ hat_ => by
      have hrOrig : r ∈ original := Wave3GConcreteGoldenStage4ExecPackCm.selected_mem hrSel
      have hrComp : r ∈ completed := (mem_picked_props hRecs hrOrig).1
      obtain ⟨cand, coins, tail, hPrimes, _, hAnsEq, _⟩ := hPaid r hrComp
      have hVerifiedA : CappedPrivateDescendantSlotCm.result a.s.Q a.s.r r.row cand = .row records :=
        hAnsEq.symm.trans hSaved
      obtain ⟨hCandRow, _⟩ := result_eq_row_inv hVerifiedA
      rw [hCandRow] at hPrimes
      have hAtoms := mainHybrid_primes_atoms c a geometry hFloorCut hTopV hLaterV hFloorV
        (fun pe hpe => (r.row.legal pe hpe).1) hPrimes line hline at_ hat_
      exact ⟨validNorm_of_heq hSameD hSameF hAtoms.1, hAtoms.2.1, hAtoms.2.2⟩ }

/-! ## Section 2. Stage-2 `PreTrimSource` & `concretePresents_of_stage2` -/

/-- Build `Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t 0 cap completed` directly from the
Stage-1 screen visits and Stage-2 numbering/row identities. -/
@[expose] def preTrimSource_of_stage2
    {u v rawLen cap : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    {startClass : Classes u v} {ends : Fin rawLen → Classes u v}
    (t : Fibre startClass ends)
    (seed : Reduced (u * v))
    (visits : List (Visit seed))
    (complete : visits.length = rawLen)
    (initial : classEquiv seed = startClass)
    (classes : ∀ i : Fin visits.length,
      classEquiv (visits.get i).draw = (t (Fin.castLE complete.le i)).val)
    (completed : List (ReachedRow (u * v)))
    (hNumbered : completed.map ReachedRow.index = List.range' 0 completed.length)
    (hPayload : completed.map (fun r => r.row.original) =
      ((ReachedNarrowCRTTraceCm.fromVisits visits complete.le startClass initial t classes).take cap).map
        (fun r => r.row)) :
    Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t 0 cap completed :=
  { seed := seed
    visits := visits
    complete := complete
    initial := initial
    classes := classes
    numbered := hNumbered
    payload := hPayload }

/-- Prove the `presents` invariant for ANY ledger whose `original` is a `Sublist` of Stage-2
`completed` (in particular the trimmed `picked` list). -/
theorem concretePresents_of_stage2
    {u v rawLen cap : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    {startClass : Classes u v} {ends : Fin rawLen → Classes u v}
    {t : Fibre startClass ends}
    {completed : List (ReachedRow (u * v))}
    (src : Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t 0 cap completed)
    (flags : List Bool) (sameFlags : src.flags = flags)
    (l : Ledger (u * v))
    (hSub : l.original.Sublist completed) :
    ∀ r ∈ l.origins,
      ∃ i ∈ (Finset.univ : Finset (Fin rawLen)),
        i.val = ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags r.index :=
  Wave3GConcreteTrimmedAlignmentCm.present_of_sublist src flags sameFlags l hSub

/-- Direct `Stage34ExecInstBundle.presents` constructor for `buildStage4ConcreteLedger` when
`original` is the Stage-2 trimmed list `(((completed.zip (flags numbered)).filter Prod.snd).take (2 * minRows)).map Prod.fst`. -/
theorem concretePresents_of_buildStage4ConcreteLedger
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v cap minRows rowCount : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh)}
    {hA : History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (body : T) (cols0 countCall : ℕ)
    (ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body cols0)
    (hCountCall : concreteCountCall setupOut.groupedPool.aTailGrp.length cols0 ≤ countCall)
    (erasure : Store WideQualifiedMaskCm.Port Cell)
    (wideItems : List (WideReachedQueueArchiveCm.Item (u * v)))
    (ms : List ReachedNarrowMultiRuleFramesCm.Multi)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (aux ctx : T) (lo hi peelLimit : ℕ) (report : List Bool)
    (completed : List (ReachedRow (u * v))) (numbered : List (Record (u * v)))
    (mask : List Bool)
    (hLatch : erasure WidePeelFromErasureCm.latchSource =
      LaterBandTargetLatchCm.latch (LaterBandTargetLatchCm.missed report))
    (hShape : ((((completed.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take
      (2 * minRows)).map Prod.fst).length = mask.length)
    (hActualMask : erasure WideQualifiedMaskCm.maskPort = bits mask)
    (hPeelFits : ∀ r ∈ DescendantExpandedSparseCm.selected
        ((((completed.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take
          (2 * minRows)).map Prod.fst) mask,
      ∀ row, r.sparse 0 = some row →
        ReadyPeelFits peelLimit
          (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
            ReachedNarrowMultiRuleFramesCm.rules rowCount ms) row)
    (mainCert : ConcreteMainOriginCert setupOut rowCount
      ((((completed.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take
        (2 * minRows)).map Prod.fst) mask)
    (wideCert : ConcreteWideItemsCert setupOut rowCount wideItems)
    (narrowCert : ConcreteNarrowMultiCert setupOut rowCount ms pastItems frontItems)
    (src : Wave3GConcreteTrimmedAlignmentCm.PreTrimSource
      (selfFibre x.1 x.2.1) 0 cap completed)
    (flags : List Bool) (sameFlags : src.flags = flags) :
    ∀ (big : 1 < u * v),
      let ref := buildStage4ConcreteLedger big setupOut body cols0 countCall ready0
        hCountCall erasure wideItems ms pastItems frontItems aux ctx lo hi
        rowCount peelLimit report
        ((((completed.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take
          (2 * minRows)).map Prod.fst)
        mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert
      ∀ r ∈ ref.origins,
        ∃ i ∈ (Finset.univ : Finset (Fin (raw (u * v) (B privateRates) (ζ privateRates)))),
          i.val = ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags r.index := by
  intro big ref
  exact concretePresents_of_stage2 src flags sameFlags ref
    (Wave3GConcreteTrimmedAlignmentCm.trimmed_sublist completed (MainOutcomeBitsCm.flags numbered)
      (2 * minRows))

/-! ## Section 3. Stage-2/3 Mask Count `32 * units` & `CofinalFormedSparseQuotaCm.Quota` -/

/-- Exact count identity: when `xs.length = mask.length`,
`(DescendantExpandedSparseCm.selected xs mask).length = mask.count true`. -/
theorem selected_length_eq_count_true {α : Type} :
    ∀ (xs : List α) (mask : List Bool), xs.length = mask.length →
      (DescendantExpandedSparseCm.selected xs mask).length = mask.count true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, b :: bs, h => by
    have hLen : xs.length = bs.length := Nat.succ.inj h
    cases b
    · simpa [DescendantExpandedSparseCm.selected, List.count_cons] using
        selected_length_eq_count_true xs bs hLen
    · simpa [DescendantExpandedSparseCm.selected, List.count_cons] using
        congrArg Nat.succ (selected_length_eq_count_true xs bs hLen)

/-- Direct retained-row qualification bound: if every retained row in `original` is qualified
(`∀ b ∈ mask, b = true`) and `32 * units (B privateRates) (u * v) ≤ original.length`, then
`32 * units (B privateRates) (u * v) ≤ mask.count true`. -/
theorem concreteMaskCount32_of_all_true
    {u v : ℕ} (privateRates : Parameters)
    {original : List (ReachedRow (u * v))} {mask : List Bool}
    (hShape : original.length = mask.length)
    (hAllTrue : ∀ b ∈ mask, b = true)
    (hOrigGe : 32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ original.length) :
    32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ mask.count true := by
  have hCountEq : mask.count true = mask.length :=
    List.count_eq_length.mpr (fun b hb => (hAllTrue b hb).symm)
  omega

/-- Stage-2/3 `32 * units ≤ mask.count true` + non-miss theorem from `stage3_aux_to_count_and_no_miss`:
when `¬ concreteAuxBad`, delivers `out tagAt ≠ [Exit.short.tag]`,
`32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ reference.mask.count true`,
and `¬ LaterBandTargetLatchCm.missed report`! -/
theorem concreteMaskCount32_of_stage23
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v kFam : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (margin : ℚ) (before fresh : ℕ)
    (large : 64 ≤ (u * v).size) (env : 0 < FifthIncoming.envSize (Wave3GConcreteOpeningWiringCm.MWide (B column) (u * v)))
    (excl : PhysicalRootedLaw.Tape → Wave3GPrivateTenMask.Mask (u * v))
    (phys : PhysicalStage34Readers (u := u) (v := v) column privateRates)
    (wideRawOf : WidePoolOut → Option FreshAuxReachedLawCm.Raw)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh))
    (a : WidePoolOut) (mid1 : List Bool)
    (hpfx : (pfxWidePool rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) = some (a, mid1))
    (hadmitA : admitOnTail (B privateRates) (ζ privateRates) excl (x.1, x.2.1) a)
    (c : RelaxedDispatchCm.Mount (u * v)) (mid2 : List Bool)
    (hwide : (goldenWidePool (B column) (u * v)
      (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v))).read mid1 =
      some (some c, mid2))
    (afterWideProbe afterMain mid4 midN : List Bool)
    (wWide : Option (List Bool)) (mainRecs : List (Record (u * v)))
    (hProbe : (rWideProbe (B column) (u * v) (wideRawOf a)).read mid2 = some (wWide, afterWideProbe))
    (hMainRead : (phys.mainCascadeReader a.1 ((a.2, wideRawOf a), wWide)).read afterWideProbe =
      some (mainRecs, afterMain))
    (hMidDepth : (concreteWideMidStep column privateRates phys wideRawOf (x.1, x.2.1) a).depth ≤
      wideBudgetThird column fresh (u * v))
    (hgood : concreteWideGood rh grh column privateRates margin large env
      (wideBudgetThird column fresh (u * v))
      (phys.trimmedMainOf (x.1, x.2.1) a
        (Wave3GConcreteGoldenStage3ExecPackCm.embedRecordsInWidePoolOut a mainRecs)))
    (outs : List (Outcome (u * v) Word))
    (hqueue : (WideReachedQueueBookCm.reader c
      (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v))
        (phys.trimmedMainOf (x.1, x.2.1) a
          (Wave3GConcreteGoldenStage3ExecPackCm.embedRecordsInWidePoolOut a mainRecs)))).read afterMain =
      some (outs, mid4))
    (F : Family (u * v) kFam) (f : T)
    (reference : Ledger (u * v)) (caps : PrivateMixedRationalTailCm.Caps) (budget q : ℕ)
    (positive : 0 < q) (seed : ZMod (u * v))
    (slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F f))
    (fair : Stream) (cursor : ℕ)
    (narrowCerts : List PrivateCompletionMaskCm.Certificate)
    (report : List Bool) (rem : List Bool)
    (hLeafDepth : (phys.narrowLeafReader (x.1, x.2.1) a
      (Wave3GConcreteGoldenStage3ExecPackCm.embedRecordsInWidePoolOut a mainRecs) c outs).depth ≤
      wideBudgetThird column fresh (u * v))
    (hnext : (phys.narrowLeafReader (x.1, x.2.1) a
      (Wave3GConcreteGoldenStage3ExecPackCm.embedRecordsInWidePoolOut a mainRecs) c outs).read mid4 =
      some (⟨narrowCerts, report, reference.count⟩, rem))
    {outWide : Option FreshAuxReachedLawCm.Raw}
    (hAfterSetup : (pfxAfterSetup rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) =
      some ((a.1, ((a.2, outWide), wWide)), afterWideProbe))
    (hMainReadOut : (phys.mainCascadeReader a.1 ((a.2, outWide), wWide)).read afterWideProbe =
      some (mainRecs, afterMain))
    (hWideQueueRead : (phys.wideQueueReader a.1 ((a.2, outWide), wWide) mainRecs).read afterMain =
      some (outs, midN))
    (hTailNDepth : ∀ p, (concreteTailN column privateRates phys p).depth ≤
      narrowTailBudget column fresh (u * v))
    (hBandDepth : ∀ i : Fin column.descending.length,
      (phys.narrowBandReaders (x.1, x.2.1) (a.1, (((a.2, outWide), wWide), mainRecs, outs)) i).depth ≤
        narrowBandBudget column fresh (u * v))
    (hBandMean : ∀ i : Fin column.descending.length,
      (phys.narrowBandReaders (x.1, x.2.1) (a.1, (((a.2, outWide), wWide), mainRecs, outs)) i).mean
        (fun b => indicator (b = true)) ≤ narrowBandThreshold column)
    (hNLen : (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
      (phys.narrowBandReaders (x.1, x.2.1)
        (a.1, (((a.2, outWide), wWide), mainRecs, outs)))).depth ≤ midN.length)
    (hMissLatch : ∀ remMiss,
      (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
        (phys.narrowBandReaders (x.1, x.2.1)
          (a.1, (((a.2, outWide), wWide), mainRecs, outs)))).read midN =
        some (false, remMiss) → ¬ LaterBandTargetLatchCm.missed report)
    (out : Store PrivateMixedDriverTailCm.Tape Cell)
    (tag : out PrivateMixedDriverTailCm.tagAt =
      [(chosen reference caps budget q positive seed slots fair cursor).tag])
    (price : q ≤ 32 * wideColumns privateRates (u * v))
    (complete : ∀ p ∈ (CappedPrivateDescendantDemandCm.requests (wideLower column (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v))
        (phys.trimmedMainOf (x.1, x.2.1) a
          (Wave3GConcreteGoldenStage3ExecPackCm.embedRecordsInWidePoolOut a mainRecs))).flatten,
      p ≤ wideTop (u * v) → PrivateCompletionMaskCm.covered narrowCerts p = true)
    (noFactor : ¬ WideReachedQueueBookCm.foundFactor outs)
    {beforeMask model : Store WideQualifiedMaskCm.Port Cell} {liveWork modelWork : ℕ}
    (erased : WideErasureUseCm.block.Exec beforeMask reference.resident.erasure liveWork)
    (measured : WideErasureUseCm.block.Exec beforeMask model modelWork)
    (mask : model WideQualifiedMaskCm.maskPort = bits
      (SuccessfulDescendantMaskCm.mask
        (phys.trimmedMainOf (x.1, x.2.1) a
          (Wave3GConcreteGoldenStage3ExecPackCm.embedRecordsInWidePoolOut a mainRecs))
        (WideCompletionGateCm.qualified report
          (CofinalWideFirstErasureCm.wideCerts
            (WideMainDemandCm.primes (wideTop (u * v))
              (FifthOwnRationalPopulation.rationalCutoff (u * v))
              (phys.trimmedMainOf (x.1, x.2.1) a
                (Wave3GConcreteGoldenStage3ExecPackCm.embedRecordsInWidePoolOut a mainRecs)))
            1 (WideAuxJobInputCm.origin phys.rowCount (u * v)) outs)
          narrowCerts)
        (wideLower column (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)))) :
    let rdr := concreteStage34RawReaders column privateRates phys wideRawOf
    ¬ concreteAuxBad rh grh column privateRates margin before fresh large env excl
        rdr.rawMidStep rdr.mainOf rdr.occurrence rdr.ordinal rdr.rawNextLeaf
        rdr.dfltCN rdr.rawTailN rdr.rawRsN x →
      out PrivateMixedDriverTailCm.tagAt ≠ [Exit.short.tag] ∧
      32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ reference.mask.count true ∧
      ¬ LaterBandTargetLatchCm.missed report :=
  stage3_aux_to_count_and_no_miss rh grh column privateRates margin before fresh large env excl
    phys wideRawOf x a mid1 hpfx hadmitA c mid2 hwide afterWideProbe afterMain mid4 midN wWide
    mainRecs hProbe hMainRead hMidDepth hgood outs hqueue F f reference caps budget q positive
    seed slots fair cursor narrowCerts report rem hLeafDepth hnext hAfterSetup hMainReadOut
    hWideQueueRead hTailNDepth hBandDepth hBandMean hNLen hMissLatch out tag price complete
    noFactor erased measured mask

/-- Discharge `CofinalFormedSparseQuotaCm.Quota l.records l.count` from
`ranked l.records ≤ units (B privateRates) (u * v)` and `32 * units ≤ l.mask.count true`. -/
theorem concreteQuota_of_maskCount {u v : ℕ} (privateRates : Parameters)
    (l : Ledger (u * v))
    (hCols : CofinalFormedSparseQuotaCm.ranked l.records ≤
      LatePrivateCutoffs.units (B privateRates) (u * v))
    (hMaskCount : 32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ l.mask.count true) :
    CofinalFormedSparseQuotaCm.Quota l.records l.count :=
  CofinalFormedSparseQuotaCm.native l hCols hMaskCount

/-! ## Section 4. `clearSourceD` Stage-2+3 Fibre Replay & `ExactMemberStage4Inputs` + `anchorLedgerEq` -/

/-- `clearSourceD`-aware Stage 2 + Stage 3 per-fibre replay: combines
`Wave3GConcreteGoldenStage2ReadyCm.stage2_fibre_replay_clearD`, `stage3_exec_from_mPrep`,
and `stage3_fibre_invariance` for every fibre member `t : Fibre startClass (endpointClasses startClass draws)`. -/
theorem stage23_fibre_executed_replay_clearD
    {u v rawLen k S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (column : Parameters) (margin : ℚ)
    (startClass : Classes u v) (draws : Fin rawLen → Classes u v)
    (aBits afterA : List Bool) (hA : History)
    (hreadA : (screens rh cg (classEquiv.symm startClass)
      (fun i => classEquiv.symm (draws i)) empty).read aBits = some (.complete hA, afterA))
    (hunit : IsUnit ((canonical startClass).norm : A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      startClass * T ^ 2 = startClass * (draws i) ^ 2 →
      IsUnit ((canonical T).norm : A u v))
    {q : Query} (hqN : q.N = u * v)
    {c : Plan q.N} {a : Setting k q.N} {cost : ℕ → ℕ → ℕ} {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : q.N.size + 1 ≤ W)
    (outputFits : BitTape.Private.Source.output q.N (desk q.N U) (fuel q.N) ≤ W)
    (lo hi M minRows : ℕ)
    (rowsA : List (Row q.N))
    (hCapA : (hqN ▸ rowsA : List (Row (u * v))).map
      (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap)
    (afterWideProbe cMain tailMain : List Bool) (receipts : List T)
    (hObsA : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rowsA).read afterWideProbe =
      some (receipts, tailMain))
    (hSplitA : afterWideProbe = cMain ++ tailMain)
    (completedA : List (ReachedRow q.N)) (numberedA : List (Record q.N))
    (hRecsA : completedA.map (ReachedRow.receipt lo hi) = receipts)
    (hPrintedA : receipts = numberedA.map (frame lo hi))
    (hNoFactorA : MainFactorPickCm.first numberedA = none)
    (mRecA mPrepA : Store CofinalWinningDriverCm.Tape Cell)
    (historyFirstA : Store CofinalHistoryJobsMountCm.History Cell)
    (hPostA : Stage2PrepPost mRecA mPrepA lo hi minRows rowsA.length numberedA completedA historyFirstA)
    (reference : Ledger (u * v)) (commonFair : Stream) (commonCursor : ℕ)
    (flags : List Bool) (cWideRef cNarRef : List Bool)
    (t : Fibre startClass (endpointClasses startClass draws))
    (rowsT : List (Row q.N))
    (hCapT : ∀ hT,
      (screens rh cg (classEquiv.symm startClass)
        (fun i => classEquiv.symm (t i).val) empty).read aBits = some (.complete hT, afterA) →
      (hqN ▸ rowsT : List (Row (u * v))).map
        (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap)
    (hFitT : ∀ row ∈ rowsT, row.original.endpoint.a ≤ q.N)
    (startStore : Store Compact.Stack Cell)
    (outPreludeT : Store CofinalGroupedAndWideCm.Tape Cell)
    (keyWorkT : ℕ)
    (hLiveT : CofinalMainSignedSchedulerCm.admitted
      (peek (overlay link (mainStart startStore) outPreludeT)) = true)
    (hKeyT : CofinalMainResidentFeedCm.block.Exec (overlay link (mainStart startStore) outPreludeT)
      (CofinalMainSignedContextCm.start (clearSourceD outPreludeT) a.key lo hi []) keyWorkT)
    (hPlanT : outPreludeT savedPlanPort = tape (saved q))
    (hSavedRowsT : outPreludeT (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (rowsT.map fun row =>
        FullPrivateParityCm.augmented row.retained)).reverse)
    (hRecFitsT : ∀ completedT : List (ReachedRow q.N),
      completedT.map ReachedRow.row = rowsT →
      completedT.map ReachedRow.index = List.range' 0 rowsT.length →
      completedT.map (ReachedRow.receipt lo hi) = receipts →
      MainReceiptProjectionCm.fits lo hi M completedT)
    (mPrepT : Store CofinalWinningDriverCm.Tape Cell)
    (historyFirstT : Store CofinalHistoryJobsMountCm.History Cell)
    (hPrepStepT : ∀ (completedT : List (ReachedRow q.N)) (numberedT : List (Record q.N)),
      completedT.map ReachedRow.row = rowsT →
      completedT.map (ReachedRow.receipt lo hi) = receipts →
      receipts = numberedT.map (frame lo hi) →
      let outMainT := CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore (clearSourceD outPreludeT) q.N lo hi rowsT.length a.key
          (batch (ReachedRow.output 0 lo hi) completedT).reverse)
        (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
      let mST := overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT
      let mRecT := overlay receipt mST
        (CofinalMainReceiptMountCm.installed (fun p => mST (.inr p))
          (batch (ReachedRow.receipt lo hi) completedT).reverse)
      mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
        mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) ∧
      mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
        mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) ∧
      mRecT CofinalWidePortsMountCm.savedAt = mRecA CofinalWidePortsMountCm.savedAt ∧
      (∃ wPrepT,
        (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
          mRecT mPrepT [] wPrepT ∧
        Stage2PrepPost mRecT mPrepT lo hi minRows rowsT.length numberedT completedT historyFirstT))
    (hFitsFactorT : ∀ (numberedT : List (Record q.N)),
      MainFactorPickCm.first numberedT = none → MainFactorPickCm.Fits lo hi M numberedT)
    (hReadHistT : ∀ (mRecT : Store CofinalWinningDriverCm.Tape Cell) (numberedT : List (Record q.N)),
      (∃ wPrepT, (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
        mRecT mPrepT [] wPrepT) →
      MainFactorPickCm.first numberedT = none →
      mRecT CofinalWideFirstMainFactorMountCm.historyAt =
        (batch (HistoryDemandSurveyCm.mainFrame lo hi) numberedT).reverse)
    (inpT : PostStage2Stage3Inputs (N := q.N) column margin mPrepT)
    (hCoinsT :
      (∀ cW leftW wW, MainInternalFreshTape.toList _ inpT.bookWide = cW ++ leftW →
        Draw.Covers inpT.fairWide 0 cW →
        CofinalWinningPostNarrowCm.wideRun.Exec mPrepT inpT.mWide cW wW →
        cW = cWideRef) ∧
      inpT.narrow.front ++ inpT.narrow.tail = cNarRef)
    (ledgerT : Ledger (u * v))
    (mainField : reference.windows.field = ledgerT.windows.field)
    (mainRows : ReachedNarrowCRTMainTranscriptCm.observed reference.original =
      ReachedNarrowCRTMainTranscriptCm.observed ledgerT.original)
    (maskEq : reference.resident.erasure WideQualifiedMaskCm.maskPort =
      ledgerT.resident.erasure WideQualifiedMaskCm.maskPort)
    (rulesEq : WideCompletionGateCm.eligible reference.report reference.resident.wide ++
        reference.resident.narrow =
      WideCompletionGateCm.eligible ledgerT.report ledgerT.resident.wide ++
        ledgerT.resident.narrow)
    (probesEq : reference.resident.probes.tree = ledgerT.resident.probes.tree)
    (fair : Stream) (cursor : ℕ)
    (suffix : Fair.drop cursor fair = Fair.drop commonCursor commonFair)
    {ss : List (ReachedRow (u * v))}
    (src : Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t 0 cap ss)
    (sameFlags : src.flags = flags)
    (hsub : ledgerT.original.Sublist ss) :
    ∃ (hT : History) (execT : Stage23Executed (N := q.N) startStore outPreludeT),
      (screens rh cg (classEquiv.symm startClass)
        (fun i => classEquiv.symm (t i).val) empty).read aBits = some (.complete hT, afterA) ∧
      execT.cMain = cMain ∧
      execT.cWide = cWideRef ∧
      execT.narrow.front ++ execT.narrow.tail = cNarRef ∧
      execT.mScan2 = CofinalOddNarrowRunCm.returned
        (CofinalWideUniformDemandAppendCm.write
          (CofinalWidePortsMountCm.write inpT.mWide CofinalPostNarrowRulesCm.maskReceipt
            (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt))
          CofinalWideFirstHistoryCm.ledger
          ((WideNarrowHistoryCm.output inpT.loInst inpT.hiInst inpT.rsInst).reverse ++
            (CofinalWidePortsMountCm.write inpT.mWide CofinalPostNarrowRulesCm.maskReceipt
              (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt)) CofinalWideFirstHistoryCm.ledger))
        (CofinalOddNarrowReachedClockCm.done inpT.narrow) ∧
      mPrepT CofinalOversampleMainTrimCm.driverHistoryAt =
        mPrepA CofinalOversampleMainTrimCm.driverHistoryAt ∧
      mPrepT CofinalOversampleMainTrimCm.driverWideAt =
        mPrepA CofinalOversampleMainTrimCm.driverWideAt ∧
      mPrepT CofinalPrepareReceiptsCm.stockReceipt =
        mPrepA CofinalPrepareReceiptsCm.stockReceipt ∧
      mPrepT CofinalPrepareReceiptsCm.solverQuota =
        mPrepA CofinalPrepareReceiptsCm.solverQuota ∧
      Common reference ledgerT ∧
      Draw.Covers fair cursor
        (DescendantExpandedSparseCm.sparseCoins reference.records reference.count
          commonFair commonCursor) ∧
      Nonempty (Aligned startClass t
        (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags) ledgerT) ∧
      (∀ r ∈ ledgerT.origins, ∃ i ∈ (Finset.univ : Finset (Fin rawLen)),
        i.val = ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags r.index) := by
  obtain ⟨hT, hreadT, _, hReplayT⟩ :=
    stage2_fibre_replay_clearD rh cg startClass draws aBits afterA hA hreadA hunit hnoEarlySlot
      hqN mounted ready paid inputFits outputFits lo hi M minRows rowsA hCapA
      afterWideProbe cMain tailMain receipts hObsA hSplitA completedA numberedA
      hRecsA hPrintedA hNoFactorA mRecA mPrepA historyFirstA hPostA t
  obtain ⟨completedT, numberedT, mRecT, wMainT, wRecT, wPrepT,
    hMainT, hContT, hRecT, hPrepT, _, _, hNoFacT,
    hHistEq, hWideEq, hStockEq, hQuotaEq, _, _, _, _, _, _⟩ :=
    hReplayT rowsT (hCapT hT hreadT) hFitT startStore outPreludeT keyWorkT
      hLiveT hKeyT hPlanT hSavedRowsT hRecFitsT mPrepT historyFirstT hPrepStepT
  obtain ⟨cWideT, leftWideT, hSplitW, hCovW, hWideT, hScan1T, hFound1T, hMirT, hInstT,
    hNarT, _, hScan2T, hFound2T⟩ :=
    stage3_exec_from_mPrep column margin mPrepT inpT
  have hcWideEq : cWideT = cWideRef := hCoinsT.1 cWideT leftWideT _ hSplitW hCovW hWideT
  have hcNarEq : inpT.narrow.front ++ inpT.narrow.tail = cNarRef := hCoinsT.2
  let mMirT := CofinalWidePortsMountCm.write inpT.mWide CofinalPostNarrowRulesCm.maskReceipt
    (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt)
  let mInstT := CofinalWideUniformDemandAppendCm.write mMirT CofinalWideFirstHistoryCm.ledger
    ((WideNarrowHistoryCm.output inpT.loInst inpT.hiInst inpT.rsInst).reverse ++
      mMirT CofinalWideFirstHistoryCm.ledger)
  let mNarT := CofinalOddNarrowRunCm.returned mInstT
    (CofinalOddNarrowReachedClockCm.done inpT.narrow)
  let outMainT := CofinalMainSignedContextCm.bank
    (CofinalMainSignedMountCm.finishStore (clearSourceD outPreludeT) q.N lo hi rowsT.length a.key
      (batch (ReachedRow.output 0 lo hi) completedT).reverse)
    (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
  let execT : Stage23Executed (N := q.N) startStore outPreludeT :=
    { outMain := outMainT
      mRec := mRecT
      mPrep := mPrepT
      mWide := inpT.mWide
      mScan1 := inpT.mWide
      mMir := mMirT
      mInst := mInstT
      mNar := mNarT
      mScan2 := mNarT
      lo := lo
      hi := hi
      M := M
      rows := numberedT
      cMain := cMain
      cWide := cWideT
      narrow := inpT.narrow
      wMain := wMainT
      wRec := wRecT
      wPrep := wPrepT
      wWide := CofinalWideSharpPrefixRateCm.price (wideRates column margin)
        inpT.qWide ⟨inpT.xWide, rfl⟩ inpT.uWide inpT.loWide inpT.hiWide
        inpT.firstLoWide inpT.firstHiWide inpT.KWide inpT.mainWide
      wScan1 := WideReachedFactorReturnCm.inspectFee inpT.xs1 inpT.B1 + 1 + 3
      wMir := 3 * (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4
      wInst := CofinalWideUniformDemandAppendCm.cost inpT.loInst inpT.hiInst inpT.roomInst inpT.rsInst
      wScan2 := WideReachedFactorReturnCm.inspectFee inpT.xs2 inpT.B2 + 1 + 3
      hMain := hMainT
      hCont := hContT
      hRec := hRecT
      fits := hFitsFactorT numberedT hNoFacT
      read := hReadHistT mRecT numberedT ⟨wPrepT, hPrepT⟩ hNoFacT
      noMainFactor := hNoFacT
      hPrep := hPrepT
      hWide := hWideT
      hScan1 := hScan1T
      scan1NotFound := hFound1T
      hMir := hMirT
      hInst := hInstT
      narrowInput := inpT.hNarrowIn
      narrowDone := rfl
      hScan2 := hScan2T
      scan2NotFound := hFound2T }
  obtain ⟨_, _, hCom, hCov, hAl, hPres⟩ :=
    stage3_fibre_invariance rh cg startClass draws aBits afterA hA hreadA hunit hnoEarlySlot
      lo hi (hqN ▸ c) (hqN ▸ a) (hqN ▸ rowsA) hCapA reference commonFair commonCursor flags
      cWideRef cNarRef t ledgerT cWideT (inpT.narrow.front ++ inpT.narrow.tail)
      hcWideEq hcNarEq mainField mainRows maskEq rulesEq probesEq fair cursor suffix
      src sameFlags hsub
  exact ⟨hT, execT, hreadT, rfl, hcWideEq, hcNarEq, rfl, hHistEq, hWideEq, hStockEq, hQuotaEq,
    hCom, hCov, hAl, hPres⟩

/-- Deterministic upper bound on `MainReachedFactorReturnCm.scanFee lo hi M rs` from `Fits lo hi M rs`. -/
@[expose] def stage2ScanFeeCap (M rowsLen : ℕ) : ℕ :=
  let n := rowsLen * (M + 1)
  (3 * n + 4 + 1 + (n + 1)) + 1 + Walk.price MainFactorPickCm.program M rowsLen

/-- Deterministic upper bound on `stage4TotalStagesWork` using `stage2ScanFeeCap M rowsLen`. -/
@[expose] def stage4TotalStagesWorkCap (M rowsLen : ℕ)
    (wFirst wGrouped wPrelude wMain wRec wPrep : ℕ)
    (wWide wScan1 wMir wInst wNar wScan2 wMix wRes : ℕ) : ℕ :=
  let wBody := (wWide + 1 + wScan1) + 1 +
    ((((wMir + 1 + wInst) + 1 + wNar) + 1 +
      (wScan2 + 1 + ((wMix + 1 + wRes) + 2))) + 2)
  wFirst + wGrouped + wPrelude + wMain +
    ((wRec + 1 +
      ((1 + 1 + (stage2ScanFeeCap M rowsLen + 1 + 3)) + 1 +
        (((wPrep + 1 + wBody) + 2) + 1 + ((TreeIO.tape T.nil).length + 2)))) + 2)

theorem scanFee_le_stage2ScanFeeCap {N : ℕ} (lo hi M : ℕ) (rs : List (Record N))
    (hFits : MainFactorPickCm.Fits lo hi M rs) :
    MainReachedFactorReturnCm.scanFee lo hi M rs ≤ stage2ScanFeeCap M rs.length := by
  have hLen : (batch (HistoryDemandSurveyCm.mainFrame lo hi) rs).length ≤ rs.length * (M + 1) :=
    Packing.batch_length (HistoryDemandSurveyCm.mainFrame lo hi) rs (fun r hr => (hFits.2 r hr).1)
  unfold MainReachedFactorReturnCm.scanFee stage2ScanFeeCap
  dsimp only
  omega

theorem landingBill_stage4TotalStagesWork_le_cap {N : ℕ}
    (sMax pMax lo hi M rowsLen : ℕ) (rows : List (Record N))
    (wFirst wGrouped wPrelude : ℕ)
    {wMain₁ wMain₂ wRec₁ wRec₂ wPrep₁ wPrep₂ wWide wScan1 wMir wInst wNar wScan2
      wMix₁ wMix₂ wRes₁ wRes₂ : ℕ}
    (hScan : MainReachedFactorReturnCm.scanFee lo hi M rows ≤ stage2ScanFeeCap M rowsLen)
    (hMain : wMain₁ ≤ wMain₂) (hRec : wRec₁ ≤ wRec₂) (hPrep : wPrep₁ ≤ wPrep₂)
    (hMix : wMix₁ ≤ wMix₂) (hRes : wRes₁ ≤ wRes₂) :
    Wave3GConcreteRunsFromLandingCm.landingBill N sMax pMax
      (stage4TotalStagesWork lo hi M rows wFirst wGrouped wPrelude
        wMain₁ wRec₁ wPrep₁ wWide wScan1 wMir wInst wNar wScan2 wMix₁ wRes₁) ≤
    Wave3GConcreteRunsFromLandingCm.landingBill N sMax pMax
      (stage4TotalStagesWorkCap M rowsLen wFirst wGrouped wPrelude
        wMain₂ wRec₂ wPrep₂ wWide wScan1 wMir wInst wNar wScan2 wMix₂ wRes₂) := by
  unfold Wave3GConcreteRunsFromLandingCm.landingBill stage4TotalStagesWork stage4TotalStagesWorkCap
  dsimp only
  omega

/-- Work-bounded upgrade of `stage23_fibre_executed_replay_clearD` using
`Wave3GConcreteGoldenPostScan2WorkCm.stage2_fibre_replay_clearD_bounded`, exposing deterministic
upper bounds on `execT.wMain`, `execT.wRec`, `execT.wPrep`, and `scanFee lo hi M execT.rows`
together with exact equalities for all Stage-3 work fields! -/
theorem stage23_fibre_executed_replay_clearD_bounded
    {u v rawLen k S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (column : Parameters) (margin : ℚ)
    (startClass : Classes u v) (draws : Fin rawLen → Classes u v)
    (aBits afterA : List Bool) (hA : History)
    (hreadA : (screens rh cg (classEquiv.symm startClass)
      (fun i => classEquiv.symm (draws i)) empty).read aBits = some (.complete hA, afterA))
    (hunit : IsUnit ((canonical startClass).norm : A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      startClass * T ^ 2 = startClass * (draws i) ^ 2 →
      IsUnit ((canonical T).norm : A u v))
    {q : Query} (hqN : q.N = u * v)
    {c : Plan q.N} {a : Setting k q.N} {cost : ℕ → ℕ → ℕ} {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : q.N.size + 1 ≤ W)
    (outputFits : BitTape.Private.Source.output q.N (desk q.N U) (fuel q.N) ≤ W)
    (lo hi M minRows : ℕ)
    (rowsA : List (Row q.N))
    (hCapA : (hqN ▸ rowsA : List (Row (u * v))).map
      (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap)
    (afterWideProbe cMain tailMain : List Bool) (receipts : List T)
    (hObsA : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rowsA).read afterWideProbe =
      some (receipts, tailMain))
    (hSplitA : afterWideProbe = cMain ++ tailMain)
    (completedA : List (ReachedRow q.N)) (numberedA : List (Record q.N))
    (hRecsA : completedA.map (ReachedRow.receipt lo hi) = receipts)
    (hPrintedA : receipts = numberedA.map (frame lo hi))
    (hNoFactorA : MainFactorPickCm.first numberedA = none)
    (mRecA mPrepA : Store CofinalWinningDriverCm.Tape Cell)
    (historyFirstA : Store CofinalHistoryJobsMountCm.History Cell)
    (hPostA : Stage2PrepPost mRecA mPrepA lo hi minRows rowsA.length numberedA completedA historyFirstA)
    (reference : Ledger (u * v)) (commonFair : Stream) (commonCursor : ℕ)
    (flags : List Bool) (cWideRef cNarRef : List Bool)
    (t : Fibre startClass (endpointClasses startClass draws))
    (rowsT : List (Row q.N))
    (hCapT : ∀ hT,
      (screens rh cg (classEquiv.symm startClass)
        (fun i => classEquiv.symm (t i).val) empty).read aBits = some (.complete hT, afterA) →
      (hqN ▸ rowsT : List (Row (u * v))).map
        (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap)
    (hFitT : ∀ row ∈ rowsT, row.original.endpoint.a ≤ q.N)
    (startStore : Store Compact.Stack Cell)
    (outPreludeT : Store CofinalGroupedAndWideCm.Tape Cell)
    (keyWorkT overheadT wPrepCap : ℕ)
    (hLiveT : CofinalMainSignedSchedulerCm.admitted
      (peek (overlay link (mainStart startStore) outPreludeT)) = true)
    (hKeyT : CofinalMainResidentFeedCm.block.Exec (overlay link (mainStart startStore) outPreludeT)
      (CofinalMainSignedContextCm.start (clearSourceD outPreludeT) a.key lo hi []) keyWorkT)
    (hPlanT : outPreludeT savedPlanPort = tape (saved q))
    (hSavedRowsT : outPreludeT (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (rowsT.map fun row =>
        FullPrivateParityCm.augmented row.retained)).reverse)
    (hRecFitsT : ∀ completedT : List (ReachedRow q.N),
      completedT.map ReachedRow.row = rowsT →
      completedT.map ReachedRow.index = List.range' 0 rowsT.length →
      completedT.map (ReachedRow.receipt lo hi) = receipts →
      MainReceiptProjectionCm.fits lo hi M completedT)
    (hLocalFitsT : ∀ completedT : List (ReachedRow q.N),
      completedT.map ReachedRow.row = rowsT →
      completedT.map ReachedRow.index = List.range' 0 rowsT.length →
      completedT.map (ReachedRow.receipt lo hi) = receipts →
      ∀ data ∈ completedT, ∀ {answer coins tail},
        BitDirectPrivateSlots.primes (MainHybridReaderCm.source c a) data.row.factors coins =
          some (answer, tail) →
        MainPaidSignedLedgerCm.lapPrice 0 MainSettledSettingCm.coordinates a.key lo hi
          data.index a.s.Q a.s.r 20 W 0 data.row answer + 2 ≤ overheadT)
    (mPrepT : Store CofinalWinningDriverCm.Tape Cell)
    (historyFirstT : Store CofinalHistoryJobsMountCm.History Cell)
    (hPrepStepT : ∀ (completedT : List (ReachedRow q.N)) (numberedT : List (Record q.N)),
      completedT.map ReachedRow.row = rowsT →
      completedT.map (ReachedRow.receipt lo hi) = receipts →
      receipts = numberedT.map (frame lo hi) →
      let outMainT := CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore (clearSourceD outPreludeT) q.N lo hi rowsT.length a.key
          (batch (ReachedRow.output 0 lo hi) completedT).reverse)
        (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
      let mST := overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT
      let mRecT := overlay receipt mST
        (CofinalMainReceiptMountCm.installed (fun p => mST (.inr p))
          (batch (ReachedRow.receipt lo hi) completedT).reverse)
      mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
        mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) ∧
      mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
        mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) ∧
      mRecT CofinalWidePortsMountCm.savedAt = mRecA CofinalWidePortsMountCm.savedAt ∧
      (∃ wPrepT, wPrepT ≤ wPrepCap ∧
        (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
          mRecT mPrepT [] wPrepT ∧
        Stage2PrepPost mRecT mPrepT lo hi minRows rowsT.length numberedT completedT historyFirstT))
    (hFitsFactorT : ∀ (numberedT : List (Record q.N)),
      MainFactorPickCm.first numberedT = none → MainFactorPickCm.Fits lo hi M numberedT)
    (hReadHistT : ∀ (mRecT : Store CofinalWinningDriverCm.Tape Cell) (numberedT : List (Record q.N)),
      (∃ wPrepT, (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
        mRecT mPrepT [] wPrepT) →
      MainFactorPickCm.first numberedT = none →
      mRecT CofinalWideFirstMainFactorMountCm.historyAt =
        (batch (HistoryDemandSurveyCm.mainFrame lo hi) numberedT).reverse)
    (inpT : PostStage2Stage3Inputs (N := q.N) column margin mPrepT)
    (hCoinsT :
      (∀ cW leftW wW, MainInternalFreshTape.toList _ inpT.bookWide = cW ++ leftW →
        Draw.Covers inpT.fairWide 0 cW →
        CofinalWinningPostNarrowCm.wideRun.Exec mPrepT inpT.mWide cW wW →
        cW = cWideRef) ∧
      inpT.narrow.front ++ inpT.narrow.tail = cNarRef)
    (ledgerT : Ledger (u * v))
    (mainField : reference.windows.field = ledgerT.windows.field)
    (mainRows : ReachedNarrowCRTMainTranscriptCm.observed reference.original =
      ReachedNarrowCRTMainTranscriptCm.observed ledgerT.original)
    (maskEq : reference.resident.erasure WideQualifiedMaskCm.maskPort =
      ledgerT.resident.erasure WideQualifiedMaskCm.maskPort)
    (rulesEq : WideCompletionGateCm.eligible reference.report reference.resident.wide ++
        reference.resident.narrow =
      WideCompletionGateCm.eligible ledgerT.report ledgerT.resident.wide ++
        ledgerT.resident.narrow)
    (probesEq : reference.resident.probes.tree = ledgerT.resident.probes.tree)
    (fair : Stream) (cursor : ℕ)
    (suffix : Fair.drop cursor fair = Fair.drop commonCursor commonFair)
    {ss : List (ReachedRow (u * v))}
    (src : Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t 0 cap ss)
    (sameFlags : src.flags = flags)
    (hsub : ledgerT.original.Sublist ss) :
    ∃ (hT : History) (execT : Stage23Executed (N := q.N) startStore outPreludeT),
      (screens rh cg (classEquiv.symm startClass)
        (fun i => classEquiv.symm (t i).val) empty).read aBits = some (.complete hT, afterA) ∧
      execT.cMain = cMain ∧
      execT.cWide = cWideRef ∧
      execT.narrow.front ++ execT.narrow.tail = cNarRef ∧
      execT.mScan2 = CofinalOddNarrowRunCm.returned
        (CofinalWideUniformDemandAppendCm.write
          (CofinalWidePortsMountCm.write inpT.mWide CofinalPostNarrowRulesCm.maskReceipt
            (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt))
          CofinalWideFirstHistoryCm.ledger
          ((WideNarrowHistoryCm.output inpT.loInst inpT.hiInst inpT.rsInst).reverse ++
            (CofinalWidePortsMountCm.write inpT.mWide CofinalPostNarrowRulesCm.maskReceipt
              (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt)) CofinalWideFirstHistoryCm.ledger))
        (CofinalOddNarrowReachedClockCm.done inpT.narrow) ∧
      execT.lo = lo ∧ execT.hi = hi ∧ execT.M = M ∧
      MainReachedFactorReturnCm.scanFee lo hi M execT.rows ≤ stage2ScanFeeCap M receipts.length ∧
      execT.wMain ≤ Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := q.N) keyWorkT
        (CofinalMainSignedContextCm.fare q a.key lo hi)
        (CappedPrivateDescendantBatchCm.loadPrice rowsT) rowsT.length overheadT top W (fuel q.N) ∧
      execT.wRec ≤ Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap rowsT.length M ∧
      execT.wPrep ≤ wPrepCap ∧
      execT.wWide = CofinalWideSharpPrefixRateCm.price (wideRates column margin)
        inpT.qWide ⟨inpT.xWide, rfl⟩ inpT.uWide inpT.loWide inpT.hiWide
        inpT.firstLoWide inpT.firstHiWide inpT.KWide inpT.mainWide ∧
      execT.wScan1 = WideReachedFactorReturnCm.inspectFee inpT.xs1 inpT.B1 + 1 + 3 ∧
      execT.wMir = 3 * (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4 ∧
      execT.wInst = CofinalWideUniformDemandAppendCm.cost inpT.loInst inpT.hiInst inpT.roomInst inpT.rsInst ∧
      execT.narrow = inpT.narrow ∧
      execT.wScan2 = WideReachedFactorReturnCm.inspectFee inpT.xs2 inpT.B2 + 1 + 3 ∧
      Common reference ledgerT ∧
      Draw.Covers fair cursor
        (DescendantExpandedSparseCm.sparseCoins reference.records reference.count
          commonFair commonCursor) ∧
      Nonempty (Aligned startClass t
        (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags) ledgerT) ∧
      (∀ r ∈ ledgerT.origins, ∃ i ∈ (Finset.univ : Finset (Fin rawLen)),
        i.val = ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags r.index) := by
  obtain ⟨hT, hreadT, _, hReplayT⟩ :=
    Wave3GConcreteGoldenPostScan2WorkCm.stage2_fibre_replay_clearD_bounded
      rh cg startClass draws aBits afterA hA hreadA hunit hnoEarlySlot
      hqN mounted ready paid inputFits outputFits lo hi M minRows rowsA hCapA
      afterWideProbe cMain tailMain receipts hObsA hSplitA completedA numberedA
      hRecsA hPrintedA hNoFactorA mRecA mPrepA historyFirstA hPostA t
  obtain ⟨completedT, numberedT, mRecT, wMainT, wRecT, wPrepT,
    hWMainLe, hWRecLe, hWPrepLe,
    hMainT, hContT, hRecT, hPrepT, _, hFlagsEq, hNoFacT,
    _, _, _, _, _, _, _, _, _, _⟩ :=
    hReplayT rowsT (hCapT hT hreadT) hFitT startStore outPreludeT keyWorkT overheadT wPrepCap
      hLiveT hKeyT hPlanT hSavedRowsT hRecFitsT hLocalFitsT mPrepT historyFirstT hPrepStepT
  obtain ⟨cWideT, leftWideT, hSplitW, hCovW, hWideT, hScan1T, hFound1T, hMirT, hInstT,
    hNarT, _, hScan2T, hFound2T⟩ :=
    stage3_exec_from_mPrep column margin mPrepT inpT
  have hcWideEq : cWideT = cWideRef := hCoinsT.1 cWideT leftWideT _ hSplitW hCovW hWideT
  have hcNarEq : inpT.narrow.front ++ inpT.narrow.tail = cNarRef := hCoinsT.2
  have hNumLen : numberedT.length = receipts.length := by
    have h1 := congrArg List.length hFlagsEq
    have h2 := congrArg List.length hPrintedA
    simp only [MainOutcomeBitsCm.flags, List.length_map] at h1 h2
    exact h1.trans h2.symm
  have hScanFeeLe : MainReachedFactorReturnCm.scanFee lo hi M numberedT ≤ stage2ScanFeeCap M receipts.length :=
    hNumLen ▸ scanFee_le_stage2ScanFeeCap lo hi M numberedT (hFitsFactorT numberedT hNoFacT)
  let mMirT := CofinalWidePortsMountCm.write inpT.mWide CofinalPostNarrowRulesCm.maskReceipt
    (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt)
  let mInstT := CofinalWideUniformDemandAppendCm.write mMirT CofinalWideFirstHistoryCm.ledger
    ((WideNarrowHistoryCm.output inpT.loInst inpT.hiInst inpT.rsInst).reverse ++
      mMirT CofinalWideFirstHistoryCm.ledger)
  let mNarT := CofinalOddNarrowRunCm.returned mInstT
    (CofinalOddNarrowReachedClockCm.done inpT.narrow)
  let outMainT := CofinalMainSignedContextCm.bank
    (CofinalMainSignedMountCm.finishStore (clearSourceD outPreludeT) q.N lo hi rowsT.length a.key
      (batch (ReachedRow.output 0 lo hi) completedT).reverse)
    (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
  let execT : Stage23Executed (N := q.N) startStore outPreludeT :=
    { outMain := outMainT
      mRec := mRecT
      mPrep := mPrepT
      mWide := inpT.mWide
      mScan1 := inpT.mWide
      mMir := mMirT
      mInst := mInstT
      mNar := mNarT
      mScan2 := mNarT
      lo := lo
      hi := hi
      M := M
      rows := numberedT
      cMain := cMain
      cWide := cWideT
      narrow := inpT.narrow
      wMain := wMainT
      wRec := wRecT
      wPrep := wPrepT
      wWide := CofinalWideSharpPrefixRateCm.price (wideRates column margin)
        inpT.qWide ⟨inpT.xWide, rfl⟩ inpT.uWide inpT.loWide inpT.hiWide
        inpT.firstLoWide inpT.firstHiWide inpT.KWide inpT.mainWide
      wScan1 := WideReachedFactorReturnCm.inspectFee inpT.xs1 inpT.B1 + 1 + 3
      wMir := 3 * (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4
      wInst := CofinalWideUniformDemandAppendCm.cost inpT.loInst inpT.hiInst inpT.roomInst inpT.rsInst
      wScan2 := WideReachedFactorReturnCm.inspectFee inpT.xs2 inpT.B2 + 1 + 3
      hMain := hMainT
      hCont := hContT
      hRec := hRecT
      fits := hFitsFactorT numberedT hNoFacT
      read := hReadHistT mRecT numberedT ⟨wPrepT, hPrepT⟩ hNoFacT
      noMainFactor := hNoFacT
      hPrep := hPrepT
      hWide := hWideT
      hScan1 := hScan1T
      scan1NotFound := hFound1T
      hMir := hMirT
      hInst := hInstT
      narrowInput := inpT.hNarrowIn
      narrowDone := rfl
      hScan2 := hScan2T
      scan2NotFound := hFound2T }
  obtain ⟨_, _, hCom, hCov, hAl, hPres⟩ :=
    stage3_fibre_invariance rh cg startClass draws aBits afterA hA hreadA hunit hnoEarlySlot
      lo hi (hqN ▸ c) (hqN ▸ a) (hqN ▸ rowsA) hCapA reference commonFair commonCursor flags
      cWideRef cNarRef t ledgerT cWideT (inpT.narrow.front ++ inpT.narrow.tail)
      hcWideEq hcNarEq mainField mainRows maskEq rulesEq probesEq fair cursor suffix
      src sameFlags hsub
  exact ⟨hT, execT, hreadT, rfl, hcWideEq, hcNarEq, rfl, rfl, rfl, rfl, hScanFeeLe,
    hWMainLe, hWRecLe, hWPrepLe, rfl, rfl, rfl, rfl, rfl, rfl,
    hCom, hCov, hAl, hPres⟩

/-- Canonical post-`scan2` driver store determined by `inpT : PostStage2Stage3Inputs`. -/
@[expose] def narrowScan2Store {N : ℕ} {column : Parameters} {margin : ℚ}
    {mPrepT : Store CofinalWinningDriverCm.Tape Cell}
    (inpT : PostStage2Stage3Inputs (N := N) column margin mPrepT) :
    Store CofinalWinningDriverCm.Tape Cell :=
  CofinalOddNarrowRunCm.returned
    (CofinalWideUniformDemandAppendCm.write
      (CofinalWidePortsMountCm.write inpT.mWide CofinalPostNarrowRulesCm.maskReceipt
        (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt))
      CofinalWideFirstHistoryCm.ledger
      ((WideNarrowHistoryCm.output inpT.loInst inpT.hiInst inpT.rsInst).reverse ++
        (CofinalWidePortsMountCm.write inpT.mWide CofinalPostNarrowRulesCm.maskReceipt
          (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt)) CofinalWideFirstHistoryCm.ledger))
    (CofinalOddNarrowReachedClockCm.done inpT.narrow)

/-- Per-fibre Stage 1->2->3->4 concrete assembly package for a single member
`t : Fibre x.1 (endpointClasses x.1 x.2.1)`, automatically invoking:
- `stage23_fibre_executed_replay_clearD` (with `buildOddNarrowReach` inside `inpT.narrow`),
- `wide_first_mixed_exec_exact`,
- `concreteSolveFit`, `concreteRecoverFit`, and `drawBits_eq_take_streamOfBits`! -/
structure FibreReplayMemberInputs
    {u v k mGrp S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (column privateRates : Parameters) (margin : ℚ) (kClock : ℕ)
    (pos : 0 < u * v) (large : 1 < u * v)
    (startClass : Classes u v)
    (draws : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)
    (coinsIn afterA : List Bool) (hA : History)
    (qQuery : Query) (hqN : qQuery.N = u * v)
    (c : Plan qQuery.N) (a : Setting k qQuery.N)
    (lo hi M minRows : ℕ) (receipts : List T)
    (mRecA : Store CofinalWinningDriverCm.Tape Cell)
    (reference : Ledger (u * v))
    (F : Family (u * v) (mGrp + 2)) (body : T)
    (qQuota : ℕ) (positive : 0 < qQuota)
    (columns : ℕ) (ready : BitYFlag.Ready F body columns)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) (mGrp + 2) F body))
    (flags : List Bool) (cFirstRef cGroupedRef cPreludeRef cMainRef cWideRef cNarRef midS : List Bool)
    (t : Fibre startClass (endpointClasses startClass draws)) where
  -- Stage 1 outputs for fibre `t`
  outFirst : Store PrivateThenSetupCm.Tape Cell
  outGrouped : Store GroupedAuxAfterMainCm.Tape Cell
  outPrelude : Store CofinalGroupedAndWideCm.Tape Cell
  wFirst : ℕ
  wGrouped : ℕ
  wPrelude : ℕ
  hFirst : ∀ hT,
    (screens rh cg (classEquiv.symm startClass)
      (fun i => classEquiv.symm (t i).val) empty).read coinsIn = some (.complete hT, afterA) →
    firstRest.Exec
      (overlay privateLink (firstStart (CofinalOversampleProductionObservedCm.source privateRates kClock pos))
        (privateOut column privateRates margin kClock pos (classEquiv.symm startClass) hT))
      outFirst cFirstRef wFirst
  hGrouped : groupedRest.Exec
    (overlay front (groupedStart (CofinalOversampleProductionObservedCm.source privateRates kClock pos)) outFirst)
    outGrouped cGroupedRef wGrouped
  hPrelude : preludeRest.Exec
    (overlay oldLink (preludeStart (CofinalOversampleProductionObservedCm.source privateRates kClock pos)) outGrouped)
    outPrelude cPreludeRef wPrelude
  -- Stage 2 + Stage 3 inputs on `outPrelude` (`clearSourceD`)
  rowsT : List (Row qQuery.N)
  hCapT : ∀ hT,
    (screens rh cg (classEquiv.symm startClass)
      (fun i => classEquiv.symm (t i).val) empty).read coinsIn = some (.complete hT, afterA) →
    (hqN ▸ rowsT : List (Row (u * v))).map
      (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap
  hFitT : ∀ row ∈ rowsT, row.original.endpoint.a ≤ qQuery.N
  keyWorkT : ℕ
  overheadT : ℕ
  wPrepCap : ℕ
  hLiveT : CofinalMainSignedSchedulerCm.admitted
    (peek (overlay link (mainStart (CofinalOversampleProductionObservedCm.source privateRates kClock pos)) outPrelude)) = true
  hKeyT : CofinalMainResidentFeedCm.block.Exec
    (overlay link (mainStart (CofinalOversampleProductionObservedCm.source privateRates kClock pos)) outPrelude)
    (CofinalMainSignedContextCm.start (clearSourceD outPrelude) a.key lo hi []) keyWorkT
  hPlanT : outPrelude savedPlanPort = tape (saved qQuery)
  hSavedRowsT : outPrelude (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
    (PrivateArchiveCapCm.stream (rowsT.map fun row =>
      FullPrivateParityCm.augmented row.retained)).reverse
  hRecFitsT : ∀ completedT : List (ReachedRow qQuery.N),
    completedT.map ReachedRow.row = rowsT →
    completedT.map ReachedRow.index = List.range' 0 rowsT.length →
    completedT.map (ReachedRow.receipt lo hi) = receipts →
    MainReceiptProjectionCm.fits lo hi M completedT
  hLocalFitsT : ∀ completedT : List (ReachedRow qQuery.N),
    completedT.map ReachedRow.row = rowsT →
    completedT.map ReachedRow.index = List.range' 0 rowsT.length →
    completedT.map (ReachedRow.receipt lo hi) = receipts →
    ∀ data ∈ completedT, ∀ {answer coins tail},
      BitDirectPrivateSlots.primes (MainHybridReaderCm.source c a) data.row.factors coins =
        some (answer, tail) →
      MainPaidSignedLedgerCm.lapPrice 0 MainSettledSettingCm.coordinates a.key lo hi
        data.index a.s.Q a.s.r 20 W 0 data.row answer + 2 ≤ overheadT
  mPrepT : Store CofinalWinningDriverCm.Tape Cell
  historyFirstT : Store CofinalHistoryJobsMountCm.History Cell
  hPrepStepT : ∀ (completedT : List (ReachedRow qQuery.N)) (numberedT : List (Record qQuery.N)),
    completedT.map ReachedRow.row = rowsT →
    completedT.map (ReachedRow.receipt lo hi) = receipts →
    receipts = numberedT.map (frame lo hi) →
    let outMainT := CofinalMainSignedContextCm.bank
      (CofinalMainSignedMountCm.finishStore (clearSourceD outPrelude) qQuery.N lo hi rowsT.length a.key
        (batch (ReachedRow.output 0 lo hi) completedT).reverse)
      (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
    let mST := overlay CofinalWinningDriverCm.main (searchStart (CofinalOversampleProductionObservedCm.source privateRates kClock pos)) outMainT
    let mRecT := overlay receipt mST
      (CofinalMainReceiptMountCm.installed (fun p => mST (.inr p))
        (batch (ReachedRow.receipt lo hi) completedT).reverse)
    mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
      mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) ∧
    mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
      mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) ∧
    mRecT CofinalWidePortsMountCm.savedAt = mRecA CofinalWidePortsMountCm.savedAt ∧
    (∃ wPrepT, wPrepT ≤ wPrepCap ∧
      (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
        mRecT mPrepT [] wPrepT ∧
      Stage2PrepPost mRecT mPrepT lo hi minRows rowsT.length numberedT completedT historyFirstT)
  hFitsFactorT : ∀ (numberedT : List (Record qQuery.N)),
    MainFactorPickCm.first numberedT = none → MainFactorPickCm.Fits lo hi M numberedT
  hReadHistT : ∀ (mRecT : Store CofinalWinningDriverCm.Tape Cell) (numberedT : List (Record qQuery.N)),
    (∃ wPrepT, (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
      mRecT mPrepT [] wPrepT) →
    MainFactorPickCm.first numberedT = none →
    mRecT CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) numberedT).reverse
  inpT : PostStage2Stage3Inputs (N := qQuery.N) column margin mPrepT
  hCoinsT :
    (∀ cW leftW wW, MainInternalFreshTape.toList _ inpT.bookWide = cW ++ leftW →
      Draw.Covers inpT.fairWide 0 cW →
      CofinalWinningPostNarrowCm.wideRun.Exec mPrepT inpT.mWide cW wW →
      cW = cWideRef) ∧
    inpT.narrow.front ++ inpT.narrow.tail = cNarRef
  -- Stage 4 post-`scan2` mixed-store + ledger + driver inputs
  ledgerT : Ledger (u * v)
  mainField : reference.windows.field = ledgerT.windows.field
  mainRows : ReachedNarrowCRTMainTranscriptCm.observed reference.original =
    ReachedNarrowCRTMainTranscriptCm.observed ledgerT.original
  maskEq : reference.resident.erasure WideQualifiedMaskCm.maskPort =
    ledgerT.resident.erasure WideQualifiedMaskCm.maskPort
  rulesEq : WideCompletionGateCm.eligible reference.report reference.resident.wide ++
      reference.resident.narrow =
    WideCompletionGateCm.eligible ledgerT.report ledgerT.resident.wide ++
      ledgerT.resident.narrow
  probesEq : reference.resident.probes.tree = ledgerT.resident.probes.tree
  ss : List (ReachedRow (u * v))
  src : Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t 0 cap ss
  sameFlags : src.flags = flags
  hsub : ledgerT.original.Sublist ss
  -- Scalar window capacity on `ledgerT` (discharging `concreteRecoverFit` automatically)
  hScalarRoom : (u * v).size + 2 ≤ ledgerT.windows.limit
  hScalarCtx : width (num (u * v).size) ≤ ledgerT.windows.limit
  hScalarOrig : ∀ r ∈ ledgerT.original,
    width (r.output ledgerT.windows.field ledgerT.windows.low ledgerT.windows.high) ≤
      ledgerT.windows.limit ∧
    (RetainedScalarViewCm.emitted
      ⟨u * v, pos, ledgerT.windows.field, ledgerT.windows.low, ledgerT.windows.high, r⟩).length ≤
      ledgerT.windows.limit
  -- Post-`scan2` `multiRulesAndRecipes` + `Snapshot` + `FieldTrace` on `narrowScan2Store inpT`
  base : ℕ
  firstM : List ReachedNarrowMultiRuleFramesCm.Multi
  laterM : List ReachedNarrowMultiRuleFramesCm.Multi
  outs : List (Outcome (u * v) (RoughInitializedSetupPacket.Accepted (nGrp (u * v))))
  firstWork : ℕ
  hPreExec : Wave3GConcreteMultiMixedExecCm.multiRulesAndRecipes.Exec (narrowScan2Store inpT)
    (afterNarrowRecipes (narrowScan2Store inpT) base firstM laterM
      (AcceptedFieldArchiveCm.accepted outs).length)
    firstWork
  wideFree : afterNarrowRecipes (narrowScan2Store inpT) base firstM laterM
    (AcceptedFieldArchiveCm.accepted outs).length CofinalPostNarrowRulesCm.wideAt = []
  limit : ℕ
  snap : Snapshot (u * v)
    (CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes (narrowScan2Store inpT) base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length))
  sized : SurveyFit snap limit
  ma : FieldTrace (u * v)
    (CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes (narrowScan2Store inpT) base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length)) .main
  wi : FieldTrace (u * v)
    (CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes (narrowScan2Store inpT) base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length)) .wide
  na : FieldTrace (u * v)
    (CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes (narrowScan2Store inpT) base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length)) .narrow
  σM : ℕ
  σW : ℕ
  σN : ℕ
  hHdrM : CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes (narrowScan2Store inpT) base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length)
      (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort) =
    tape (RetimedMainNoiseResidentCm.header σM (u * v) ma.degree ma.Q ma.r ma.seed)
  hHdrW : CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes (narrowScan2Store inpT) base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length)
      (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort) =
    tape (RetimedMainNoiseResidentCm.header σW (u * v) wi.degree wi.Q wi.r wi.seed)
  hHdrN : CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes (narrowScan2Store inpT) base firstM laterM
        (AcceptedFieldArchiveCm.accepted outs).length)
      (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort) =
    tape (RetimedMainNoiseResidentCm.header σN (u * v) na.degree na.Q na.r na.seed)
  scratch : ReachedRecoverStageCm.Scratch
  nStore : Store NarrowErasureInputsCm.Narrow Cell
  oldBand : Store Bands Cell
  maskStore : Store WideQualifiedMaskCm.Mask Cell
  requestsStore : Store WideQualifiedMaskCm.Demand Cell
  wideStore : Store NarrowWideFactorMountCm.Wide Cell
  firstCerts : List PrivateCompletionMaskCm.Certificate
  laterCerts : List PrivateCompletionMaskCm.Certificate
  eraseCost : ℕ
  clearMiss : nStore NarrowTwoPassCommitCm.laterMiss = []
  readFirstCerts : nStore NarrowTwoPassCommitCm.firstKeys =
    (PrivateCompletionDictionaryCm.frames firstCerts).reverse
  readLaterCerts : nStore NarrowTwoPassCommitCm.laterKeys =
    (PrivateCompletionDictionaryCm.frames laterCerts).reverse
  sameBand : ∀ i, maskStore (.inl (.inl i)) = NarrowErasureRunCm.bandOf nStore oldBand (.inl i)
  keptBand : ∀ i, ledgerT.resident.erasure (erasureBand i) =
    NarrowErasureRunCm.bandOf nStore oldBand (.inl i)
  erased : WideErasureUseCm.block.Exec
    (WideQualifiedMaskCm.bank maskStore requestsStore
      (WideCompletionGateCm.bank
        (wideStore WideReachedMainErasureCm.certPort)
        (PrivateCompletionDictionaryCm.frames (firstCerts ++ laterCerts)).reverse
        (nStore NarrowTwoPassCommitCm.firstMiss) [] []) [])
    ledgerT.resident.erasure eraseCost
  blankFirst : oldBand (.inl PrivateSeededPairedBandsCm.firstKeyPort) = []
  blankLater : oldBand (.inl PrivateSeededPairedBandsCm.laterKeyPort) = []
  blankFail : oldBand bandFailure = []
  scanScratch : Store Walk.Port Cell
  viewEqExact :
    let src := afterNarrowRecipes (narrowScan2Store inpT) base firstM laterM
      (AcceptedFieldArchiveCm.accepted outs).length
    let aExact := projectedPayload ma.outs ma.rows
    let bExact := projectedPayload wi.outs wi.rows
    let cExact := projectedPayload na.outs na.rows
    let cpExact : na.AcceptedRows cExact := (Wave3GConcreteGoldenStage4ExecPackCm.project_call_acceptedRows (na))
    let uIn := snapshotInput snap ma wi na aExact bExact cExact cpExact
    let flds := CofinalWinningMixedCm.store
      (CofinalNativeMixedReachedCm.mirrored src)
      (readyFields ma wi na aExact bExact cExact) (fun _ => [])
    let mMix : Store CofinalWinningDriverCm.Tape Cell := fun p => (installed flds uIn) (.inl p)
    CofinalNativeResumeCm.view mMix =
      NarrowWideFactorMountCm.bank
        (Wave3GConcreteCRTDepositRootCm.preResumeBase ledgerT (concreteCaps F reference) slots
          scratch nStore wideStore oldBand maskStore requestsStore ((canonPair startClass).a : A u v) qQuota)
        scanScratch
  -- Realized Stage-4 driver execution + work-bill fit on `streamOfBits midS` at cursor `0`
  outDriver : Store ReachedBandPrivateDriverCm.Tape Cell
  driverWork : ℕ
  hDriverExec : ∀ (hCommon : Common reference ledgerT),
    ReachedNarrowDriverCm.fixedBlock.Exec
      ((Wave3GConcreteCRTDepositRootCm.wireOfMixedStore F body large ledgerT
        (concreteCaps F reference) slots scratch nStore oldBand maskStore requestsStore wideStore
        firstCerts laterCerts eraseCost columns (concreteSolverLimit ledgerT)
        (concreteRecoveryLimit body slots) clearMiss readFirstCerts readLaterCerts sameBand
        keptBand erased ready (concreteSolveFit ledgerT)
        (concreteRecoverFit body reference ledgerT slots large hCommon
          hScalarRoom hScalarCtx hScalarOrig)).input ((canonPair startClass).a : A u v) qQuota)
      outDriver (drawBits ledgerT qQuota (Wave3GSparseFiniteLossCm.streamOfBits midS) 0) driverWork
  hDriverCov : Draw.Covers (Wave3GSparseFiniteLossCm.streamOfBits midS) 0
    (drawBits ledgerT qQuota (Wave3GSparseFiniteLossCm.streamOfBits midS) 0)
  hDriverCompact : ∀ i, outDriver (compactAt i) =
    Compact.output (u * v)
      (chosen ledgerT (concreteCaps F reference) (u * v).size qQuota positive
        ((canonPair startClass).a : A u v) slots
        (Wave3GSparseFiniteLossCm.streamOfBits midS) 0).answer i
  hDriverSafe : ∀ fac,
    (chosen ledgerT (concreteCaps F reference) (u * v).size qQuota positive
      ((canonPair startClass).a : A u v) slots
      (Wave3GSparseFiniteLossCm.streamOfBits midS) 0).answer = some fac →
    BitXHeap.Safe (u * v) fac
  hBillFits :
    let src := afterNarrowRecipes (narrowScan2Store inpT) base firstM laterM
      (AcceptedFieldArchiveCm.accepted outs).length
    let bStore := Wave3GConcreteCRTDepositRootCm.preResumeBase ledgerT (concreteCaps F reference) slots
      scratch nStore wideStore oldBand maskStore requestsStore ((canonPair startClass).a : A u v) qQuota
    let wMainCap := Wave3GConcreteGoldenPostScan2WorkCm.stage2MainWorkCap (N := qQuery.N)
      keyWorkT (CofinalMainSignedContextCm.fare qQuery a.key lo hi)
      (CappedPrivateDescendantBatchCm.loadPrice rowsT) rowsT.length overheadT top W (fuel qQuery.N)
    let wRecCap := Wave3GConcreteGoldenPostScan2WorkCm.stage2RecWorkCap rowsT.length M
    let wWideVal := CofinalWideSharpPrefixRateCm.price (wideRates column margin)
      inpT.qWide ⟨inpT.xWide, rfl⟩ inpT.uWide inpT.loWide inpT.hiWide
      inpT.firstLoWide inpT.firstHiWide inpT.KWide inpT.mainWide
    let wScan1Val := WideReachedFactorReturnCm.inspectFee inpT.xs1 inpT.B1 + 1 + 3
    let wMirVal := 3 * (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4
    let wInstVal := CofinalWideUniformDemandAppendCm.cost inpT.loInst inpT.hiInst inpT.roomInst inpT.rsInst
    let wNarVal := CofinalOddNarrowReachedClockCm.work inpT.narrow
    let wScan2Val := WideReachedFactorReturnCm.inspectFee inpT.xs2 inpT.B2 + 1 + 3
    let mixCap := Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap limit snap ma wi na σM σW σN
    Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
      (Wave3GConcretePrivMaxRateCm.sourceEnvelope kClock (u * v))
      (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin kClock (u * v))
      (stage4TotalStagesWorkCap M receipts.length
        wFirst wGrouped wPrelude wMainCap wRecCap wPrepCap
        wWideVal wScan1Val wMirVal wInstVal wNarVal wScan2Val
        (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound src firstWork mixCap)
        (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
          WideReachedMainErasureCm.certPort bStore + 1 + driverWork)) ≤
      publicBudget kClock (u * v)

private theorem list_cut_eq {α : Type}
    {after a1 a2 a3 m1 m2 w1 w2 n1 n2 mid d tl : List α}
    (h1 : after = (a1 ++ a2 ++ a3 ++ m1 ++ ([] ++ (w1 ++ n1))) ++ mid)
    (h2 : mid = d ++ tl) (hm : m2 = m1) (hw : w2 = w1) (hn : n2 = n1) :
    after = (a1 ++ a2 ++ a3 ++ m2 ++ ([] ++ (w2 ++ n2 ++ d))) ++ tl := by
  subst hm hw hn
  rw [h1, h2]
  simp only [List.nil_append, List.append_assoc]

private def mkExactMemberWithScan2
    {u v mGrp : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {kClock : ℕ}
    {pos : 0 < u * v} {large : 1 < u * v} {rh : RiemannHypothesis} {cg : CharacterAbel.GRH}
    {startClass : Classes u v}
    {ends : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v}
    {coinsIn : List Bool} {t : Fibre startClass ends} {address : ℕ → ℕ}
    {reference : Ledger (u * v)} {F : Family (u * v) (mGrp + 2)} {body : T}
    {qQuota : ℕ} {positive : 0 < qQuota}
    {slots : List (ResidentRecipeQueueCm.Source (u * v) (mGrp + 2) F body)} {midS : List Bool}
    (hT : History) (afterA tailBits : List Bool)
    (hReadT : (screens rh cg (classEquiv.symm startClass)
      (fun i => classEquiv.symm (t i).val) empty).read coinsIn = some (.complete hT, afterA))
    (outFirst : Store PrivateThenSetupCm.Tape Cell)
    (outGrouped : Store GroupedAuxAfterMainCm.Tape Cell)
    (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell)
    (cFirstRef cGroupedRef cPreludeRef : List Bool) (wFirst wGrouped wPrelude : ℕ)
    (hFirst : firstRest.Exec
      (overlay privateLink (firstStart (CofinalOversampleProductionObservedCm.source privateRates kClock pos))
        (privateOut column privateRates margin kClock pos (classEquiv.symm startClass) hT))
      outFirst cFirstRef wFirst)
    (hGrouped : groupedRest.Exec
      (overlay front (groupedStart (CofinalOversampleProductionObservedCm.source privateRates kClock pos)) outFirst)
      outGrouped cGroupedRef wGrouped)
    (hPrelude : preludeRest.Exec
      (overlay oldLink (preludeStart (CofinalOversampleProductionObservedCm.source privateRates kClock pos)) outGrouped)
      outPrelude cPreludeRef wPrelude)
    (execT : Stage23Executed (N := u * v) (CofinalOversampleProductionObservedCm.source privateRates kClock pos) outPrelude)
    (mS : Store CofinalWinningDriverCm.Tape Cell) (hScan2 : mS = execT.mScan2)
    (base : ℕ) (firstM laterM : List ReachedNarrowMultiRuleFramesCm.Multi)
    (outs : List (Outcome (u * v) (RoughInitializedSetupPacket.Accepted (nGrp (u * v)))))
    (firstWork : ℕ)
    (hPreExec : Wave3GConcreteMultiMixedExecCm.multiRulesAndRecipes.Exec mS
      (afterNarrowRecipes mS base firstM laterM (AcceptedFieldArchiveCm.accepted outs).length) firstWork)
    (wideFree : afterNarrowRecipes mS base firstM laterM
      (AcceptedFieldArchiveCm.accepted outs).length CofinalPostNarrowRulesCm.wideAt = [])
    (limit : ℕ)
    (snap : Snapshot (u * v) (CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes mS base firstM laterM (AcceptedFieldArchiveCm.accepted outs).length)))
    (sized : SurveyFit snap limit)
    (ma : FieldTrace (u * v) (CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes mS base firstM laterM (AcceptedFieldArchiveCm.accepted outs).length)) .main)
    (wi : FieldTrace (u * v) (CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes mS base firstM laterM (AcceptedFieldArchiveCm.accepted outs).length)) .wide)
    (na : FieldTrace (u * v) (CofinalNativeMixedReachedCm.mirrored
      (afterNarrowRecipes mS base firstM laterM (AcceptedFieldArchiveCm.accepted outs).length)) .narrow)
    (σM σW σN : ℕ)
    (hHdrM : CofinalNativeMixedReachedCm.mirrored
        (afterNarrowRecipes mS base firstM laterM (AcceptedFieldArchiveCm.accepted outs).length)
        (CofinalLiveFieldFamilyCm.source .main CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header σM (u * v) ma.degree ma.Q ma.r ma.seed))
    (hHdrW : CofinalNativeMixedReachedCm.mirrored
        (afterNarrowRecipes mS base firstM laterM (AcceptedFieldArchiveCm.accepted outs).length)
        (CofinalLiveFieldFamilyCm.source .wide CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header σW (u * v) wi.degree wi.Q wi.r wi.seed))
    (hHdrN : CofinalNativeMixedReachedCm.mirrored
        (afterNarrowRecipes mS base firstM laterM (AcceptedFieldArchiveCm.accepted outs).length)
        (CofinalLiveFieldFamilyCm.source .narrow CompactSourcePlanCm.headerPort) =
      tape (RetimedMainNoiseResidentCm.header σN (u * v) na.degree na.Q na.r na.seed))
    (ledgerT : Ledger (u * v)) (scratch : ReachedRecoverStageCm.Scratch)
    (nStore : Store NarrowErasureInputsCm.Narrow Cell) (oldBand : Store Bands Cell)
    (maskStore : Store WideQualifiedMaskCm.Mask Cell)
    (requestsStore : Store WideQualifiedMaskCm.Demand Cell)
    (wideStore : Store NarrowWideFactorMountCm.Wide Cell)
    (firstCerts laterCerts : List PrivateCompletionMaskCm.Certificate) (eraseCost columns : ℕ)
    (clearMiss : nStore NarrowTwoPassCommitCm.laterMiss = [])
    (readFirstCerts : nStore NarrowTwoPassCommitCm.firstKeys =
      (PrivateCompletionDictionaryCm.frames firstCerts).reverse)
    (readLaterCerts : nStore NarrowTwoPassCommitCm.laterKeys =
      (PrivateCompletionDictionaryCm.frames laterCerts).reverse)
    (sameBand : ∀ i, maskStore (.inl (.inl i)) = NarrowErasureRunCm.bandOf nStore oldBand (.inl i))
    (keptBand : ∀ i, ledgerT.resident.erasure (erasureBand i) =
      NarrowErasureRunCm.bandOf nStore oldBand (.inl i))
    (erased : WideErasureUseCm.block.Exec
      (WideQualifiedMaskCm.bank maskStore requestsStore
        (WideCompletionGateCm.bank
          (wideStore WideReachedMainErasureCm.certPort)
          (PrivateCompletionDictionaryCm.frames (firstCerts ++ laterCerts)).reverse
          (nStore NarrowTwoPassCommitCm.firstMiss) [] []) [])
      ledgerT.resident.erasure eraseCost)
    (readyFam : BitYFlag.Ready F body columns)
    (recoverFits : PrivateMixedDriverTailCm.RecoverFit ledgerT (concreteCaps F reference) slots large
      (concreteRecoveryLimit body slots))
    (blankFirst : oldBand (.inl PrivateSeededPairedBandsCm.firstKeyPort) = [])
    (blankLater : oldBand (.inl PrivateSeededPairedBandsCm.laterKeyPort) = [])
    (blankFail : oldBand bandFailure = []) (scanScratch : Store Walk.Port Cell)
    (viewEqExact :
      let src := afterNarrowRecipes mS base firstM laterM (AcceptedFieldArchiveCm.accepted outs).length
      let aExact := projectedPayload ma.outs ma.rows
      let bExact := projectedPayload wi.outs wi.rows
      let cExact := projectedPayload na.outs na.rows
      let cpExact : na.AcceptedRows cExact := (Wave3GConcreteGoldenStage4ExecPackCm.project_call_acceptedRows (na))
      let uIn := snapshotInput snap ma wi na aExact bExact cExact cpExact
      let flds := CofinalWinningMixedCm.store
        (CofinalNativeMixedReachedCm.mirrored src)
        (readyFields ma wi na aExact bExact cExact) (fun _ => [])
      let mMix : Store CofinalWinningDriverCm.Tape Cell := fun p => (installed flds uIn) (.inl p)
      CofinalNativeResumeCm.view mMix =
        NarrowWideFactorMountCm.bank
          (Wave3GConcreteCRTDepositRootCm.preResumeBase ledgerT (concreteCaps F reference) slots
            scratch nStore wideStore oldBand maskStore requestsStore ((canonPair startClass).a : A u v) qQuota)
          scanScratch)
    (hCommon : Common reference ledgerT) (aligned : Aligned startClass t address ledgerT)
    (hCut : afterA =
      (cFirstRef ++ cGroupedRef ++ cPreludeRef ++ execT.cMain ++
        ([] ++ (execT.cWide ++ (execT.narrow.front ++ execT.narrow.tail) ++
          drawBits ledgerT qQuota (Wave3GSparseFiniteLossCm.streamOfBits midS) 0))) ++ tailBits)
    (outDriver : Store ReachedBandPrivateDriverCm.Tape Cell) (driverWork : ℕ)
    (hDriverExec : ReachedNarrowDriverCm.fixedBlock.Exec
      ((Wave3GConcreteCRTDepositRootCm.wireOfMixedStore F body large ledgerT
        (concreteCaps F reference) slots scratch nStore oldBand maskStore requestsStore wideStore
        firstCerts laterCerts eraseCost columns (concreteSolverLimit ledgerT)
        (concreteRecoveryLimit body slots) clearMiss readFirstCerts readLaterCerts sameBand
        keptBand erased readyFam (concreteSolveFit ledgerT) recoverFits).input
        ((canonPair startClass).a : A u v) qQuota)
      outDriver (drawBits ledgerT qQuota (Wave3GSparseFiniteLossCm.streamOfBits midS) 0) driverWork)
    (hDriverCov : Draw.Covers (Wave3GSparseFiniteLossCm.streamOfBits midS) 0
      (drawBits ledgerT qQuota (Wave3GSparseFiniteLossCm.streamOfBits midS) 0))
    (hDriverCompact : ∀ i, outDriver (compactAt i) =
      Compact.output (u * v)
        (chosen ledgerT (concreteCaps F reference) (u * v).size qQuota positive
          ((canonPair startClass).a : A u v) slots
          (Wave3GSparseFiniteLossCm.streamOfBits midS) 0).answer i)
    (hDriverSafe : ∀ fac,
      (chosen ledgerT (concreteCaps F reference) (u * v).size qQuota positive
        ((canonPair startClass).a : A u v) slots
        (Wave3GSparseFiniteLossCm.streamOfBits midS) 0).answer = some fac →
      BitXHeap.Safe (u * v) fac)
    (hBillFits : ∀ mixWork : ℕ,
      mixWork ≤ Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap limit snap ma wi na σM σW σN →
      let src := afterNarrowRecipes mS base firstM laterM (AcceptedFieldArchiveCm.accepted outs).length
      let bStore := Wave3GConcreteCRTDepositRootCm.preResumeBase ledgerT (concreteCaps F reference) slots
        scratch nStore wideStore oldBand maskStore requestsStore ((canonPair startClass).a : A u v) qQuota
      Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcretePrivMaxRateCm.sourceEnvelope kClock (u * v))
        (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin kClock (u * v))
        (stage4TotalStagesWork execT.lo execT.hi execT.M execT.rows
          wFirst wGrouped wPrelude execT.wMain execT.wRec execT.wPrep
          execT.wWide execT.wScan1 execT.wMir execT.wInst
          (CofinalOddNarrowReachedClockCm.work execT.narrow) execT.wScan2
          (Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound src firstWork mixWork)
          (Wave3GConcreteMixedWorkBoundsCm.copyWorkBound
            WideReachedMainErasureCm.certPort bStore + 1 + driverWork)) ≤
        publicBudget kClock (u * v)) :
    { e : ExactMemberStage4Inputs column privateRates margin kClock mGrp pos large rh cg
        startClass ends coinsIn t address reference F body (concreteCaps F reference)
        qQuota positive slots (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 // e.ledger = ledgerT } := by
  subst hScan2
  have hMixEx := Wave3GConcreteGoldenPostScan2WorkCm.wide_first_mixed_exec_exact_bounded
    hPreExec wideFree limit snap sized ma wi na σM σW σN hHdrM hHdrW hHdrN
  let mixWork := Classical.choose (Classical.choose_spec hMixEx)
  have hMixSpec := Classical.choose_spec (Classical.choose_spec hMixEx)
  have hMixLe : mixWork ≤ Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap limit snap ma wi na σM σW σN :=
    hMixSpec.1
  have hMixExec := hMixSpec.2.2.2
  exact ⟨⟨hT, afterA, tailBits, hReadT, outFirst, outGrouped, outPrelude,
    cFirstRef, cGroupedRef, cPreludeRef, wFirst, wGrouped, wPrelude,
    hFirst, hGrouped, hPrelude, execT, base, firstM, laterM, outs, firstWork,
    hPreExec, wideFree, limit, snap, sized, ma, wi, na, ledgerT, scratch,
    nStore, oldBand, maskStore, requestsStore, wideStore, firstCerts, laterCerts,
    eraseCost, columns, clearMiss, readFirstCerts, readLaterCerts, sameBand,
    keptBand, erased, readyFam, concreteSolveFit ledgerT, recoverFits,
    blankFirst, blankLater, blankFail, scanScratch, viewEqExact,
    Wave3GSparseFiniteLossCm.streamOfBits midS, 0, rfl, hCommon, aligned, hCut,
    mixWork, hMixExec, outDriver, driverWork, hDriverExec, hDriverCov,
    hDriverCompact, hDriverSafe, hBillFits mixWork hMixLe⟩, rfl⟩

private def buildExactMemberStage4Inputs_with_ledger
    {u v k mGrp S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (column privateRates : Parameters) (margin : ℚ) (kClock : ℕ)
    (pos : 0 < u * v) (large : 1 < u * v) (startClass : Classes u v)
    (draws : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)
    (coinsIn afterA : List Bool) (hA : History)
    (hreadA : (screens rh cg (classEquiv.symm startClass)
      (fun i => classEquiv.symm (draws i)) empty).read coinsIn = some (.complete hA, afterA))
    (hunit : IsUnit ((canonical startClass).norm : A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      startClass * T ^ 2 = startClass * (draws i) ^ 2 →
      IsUnit ((canonical T).norm : A u v))
    (qQuery : Query) (hqN : qQuery.N = u * v)
    {c : Plan qQuery.N} {a : Setting k qQuery.N} {cost : ℕ → ℕ → ℕ} {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (readyRun : Ready c a S U W) (paidRun : Paid c a S U W cost top)
    (inputFits : qQuery.N.size + 1 ≤ W)
    (outputFits : BitTape.Private.Source.output qQuery.N (desk qQuery.N U) (fuel qQuery.N) ≤ W)
    (lo hi M minRows : ℕ) (rowsA : List (Row qQuery.N))
    (hCapA : (hqN ▸ rowsA : List (Row (u * v))).map
      (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap)
    (afterWideProbe cFirstRef cGroupedRef cPreludeRef cMainRef tailMain cWideRef cNarRef midS : List Bool)
    (receipts : List T)
    (hObsA : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rowsA).read afterWideProbe =
      some (receipts, tailMain))
    (hSplitA : afterWideProbe = cMainRef ++ tailMain)
    (hAfterAll : afterA =
      (cFirstRef ++ cGroupedRef ++ cPreludeRef ++ cMainRef ++ ([] ++ (cWideRef ++ cNarRef))) ++ midS)
    (completedA : List (ReachedRow qQuery.N)) (numberedA : List (Record qQuery.N))
    (hRecsA : completedA.map (ReachedRow.receipt lo hi) = receipts)
    (hPrintedA : receipts = numberedA.map (frame lo hi))
    (hNoFactorA : MainFactorPickCm.first numberedA = none)
    (mRecA mPrepA : Store CofinalWinningDriverCm.Tape Cell)
    (historyFirstA : Store CofinalHistoryJobsMountCm.History Cell)
    (hPostA : Stage2PrepPost mRecA mPrepA lo hi minRows rowsA.length numberedA completedA historyFirstA)
    (reference : Ledger (u * v)) (F : Family (u * v) (mGrp + 2)) (body : T)
    (qQuota : ℕ) (positive : 0 < qQuota) (hQuotaLe : qQuota ≤ reference.count)
    (hMidSLen : Wave3GSparseFiniteLossCm.sparsePacketLen reference.records reference.count ≤ midS.length)
    (columns : ℕ) (readyFam : BitYFlag.Ready F body columns)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) (mGrp + 2) F body)) (flags : List Bool)
    (t : Fibre startClass (endpointClasses startClass draws))
    (mem : FibreReplayMemberInputs (S := S) (U := U) (W := W) (top := top) (cap := cap)
      rh cg column privateRates margin kClock pos large startClass draws coinsIn afterA hA
      qQuery hqN c a lo hi M minRows receipts mRecA reference F body qQuota positive
      columns readyFam slots flags cFirstRef cGroupedRef cPreludeRef cMainRef cWideRef cNarRef midS t) :
    { e : ExactMemberStage4Inputs column privateRates margin kClock mGrp pos large rh cg
        startClass (endpointClasses startClass draws) coinsIn t
        (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags) reference F body
        (concreteCaps F reference) qQuota positive slots
        (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 // e.ledger = mem.ledgerT } := by
  rcases qQuery with ⟨qN, hqpos, hqknobs, hqa, hqb, hqden, hqbnd, hqtail⟩
  change qN = u * v at hqN
  subst hqN
  have hEx := stage23_fibre_executed_replay_clearD_bounded rh cg column margin startClass draws coinsIn
    afterA hA hreadA hunit hnoEarlySlot rfl mounted readyRun paidRun inputFits outputFits
    lo hi M minRows rowsA hCapA afterWideProbe cMainRef tailMain receipts hObsA hSplitA
    completedA numberedA hRecsA hPrintedA hNoFactorA mRecA mPrepA historyFirstA hPostA
    reference (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 flags cWideRef cNarRef t
    mem.rowsT mem.hCapT mem.hFitT (CofinalOversampleProductionObservedCm.source privateRates kClock pos)
    mem.outPrelude mem.keyWorkT mem.overheadT mem.wPrepCap
    mem.hLiveT mem.hKeyT mem.hPlanT mem.hSavedRowsT mem.hRecFitsT mem.hLocalFitsT
    mem.mPrepT mem.historyFirstT mem.hPrepStepT mem.hFitsFactorT mem.hReadHistT mem.inpT
    mem.hCoinsT mem.ledgerT mem.mainField mem.mainRows mem.maskEq mem.rulesEq mem.probesEq
    (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 rfl mem.src mem.sameFlags mem.hsub
  let hT := Classical.choose hEx
  let hEx1 := Classical.choose_spec hEx
  let execT := Classical.choose hEx1
  have hSpec := Classical.choose_spec hEx1
  obtain ⟨hReadT, hCMain, hCWide, hCNar, hScan2Eq, hLoEq, hHiEq, hMEq, hScanFeeLe,
    hWMainLe, hWRecLe, hWPrepLe, hWWideEq, hWScan1Eq, hWMirEq, hWInstEq, hNarEq, hWScan2Eq,
    hCommon, _, hAlNonempty, _⟩ := hSpec
  have hMidSplit := (drawBits_eq_take_streamOfBits reference mem.ledgerT qQuota midS hCommon
    hQuotaLe hMidSLen).2
  let tailBits := midS.drop (Wave3GSparseFiniteLossCm.sparsePacketLen reference.records reference.count)
  have hCut : afterA =
      (cFirstRef ++ cGroupedRef ++ cPreludeRef ++ execT.cMain ++
        ([] ++ (execT.cWide ++ (execT.narrow.front ++ execT.narrow.tail) ++
          drawBits mem.ledgerT qQuota (Wave3GSparseFiniteLossCm.streamOfBits midS) 0))) ++ tailBits :=
    list_cut_eq hAfterAll hMidSplit hCMain hCWide hCNar
  exact mkExactMemberWithScan2 hT afterA tailBits hReadT mem.outFirst mem.outGrouped mem.outPrelude
    cFirstRef cGroupedRef cPreludeRef mem.wFirst mem.wGrouped mem.wPrelude
    (mem.hFirst hT hReadT) mem.hGrouped mem.hPrelude execT (narrowScan2Store mem.inpT)
    hScan2Eq.symm mem.base mem.firstM mem.laterM mem.outs mem.firstWork mem.hPreExec mem.wideFree
    mem.limit mem.snap mem.sized mem.ma mem.wi mem.na mem.σM mem.σW mem.σN
    mem.hHdrM mem.hHdrW mem.hHdrN mem.ledgerT mem.scratch mem.nStore
    mem.oldBand mem.maskStore mem.requestsStore mem.wideStore mem.firstCerts mem.laterCerts
    mem.eraseCost columns mem.clearMiss mem.readFirstCerts mem.readLaterCerts mem.sameBand
    mem.keptBand mem.erased readyFam
    (concreteRecoverFit body reference mem.ledgerT slots large hCommon
      mem.hScalarRoom mem.hScalarCtx mem.hScalarOrig)
    mem.blankFirst mem.blankLater mem.blankFail mem.scanScratch mem.viewEqExact
    hCommon (Classical.choice hAlNonempty) hCut mem.outDriver mem.driverWork
    (mem.hDriverExec hCommon) mem.hDriverCov mem.hDriverCompact mem.hDriverSafe
    (fun mixWork hMixLe => by
      have hMixBound :
          Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
            (afterNarrowRecipes (narrowScan2Store mem.inpT) mem.base mem.firstM mem.laterM
              (AcceptedFieldArchiveCm.accepted mem.outs).length)
            mem.firstWork mixWork ≤
          Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound
            (afterNarrowRecipes (narrowScan2Store mem.inpT) mem.base mem.firstM mem.laterM
              (AcceptedFieldArchiveCm.accepted mem.outs).length)
            mem.firstWork
            (Wave3GConcreteGoldenPostScan2WorkCm.mixWorkCap mem.limit mem.snap mem.ma mem.wi mem.na mem.σM mem.σW mem.σN) := by
        unfold Wave3GConcreteMultiMixedExecCm.wideFirstMixedWorkBound Wave3GConcreteMultiMixedExecCm.mixedWorkBound
        omega
      rw [hLoEq, hHiEq, hMEq, hWWideEq, hWScan1Eq, hWMirEq, hWInstEq, hNarEq, hWScan2Eq]
      exact (landingBill_stage4TotalStagesWork_le_cap _ _ lo hi M receipts.length execT.rows
        mem.wFirst mem.wGrouped mem.wPrelude hScanFeeLe hWMainLe hWRecLe hWPrepLe
        hMixBound le_rfl).trans mem.hBillFits)

/-- Construct `ExactMemberStage4Inputs` for every fibre member
`t : Fibre startClass (endpointClasses startClass draws)` from `FibreReplayMemberInputs`,
automatically wiring `stage23_fibre_executed_replay_clearD`, `wide_first_mixed_exec_exact`,
`concreteSolveFit`, `concreteRecoverFit`, and `drawBits_eq_take_streamOfBits`! -/
def buildExactMemberStage4Inputs_for_fibre
    {u v k mGrp S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (column privateRates : Parameters) (margin : ℚ) (kClock : ℕ)
    (pos : 0 < u * v) (large : 1 < u * v) (startClass : Classes u v)
    (draws : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)
    (coinsIn afterA : List Bool) (hA : History)
    (hreadA : (screens rh cg (classEquiv.symm startClass)
      (fun i => classEquiv.symm (draws i)) empty).read coinsIn = some (.complete hA, afterA))
    (hunit : IsUnit ((canonical startClass).norm : A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      startClass * T ^ 2 = startClass * (draws i) ^ 2 →
      IsUnit ((canonical T).norm : A u v))
    (qQuery : Query) (hqN : qQuery.N = u * v)
    {c : Plan qQuery.N} {a : Setting k qQuery.N} {cost : ℕ → ℕ → ℕ} {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (readyRun : Ready c a S U W) (paidRun : Paid c a S U W cost top)
    (inputFits : qQuery.N.size + 1 ≤ W)
    (outputFits : BitTape.Private.Source.output qQuery.N (desk qQuery.N U) (fuel qQuery.N) ≤ W)
    (lo hi M minRows : ℕ) (rowsA : List (Row qQuery.N))
    (hCapA : (hqN ▸ rowsA : List (Row (u * v))).map
      (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap)
    (afterWideProbe cFirstRef cGroupedRef cPreludeRef cMainRef tailMain cWideRef cNarRef midS : List Bool)
    (receipts : List T)
    (hObsA : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rowsA).read afterWideProbe =
      some (receipts, tailMain))
    (hSplitA : afterWideProbe = cMainRef ++ tailMain)
    (hAfterAll : afterA =
      (cFirstRef ++ cGroupedRef ++ cPreludeRef ++ cMainRef ++ ([] ++ (cWideRef ++ cNarRef))) ++ midS)
    (completedA : List (ReachedRow qQuery.N)) (numberedA : List (Record qQuery.N))
    (hRecsA : completedA.map (ReachedRow.receipt lo hi) = receipts)
    (hPrintedA : receipts = numberedA.map (frame lo hi))
    (hNoFactorA : MainFactorPickCm.first numberedA = none)
    (mRecA mPrepA : Store CofinalWinningDriverCm.Tape Cell)
    (historyFirstA : Store CofinalHistoryJobsMountCm.History Cell)
    (hPostA : Stage2PrepPost mRecA mPrepA lo hi minRows rowsA.length numberedA completedA historyFirstA)
    (reference : Ledger (u * v)) (F : Family (u * v) (mGrp + 2)) (body : T)
    (qQuota : ℕ) (positive : 0 < qQuota) (hQuotaLe : qQuota ≤ reference.count)
    (hMidSLen : Wave3GSparseFiniteLossCm.sparsePacketLen reference.records reference.count ≤ midS.length)
    (columns : ℕ) (readyFam : BitYFlag.Ready F body columns)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) (mGrp + 2) F body)) (flags : List Bool)
    (t : Fibre startClass (endpointClasses startClass draws))
    (mem : FibreReplayMemberInputs (S := S) (U := U) (W := W) (top := top) (cap := cap)
      rh cg column privateRates margin kClock pos large startClass draws coinsIn afterA hA
      qQuery hqN c a lo hi M minRows receipts mRecA reference F body qQuota positive
      columns readyFam slots flags cFirstRef cGroupedRef cPreludeRef cMainRef cWideRef cNarRef midS t) :
    ExactMemberStage4Inputs column privateRates margin kClock mGrp pos large rh cg
      startClass (endpointClasses startClass draws) coinsIn t
      (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags) reference F body
      (concreteCaps F reference) qQuota positive slots
      (Wave3GSparseFiniteLossCm.streamOfBits midS) 0 :=
  (buildExactMemberStage4Inputs_with_ledger rh cg column privateRates margin kClock pos large
    startClass draws coinsIn afterA hA hreadA hunit hnoEarlySlot qQuery hqN mounted readyRun
    paidRun inputFits outputFits lo hi M minRows rowsA hCapA afterWideProbe cFirstRef
    cGroupedRef cPreludeRef cMainRef tailMain cWideRef cNarRef midS receipts hObsA hSplitA
    hAfterAll completedA numberedA hRecsA hPrintedA hNoFactorA mRecA mPrepA historyFirstA hPostA
    reference F body qQuota positive hQuotaLe hMidSLen columns readyFam slots flags t mem).1

/-- Anchor ledger identity (`Stage34ExecInstBundle.anchorLedgerEq`):
at `t = selfFibre x.1 x.2.1`, `(buildExactMemberStage4Inputs_for_fibre ...).ledger = ref`
immediately whenever `mem.ledgerT = ref`! -/
theorem buildExactMemberStage4Inputs_anchorLedgerEq
    {u v k mGrp S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (column privateRates : Parameters) (margin : ℚ) (kClock : ℕ)
    (pos : 0 < u * v) (large : 1 < u * v) (startClass : Classes u v)
    (draws : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)
    (coinsIn afterA : List Bool) (hA : History)
    (hreadA : (screens rh cg (classEquiv.symm startClass)
      (fun i => classEquiv.symm (draws i)) empty).read coinsIn = some (.complete hA, afterA))
    (hunit : IsUnit ((canonical startClass).norm : A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      startClass * T ^ 2 = startClass * (draws i) ^ 2 →
      IsUnit ((canonical T).norm : A u v))
    (qQuery : Query) (hqN : qQuery.N = u * v)
    {c : Plan qQuery.N} {a : Setting k qQuery.N} {cost : ℕ → ℕ → ℕ} {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (readyRun : Ready c a S U W) (paidRun : Paid c a S U W cost top)
    (inputFits : qQuery.N.size + 1 ≤ W)
    (outputFits : BitTape.Private.Source.output qQuery.N (desk qQuery.N U) (fuel qQuery.N) ≤ W)
    (lo hi M minRows : ℕ) (rowsA : List (Row qQuery.N))
    (hCapA : (hqN ▸ rowsA : List (Row (u * v))).map
      (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap)
    (afterWideProbe cFirstRef cGroupedRef cPreludeRef cMainRef tailMain cWideRef cNarRef midS : List Bool)
    (receipts : List T)
    (hObsA : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rowsA).read afterWideProbe =
      some (receipts, tailMain))
    (hSplitA : afterWideProbe = cMainRef ++ tailMain)
    (hAfterAll : afterA =
      (cFirstRef ++ cGroupedRef ++ cPreludeRef ++ cMainRef ++ ([] ++ (cWideRef ++ cNarRef))) ++ midS)
    (completedA : List (ReachedRow qQuery.N)) (numberedA : List (Record qQuery.N))
    (hRecsA : completedA.map (ReachedRow.receipt lo hi) = receipts)
    (hPrintedA : receipts = numberedA.map (frame lo hi))
    (hNoFactorA : MainFactorPickCm.first numberedA = none)
    (mRecA mPrepA : Store CofinalWinningDriverCm.Tape Cell)
    (historyFirstA : Store CofinalHistoryJobsMountCm.History Cell)
    (hPostA : Stage2PrepPost mRecA mPrepA lo hi minRows rowsA.length numberedA completedA historyFirstA)
    (reference : Ledger (u * v)) (F : Family (u * v) (mGrp + 2)) (body : T)
    (qQuota : ℕ) (positive : 0 < qQuota) (hQuotaLe : qQuota ≤ reference.count)
    (hMidSLen : Wave3GSparseFiniteLossCm.sparsePacketLen reference.records reference.count ≤ midS.length)
    (columns : ℕ) (readyFam : BitYFlag.Ready F body columns)
    (slots : List (ResidentRecipeQueueCm.Source (u * v) (mGrp + 2) F body)) (flags : List Bool)
    (memAnchor : FibreReplayMemberInputs (S := S) (U := U) (W := W) (top := top) (cap := cap)
      rh cg column privateRates margin kClock pos large startClass draws coinsIn afterA hA
      qQuery hqN c a lo hi M minRows receipts mRecA reference F body qQuota positive
      columns readyFam slots flags cFirstRef cGroupedRef cPreludeRef cMainRef cWideRef cNarRef midS
      (selfFibre startClass draws))
    (hAnchorEq : memAnchor.ledgerT = reference) :
    (buildExactMemberStage4Inputs_for_fibre rh cg column privateRates margin kClock pos large
      startClass draws coinsIn afterA hA hreadA hunit hnoEarlySlot qQuery hqN mounted readyRun
      paidRun inputFits outputFits lo hi M minRows rowsA hCapA afterWideProbe cFirstRef
      cGroupedRef cPreludeRef cMainRef tailMain cWideRef cNarRef midS receipts hObsA hSplitA
      hAfterAll completedA numberedA hRecsA hPrintedA hNoFactorA mRecA mPrepA historyFirstA hPostA
      reference F body qQuota positive hQuotaLe hMidSLen columns readyFam slots flags
      (selfFibre startClass draws) memAnchor).ledger = reference :=
  (buildExactMemberStage4Inputs_with_ledger rh cg column privateRates margin kClock pos large
    startClass draws coinsIn afterA hA hreadA hunit hnoEarlySlot qQuery hqN mounted readyRun
    paidRun inputFits outputFits lo hi M minRows rowsA hCapA afterWideProbe cFirstRef
    cGroupedRef cPreludeRef cMainRef tailMain cWideRef cNarRef midS receipts hObsA hSplitA
    hAfterAll completedA numberedA hRecsA hPrintedA hNoFactorA mRecA mPrepA historyFirstA hPostA
    reference F body qQuota positive hQuotaLe hMidSLen columns readyFam slots flags
    (selfFibre startClass draws) memAnchor).2.trans hAnchorEq

end Wave3GConcreteGoldenFibreMemberCm

#print axioms Wave3GConcreteGoldenFibreMemberCm.mainHybrid_source_box
#print axioms Wave3GConcreteGoldenFibreMemberCm.mainHybrid_primes_atoms
#print axioms Wave3GConcreteGoldenFibreMemberCm.concreteMainOriginCert_of_stage2
#print axioms Wave3GConcreteGoldenFibreMemberCm.preTrimSource_of_stage2
#print axioms Wave3GConcreteGoldenFibreMemberCm.concretePresents_of_stage2
#print axioms Wave3GConcreteGoldenFibreMemberCm.concretePresents_of_buildStage4ConcreteLedger
#print axioms Wave3GConcreteGoldenFibreMemberCm.selected_length_eq_count_true
#print axioms Wave3GConcreteGoldenFibreMemberCm.concreteMaskCount32_of_all_true
#print axioms Wave3GConcreteGoldenFibreMemberCm.concreteMaskCount32_of_stage23
#print axioms Wave3GConcreteGoldenFibreMemberCm.concreteQuota_of_maskCount
#print axioms Wave3GConcreteGoldenFibreMemberCm.stage23_fibre_executed_replay_clearD
#print axioms Wave3GConcreteGoldenFibreMemberCm.stage23_fibre_executed_replay_clearD_bounded
#print axioms Wave3GConcreteGoldenFibreMemberCm.scanFee_le_stage2ScanFeeCap
#print axioms Wave3GConcreteGoldenFibreMemberCm.landingBill_stage4TotalStagesWork_le_cap
#print axioms Wave3GConcreteGoldenFibreMemberCm.buildExactMemberStage4Inputs_for_fibre
#print axioms Wave3GConcreteGoldenFibreMemberCm.buildExactMemberStage4Inputs_anchorLedgerEq
