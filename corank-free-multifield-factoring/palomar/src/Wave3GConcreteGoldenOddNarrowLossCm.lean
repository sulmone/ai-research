/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage34InstCloseCm
public import Wave3GConcreteGoldenPhysReadersCm
public import NarrowExactOrdinaryMissCm
public import NarrowReachedReportUnionCm
public import NarrowOrderedGroupDepthCm
public import NarrowLiveGroupedPacketReaderCm
public import NarrowOrderedPlanInstallCm
public import NarrowBulkCensusCoverageCm
public import BulkReportCutoffCm
public import Wave3GClosedAnalyticWitnessesCm
public import Batteries.Tactic.OpenPrivate
import all Wave3GConcreteOpeningWiringCm

@[expose] public section

/-! Analytic Per-Band `reportGap` / Target-Miss Mean & Depth Bounds (`Blocker 3B` —
`Wave3GConcreteGoldenOddNarrowLossCm`):

1. **Universal Smooth-Report Loss & Completeness on `NarrowRationalReaderReachedCm.census`,
   `NarrowAlgebraicReaderReachedCm.allFields`, `NarrowOneGroupReaderCm.reader`, and
   `NarrowOrderedGroupReaderCm.reader`**:
   - Extracts a single global recognition cutoff `globalRecognitionCutoff rh grh : ℕ` from
     `NarrowReportMissCm.uniform` + `Wave3GClosedAnalyticWitnessesCm.fibres rh grh` so rational
     and algebraic passes with distinct smoothness cutoffs `y ≥ globalRecognitionCutoff rh grh`
     are bounded uniformly by `NarrowExactOrdinaryMissCm.loss N = (6 * N.size) / 2 ^ (128 * N.size)`.
   - Proves `reader_mean_congr_reachable` / `reader_mean_le_of_reachable` (unreachable `Reader`
     leaves contribute zero weight to `Reader.mean`) and `clip_eq_self_of_countP_le` (unclipped
     addresses retain every accepted rational rank in `NarrowOneGroupReaderCm.carriers`).
   - Defines `OneGroupSmoothComplete` and `OrderedGroupsSmoothComplete` and proves
     `orderedGroups_smooth_miss_mean`:
     `(NarrowOrderedGroupReaderCm.reader rh cg bulk plans).mean (indicator (¬ OrderedGroupsSmoothComplete ...))`
     `≤ (groupReportTickets cap rawRoom plans : ℝ) * NarrowExactOrdinaryMissCm.loss N`.

2. **Concrete Single-Band Shell Reader (`SingleBandPlanSpec`, `singleBandShellReader`,
   `BandSmoothComplete`)**:
   - Models the exact coin consumption of one Odd-Narrow band (`sourceWindowsReader` across
     demanded target windows, followed by `.evenBulk` and `.oddBulk` ordered-group passes,
     followed by deterministic post-shell lookup & commit assembly).
   - Proves `singleBandShellReader_depth_le` (`≤ spec.totalAllowance`), exact coin-read
     decomposition `singleBandShellReader_read_iff`, exact latch identity
     `commitQueue_missed_eq_latch_missed`, and per-band miss expectation bound
     `singleBandShellReader_miss_mean_le` (`≤ (spec.totalTickets : ℝ) * loss N`).

3. **Guarded Concrete Per-Band Reader (`concreteBandReaderOfSpec`, `concreteRawRsN`) &
   Eventual Room Bounds (`hBandMean`, `hBandDepth`, `hNarSummaryFit`, `hMissLatch`)**:
   - Defines `concreteBandDepthCap` fitting BOTH `narrowBandBudget` and
     `narrowSummaryCap / (m + 1)`.
   - Proves `loss_times_2pow64_le_threshold` (`2 ^ (64 * N.size) * loss N ≤ narrowBandThreshold40 column`
     for `max 3 (40 * (m + 1)) ≤ N.size`), `concreteRawRsN_mean_eventual` (`hBandMean`),
     `concreteRawRsN_depth_le` (`hBandDepth`), `concreteBandAllowance_fits_eventual` (every
     `Rate (2 * B column + margin / 2)` band allowance + `Rate` ticket count + band cutoffs
     eventually satisfy all clean-band guards under `Room` hypotheses!), and
     `concreteRawRsN_not_missed_of_anyBandMiss_false` (`hMissLatch`). -/
noncomputable section
namespace Wave3GConcreteGoldenOddNarrowLossCm

open Filter Real BitTape BitXCode BitYBackend BitTape.Packing
open FairStoppedSuffix FairStoppedSuffix.Reader
open FairCursorLaw (mapped map_mean)
open Coppersmith CoppersmithUnaryPeeling
open AuxiliaryPrintedScales (alphabet height)
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open RationalBandSpecsCm (value)
open CofinalGeneratedRoomCm (Room)
open ScheduledNativeClockCm (cutoff gen)
open CofinalScheduledWinsCm (coefficient)
open CofinalScheduleBudgetSplitCm (publicBudget)
open KalaiCompositeRow (Classes)
open Wave3GPrivateTenCenteredVisit (raw)
open PrivateVirtualUniform (indicator)
open PrivateCompletionMaskCm (Certificate)
open LaterBandTargetLatchCm (missed)
open NarrowAddressRunsCm (Group joined)
open NarrowCensusFieldsScreenCm (Field Carrier reply)
open NarrowGroupedStripRationalSoundCm (CertifiedPaid)
open NarrowCarrierRankWalkCm (fuel)
open NarrowOrderedGroupReaderCm (Plan)
open NarrowOrderedGroupDepthCm (allowance)
open NarrowGroupedStripTranscriptCm (scheduledCap)
open Wave3GConcreteOpeningWiringCm
  (rMainPool auxCount setupCoinsCap SetupScales SetupOpened)
open Wave3GConcreteGoldenStage3InstCm
  (narrowTailBudget narrowBandBudget reader_depth_bind_reachable)
open Wave3GConcreteGoldenStage4InstCm (sparseTailBudget)
open Wave3GConcreteGoldenOddNarrowReachCm
  (BandReadOut NarrowAfterWideOut narrowAfterWide commitQueue_missed_false_of_all_some
   narrowBand_no_miss_of_same_word_clean)
open Wave3GConcreteGoldenStage3ExecPackCm (NarrowTailOut)
open Wave3GConcreteGoldenPhysReadersCm
  (tailAfterSetupCap postSetupRemBudget narrowSummaryCap
   bandMissReaderOfBandReadOut bandMissReaderOfBandReadOut_depth
   not_missed_of_anyBandMiss_false)
open Wave3GConcreteGoldenStage34InstCloseCm
  (RoomSubdivided peelingChain_steps_valid StepPrimeCleanHit rawBadGroupedCleanShell
   narrowBandThreshold40 narrowBandThreshold40_nonneg)
open private rMainPool_depth_le units_mono_q from Wave3GConcreteOpeningWiringCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

attribute [local irreducible]
  Wave3GExactAuxDegree.degree
  BitYBaseCalls.initBody
  GroupedAuxNumeralsCm.groups
  FixedCompactProbeBudgetCm.fuel
  AuxiliaryPrintedScales.height
  LatePrivateCutoffs.units

/-! ### Section 1. Global Recognition Cutoff & Universal Smooth-Report Loss on
`NarrowOrderedGroupReaderCm.reader` -/

private theorem factorsTree_injective : Function.Injective BitYPrivate.factorsTree := by
  intro a
  induction a with
  | nil =>
    intro b eq
    cases b with
    | nil => rfl
    | cons _ _ => cases eq
  | cons e a ih =>
    intro b eq
    cases b with
    | nil => cases eq
    | cons f b =>
      change T.pair (.pair (num e.1) (num e.2)) (BitYPrivate.factorsTree a) =
        T.pair (.pair (num f.1) (num f.2)) (BitYPrivate.factorsTree b) at eq
      obtain ⟨head, tail⟩ := T.pair.inj eq
      obtain ⟨p, n⟩ := T.pair.inj head
      exact congrArg₂ List.cons
        (Prod.ext (BitYLocal.num_inj p) (BitYLocal.num_inj n)) (ih tail)

private theorem indicator_eq_one_or_zero (P : Prop) :
    indicator P = if P then (1 : ℝ) else 0 := by rfl

private theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  by_cases h : P <;> simp [indicator, h]

private theorem indicator_imp_le {P Q : Prop} (h : P → Q) :
    indicator P ≤ indicator Q := by
  by_cases hp : P
  · have hq := h hp
    simp [indicator, hp, hq]
  · by_cases hq : Q <;> simp [indicator, hp, hq]

private theorem indicator_or_le (P Q : Prop) :
    indicator (P ∨ Q) ≤ indicator P + indicator Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [indicator, hp, hq]

/-- Unreachable leaves of any `FairStoppedSuffix.Reader` carry zero weight in `Reader.mean`. -/
theorem reader_mean_congr_reachable {α : Type*} (r : Reader α) (f g : α → ℝ)
    (h : ∀ word a tail, r.read word = some (a, tail) → f a = g a) :
    r.mean f = r.mean g := by
  induction r with
  | done a =>
    exact h [] a [] rfl
  | draw l u ihl ihu =>
    have hl : l.mean f = l.mean g :=
      ihl (fun word a tail hr => h (false :: word) a tail hr)
    have hu : u.mean f = u.mean g :=
      ihu (fun word a tail hr => h (true :: word) a tail hr)
    change (l.mean f + u.mean f) / 2 = (l.mean g + u.mean g) / 2
    rw [hl, hu]

/-- Reachable-leaf monotonicity for `Reader.mean`. -/
theorem reader_mean_le_of_reachable {α : Type*} (r : Reader α) (f g : α → ℝ)
    (h : ∀ word a tail, r.read word = some (a, tail) → f a ≤ g a) :
    r.mean f ≤ r.mean g := by
  induction r with
  | done a =>
    exact h [] a [] rfl
  | draw l u ihl ihu =>
    have hl : l.mean f ≤ l.mean g :=
      ihl (fun word a tail hr => h (false :: word) a tail hr)
    have hu : u.mean f ≤ u.mean g :=
      ihu (fun word a tail hr => h (true :: word) a tail hr)
    change (l.mean f + u.mean f) / 2 ≤ (l.mean g + u.mean g) / 2
    linarith only [hl, hu]

/-- Support-guarded monotonicity for `Reader.mean`: `f a ≤ g a` is only required on leaves `a`
reachable with empty remainder (`∃ c, r.read c = some (a, [])`). -/
theorem reader_mean_mono_support {α : Type*} (r : Reader α) (f g : α → ℝ)
    (h : ∀ a, (∃ c, r.read c = some (a, [])) → f a ≤ g a) :
    r.mean f ≤ r.mean g := by
  induction r with
  | done a =>
    exact h a ⟨[], rfl⟩
  | draw l u ihl ihu =>
    have hl : l.mean f ≤ l.mean g :=
      ihl (fun a ⟨c, hc⟩ => h a ⟨false :: c, hc⟩)
    have hu : u.mean f ≤ u.mean g :=
      ihu (fun a ⟨c, hc⟩ => h a ⟨true :: c, hc⟩)
    change (l.mean f + u.mean f) / 2 ≤ (l.mean g + u.mean g) / 2
    linarith only [hl, hu]

/-- Global recognition smoothness threshold `Y₀` extracted once from
`NarrowReportMissCm.uniform` + `Wave3GClosedAnalyticWitnessesCm.fibres rh grh`! -/
def globalRecognitionCutoff (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) : ℕ :=
  let cg := Link1AcceptedClosure.production_character_grh grh
  Classical.choose (Filter.eventually_atTop.mp
    (NarrowReportMissCm.uniform rh cg (Wave3GClosedAnalyticWitnessesCm.fibres rh grh)))

theorem globalRecognitionCutoff_spec (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    ∀ y ≥ globalRecognitionCutoff rh grh, ∀ N a : ℕ,
      0 < a → a ≤ N ^ 3 → SmoothIntervals.smooth y a →
      (NarrowReportMissCm.reader rh cg N y a).mean (NarrowReportMissCm.missed y a) ≤
        NarrowExactOrdinaryMissCm.loss N :=
  Classical.choose_spec (Filter.eventually_atTop.mp
    (NarrowReportMissCm.uniform rh
      (Link1AcceptedClosure.production_character_grh grh)
      (Wave3GClosedAnalyticWitnessesCm.fibres rh grh)))

theorem loss_nonneg (N : ℕ) : 0 ≤ NarrowExactOrdinaryMissCm.loss N := by
  unfold NarrowExactOrdinaryMissCm.loss
  positivity

/-- When the number of `some` entries in `xs` does not exceed `cap`,
`NarrowGroupedStripClipCm.clip cap xs` leaves `xs` completely unchanged! -/
theorem clip_eq_self_of_countP_le :
    ∀ (cap : ℕ) (xs : List (Option (T × T))),
      xs.countP Option.isSome ≤ cap →
      NarrowGroupedStripClipCm.clip cap xs = xs
  | _, [], _ => rfl
  | cap, none :: rest, h => by
    simp only [List.countP_cons, Option.isSome_none, Bool.false_eq_true, ite_false,
      Nat.add_zero] at h
    simp only [NarrowGroupedStripClipCm.clip, NarrowCarrierRankWalkCm.remaining]
    have hReply : NarrowGroupedStripClipCm.reply cap none = none := by
      cases cap <;> rfl
    have hRem : (if (none : Option (T × T)).isSome = true then cap - 1 else cap) = cap := rfl
    rw [hReply, hRem, clip_eq_self_of_countP_le cap rest h]
  | 0, some _ :: _, h => by
    simp at h
  | cap + 1, some a :: rest, h => by
    simp only [List.countP_cons, Option.isSome_some, ite_true] at h
    have hRest : rest.countP Option.isSome ≤ cap := by omega
    simp only [NarrowGroupedStripClipCm.clip, NarrowGroupedStripClipCm.reply,
      Nat.succ_ne_zero, ite_false, NarrowCarrierRankWalkCm.remaining, Option.isSome_some,
      ite_true, Nat.add_sub_cancel]
    rw [clip_eq_self_of_countP_le cap rest hRest]

/-- Deterministic predicate identifying a valid `y`-smooth rational trial at rank `i` with
`Y₀ ≤ R.params.y` and `0 < cofactor ≤ N ^ 3`. -/
def smoothRankDemand {N : ℕ} (Y₀ : ℕ) (R : BitYSource.Rank.Request N)
    (bulk : Bool) (i : ℕ) : Prop :=
  let jb := NarrowGroupedStripRationalSoundCm.job R bulk i
  Y₀ ≤ R.params.y ∧
  Trial.got R i = true ∧
  jb.valid = true ∧
  0 < jb.quotient.cofactor ∧
  jb.quotient.cofactor ≤ N ^ 3 ∧
  SmoothIntervals.smooth R.params.y jb.quotient.cofactor

/-- Boolean scan detecting whether any `smoothRankDemand` rank in `answers` (starting at rank `i`)
returned `none`. -/
def censusSmoothMiss {N : ℕ} (Y₀ : ℕ) (R : BitYSource.Rank.Request N) (bulk : Bool) :
    ℕ → List (Option (T × T)) → Bool
  | _, [] => false
  | i, ans :: rest =>
      (decide (smoothRankDemand Y₀ R bulk i) && !ans.isSome) ||
        censusSmoothMiss Y₀ R bulk (i + 1) rest

theorem censusSmoothMiss_false_at {N : ℕ} (Y₀ : ℕ) (R : BitYSource.Rank.Request N)
    (bulk : Bool) :
    ∀ (base : ℕ) (answers : List (Option (T × T))) (k : ℕ) (hk : k < answers.length),
      censusSmoothMiss Y₀ R bulk base answers = false →
      smoothRankDemand Y₀ R bulk (base + k) →
      (answers[k]'hk).isSome = true
  | _, [], _, hk, _, _ => nomatch (Nat.not_lt_zero _ hk)
  | base, ans :: rest, 0, _, hFalse, hDem => by
    simp only [Nat.add_zero] at hDem
    simp only [censusSmoothMiss, Bool.or_eq_false_iff] at hFalse
    have h1 := hFalse.1
    rw [decide_eq_true hDem, Bool.true_and, Bool.not_eq_false'] at h1
    exact h1
  | base, _ :: rest, k + 1, hk, hFalse, hDem => by
    simp only [censusSmoothMiss, Bool.or_eq_false_iff] at hFalse
    have hk' : k < rest.length := by simp only [List.length_cons] at hk; omega
    have hDem' : smoothRankDemand Y₀ R bulk ((base + 1) + k) := by
      have heq : (base + 1) + k = base + (k + 1) := by omega
      rwa [heq]
    exact censusSmoothMiss_false_at Y₀ R bulk (base + 1) rest k hk' hFalse.2 hDem'

/-- Single-rank smooth-miss bound `≤ NarrowExactOrdinaryMissCm.loss N` at any rank `i` when
`Y₀ = globalRecognitionCutoff rh grh`. -/
theorem atRank_smooth_miss_mean (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH)
    {N : ℕ} (R : BitYSource.Rank.Request N) (bulk : Bool) (field i : ℕ) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    let Y₀ := globalRecognitionCutoff rh grh
    (NarrowRationalReaderReachedCm.atRank rh cg R bulk field i).mean
      (fun ans => indicator
        ((decide (smoothRankDemand Y₀ R bulk i) && !ans.isSome) = true)) ≤
      NarrowExactOrdinaryMissCm.loss N := by
  intro cg Y₀
  by_cases hDem : smoothRankDemand Y₀ R bulk i
  · have ⟨hY, hGot, hVal, hPos, hCube, hSm⟩ := hDem
    let jb := NarrowGroupedStripRationalSoundCm.job R bulk i
    have hUnif := globalRecognitionCutoff_spec rh grh R.params.y hY N
      jb.quotient.cofactor hPos hCube hSm
    unfold NarrowRationalReaderReachedCm.atRank
    simp only [hGot, hVal, ite_true, map_mean]
    have hDec : decide (smoothRankDemand Y₀ R bulk i) = true := decide_eq_true hDem
    have hPoint : ∀ r : FifthPrintedGateWiring.Report,
        indicator ((decide (smoothRankDemand Y₀ R bulk i) &&
          !((NarrowGroupedStripRankReplayCm.answer bulk field R i
            (NarrowRationalReadStepCm.flags jb r) r).isSome)) = true) =
        NarrowReportMissCm.missed R.params.y jb.quotient.cofactor r := by
      intro r
      rw [hDec, Bool.true_and]
      have hCutEq : jb.quotient.cutoff = R.params.y := rfl
      change indicator ((!((NarrowGroupedStripRankReplayCm.answer bulk field R i
        (BitPrivatePointInput.acceptTest jb.quotient.cutoff jb.quotient.cofactor r.factors) r).isSome)) = true) = _
      rw [hCutEq]
      by_cases hAcc : FifthPrintedGateWiring.accepts R.params.y jb.quotient.cofactor r.factors
      · have hYes := (BitPrivatePointInput.accept_test rh cg _ _ _).mpr hAcc
        simp [NarrowGroupedStripRankReplayCm.answer, hYes, NarrowReportMissCm.missed,
          hAcc, indicator]
      · have hNo : BitPrivatePointInput.acceptTest R.params.y jb.quotient.cofactor r.factors = false :=
          Bool.eq_false_iff.mpr (fun h => hAcc ((BitPrivatePointInput.accept_test rh cg _ _ _).mp h))
        simp [NarrowGroupedStripRankReplayCm.answer, hNo, NarrowReportMissCm.missed,
          hAcc, indicator]
    have hEqMean :
        (NarrowRationalReaderReachedCm.report rh cg R bulk i).mean
          (fun r => indicator ((decide (smoothRankDemand Y₀ R bulk i) &&
            !((NarrowGroupedStripRankReplayCm.answer bulk field R i
              (NarrowRationalReadStepCm.flags jb r) r).isSome)) = true)) =
        (NarrowRationalReaderReachedCm.report rh cg R bulk i).mean
          (NarrowReportMissCm.missed R.params.y jb.quotient.cofactor) := by
      congr 1; funext r; exact hPoint r
    change (NarrowRationalReaderReachedCm.report rh cg R bulk i).mean
      (fun r => indicator ((decide (smoothRankDemand Y₀ R bulk i) &&
        !((NarrowGroupedStripRankReplayCm.answer bulk field R i
          (NarrowRationalReadStepCm.flags jb r) r).isSome)) = true)) ≤ _
    rw [hEqMean]
    exact hUnif
  · have hZero : (fun ans : Option (T × T) =>
        indicator ((decide (smoothRankDemand Y₀ R bulk i) && !ans.isSome) = true)) =
        fun _ => 0 := by
      funext ans
      simp [decide_eq_false hDem, indicator]
    rw [hZero, Reader.mean_const]
    exact loss_nonneg N

/-- Full rational census smooth-miss bound `≤ (n : ℝ) * NarrowExactOrdinaryMissCm.loss N`. -/
theorem census_smooth_miss_mean (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH)
    {N : ℕ} (R : BitYSource.Rank.Request N) (bulk : Bool) (field : ℕ) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    let Y₀ := globalRecognitionCutoff rh grh
    ∀ (i n : ℕ),
      (NarrowRationalReaderReachedCm.census rh cg R bulk field i n).mean
        (fun answers => indicator (censusSmoothMiss Y₀ R bulk i answers = true)) ≤
        (n : ℝ) * NarrowExactOrdinaryMissCm.loss N := by
  intro cg Y₀ i n
  induction n generalizing i with
  | zero =>
    simp [NarrowRationalReaderReachedCm.census, censusSmoothMiss, indicator, Reader.mean]
  | succ n ih =>
    simp only [NarrowRationalReaderReachedCm.census, Reader.mean_bind]
    have hHead := atRank_smooth_miss_mean rh grh R bulk field i
    have hTail := ih (i + 1)
    have hPerAns (ans : Option (T × T)) :
        (mapped (NarrowRationalReaderReachedCm.census rh cg R bulk field (i + 1) n) (ans :: ·)).mean
          (fun answers => indicator (censusSmoothMiss Y₀ R bulk i answers = true)) ≤
        indicator ((decide (smoothRankDemand Y₀ R bulk i) && !ans.isSome) = true) +
          (n : ℝ) * NarrowExactOrdinaryMissCm.loss N := by
      rw [map_mean]
      have hPt : ∀ rest : List (Option (T × T)),
          indicator (censusSmoothMiss Y₀ R bulk i (ans :: rest) = true) ≤
            indicator ((decide (smoothRankDemand Y₀ R bulk i) && !ans.isSome) = true) +
              indicator (censusSmoothMiss Y₀ R bulk (i + 1) rest = true) := by
        intro rest
        have hOr : (censusSmoothMiss Y₀ R bulk i (ans :: rest) = true) ↔
            (((decide (smoothRankDemand Y₀ R bulk i) && !ans.isSome) = true) ∨
             (censusSmoothMiss Y₀ R bulk (i + 1) rest = true)) := by
          simp [censusSmoothMiss, Bool.or_eq_true]
        rw [show indicator (censusSmoothMiss Y₀ R bulk i (ans :: rest) = true) =
              indicator (((decide (smoothRankDemand Y₀ R bulk i) && !ans.isSome) = true) ∨
                (censusSmoothMiss Y₀ R bulk (i + 1) rest = true))
            from congrArg indicator (propext hOr)]
        exact indicator_or_le _ _
      have hMono := PrintedDovetailRound.mean_mono
        (NarrowRationalReaderReachedCm.census rh cg R bulk field (i + 1) n) hPt
      rw [Reader.mean_add, Reader.mean_const] at hMono
      exact hMono.trans (add_le_add le_rfl hTail)
    have hBound := PrintedDovetailRound.mean_mono
      (NarrowRationalReaderReachedCm.atRank rh cg R bulk field i) hPerAns
    rw [Reader.mean_add, Reader.mean_const] at hBound
    have hTot := hBound.trans (add_le_add hHead le_rfl)
    push_cast
    linarith only [hTot]

/-- Deterministic boolean mask for smooth algebraic trials with `Y₀ ≤ cutoff`. -/
def smoothAlgNeed {N : ℕ} {entry : T} {R : BitYSource.Rank.Request N}
    (Y₀ : ℕ) (f : Field entry R) (x : Carrier R) : Bool :=
  let jb := NarrowGroupedStripAlgebraicTranscriptCm.job f x
  decide (jb.fast = false ∧ Y₀ ≤ jb.cutoff ∧ 0 < jb.cofactor ∧
    jb.cofactor ≤ N ^ 3 ∧ SmoothIntervals.smooth jb.cutoff jb.cofactor)

private theorem tickets_le_mul {N : ℕ} {entry : T} {R : BitYSource.Rank.Request N}
    (rs : List (Carrier R)) (fs : List (Field entry R))
    (need : Field entry R → Carrier R → Bool) :
    NarrowReachedReportUnionCm.tickets rs fs need ≤ fs.length * rs.length := by
  unfold NarrowReachedReportUnionCm.tickets
  induction fs with
  | nil => simp
  | cons f rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 : rs.countP (need f) ≤ rs.length := List.countP_le_length
    omega

/-- Full algebraic `allFields` smooth-miss bound `≤ (fs.length * rs.length : ℝ) * loss N`
via `NarrowReachedReportUnionCm.group_bill` and `globalRecognitionCutoff_spec`! -/
theorem allFields_smooth_miss_mean (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH)
    {N : ℕ} {entry : T} {R : BitYSource.Rank.Request N}
    (rs : List (Carrier R)) (fs : List (Field entry R)) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    let Y₀ := globalRecognitionCutoff rh grh
    (NarrowAlgebraicReaderReachedCm.allFields rh cg rs fs).mean
      (fun ys => indicator
        (NarrowReachedReportUnionCm.anyField
          (fs.map (fun f => rs.map (smoothAlgNeed Y₀ f))) ys = true)) ≤
      ((fs.length * rs.length : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss N := by
  intro cg Y₀
  have hDebitEq :
      (fun ys => indicator
        (NarrowReachedReportUnionCm.anyField
          (fs.map (fun f => rs.map (smoothAlgNeed Y₀ f))) ys = true)) =
      (fun ys => NarrowReachedReportUnionCm.debit
        (NarrowReachedReportUnionCm.anyField
          (fs.map (fun f => rs.map (smoothAlgNeed Y₀ f))) ys)) := by
    funext ys
    cases NarrowReachedReportUnionCm.anyField
      (fs.map (fun f => rs.map (smoothAlgNeed Y₀ f))) ys <;>
      simp [indicator, NarrowReachedReportUnionCm.debit]
  rw [hDebitEq]
  have hBill := NarrowReachedReportUnionCm.group_bill rh cg rs fs
    (smoothAlgNeed Y₀) (NarrowExactOrdinaryMissCm.loss N) (by
      intro f _ x _ hNeed
      unfold smoothAlgNeed at hNeed
      obtain ⟨hFast, hY, hPos, hCube, hSm⟩ := of_decide_eq_true hNeed
      let jb := NarrowGroupedStripAlgebraicTranscriptCm.job f x
      have hForRep : ∀ a : FifthPrintedGateWiring.Report,
          NarrowReachedReportUnionCm.debit
            (NarrowReachedReportUnionCm.flag true
              (reply f x (NarrowGroupedStripAlgebraicTranscriptCm.accepted f x a) a)) =
          NarrowReportMissCm.missed jb.cutoff jb.cofactor a := by
        intro a
        unfold NarrowGroupedStripAlgebraicTranscriptCm.accepted
        by_cases hVal : FifthPrintedGateWiring.accepts jb.cutoff jb.cofactor a.factors
        · have hYes := (BitPrivatePointInput.accept_test rh cg _ _ _).mpr hVal
          simp [jb, hYes, hVal, NarrowReachedReportUnionCm.flag, reply,
            NarrowReachedReportUnionCm.debit, NarrowReportMissCm.missed,
            BandCandidateArchiveCm.row]
        · have hNo : BitPrivatePointInput.acceptTest jb.cutoff jb.cofactor a.factors = false :=
            Bool.eq_false_iff.mpr (fun p => hVal ((BitPrivatePointInput.accept_test rh cg _ _ _).mp p))
          simp [jb, hNo, hVal, NarrowReachedReportUnionCm.flag, reply,
            NarrowReachedReportUnionCm.debit, NarrowReportMissCm.missed]
      simp_rw [hForRep]
      rw [NarrowAlgebraicReaderReachedCm.reader]
      simp only [hFast, Bool.false_eq_true, ite_false]
      have hJN : jb.N = N := rfl
      rw [hJN]
      exact globalRecognitionCutoff_spec rh grh jb.cutoff hY N jb.cofactor hPos hCube hSm)
  have hTkt : (NarrowReachedReportUnionCm.tickets rs fs (smoothAlgNeed Y₀) : ℝ) ≤
      ((fs.length * rs.length : ℕ) : ℝ) := by
    exact_mod_cast tickets_le_mul rs fs (smoothAlgNeed Y₀)
  exact hBill.trans (mul_le_mul_of_nonneg_right hTkt (loss_nonneg N))

/-- Helper: if `entries base answers` contains `some (stamp, outRat)` at offset `k` (`i = base + k`),
then `∃ c ∈ rows, c.ordinal = base + k`. -/
private theorem mem_entries_of_getElem_isSome :
    ∀ (base : ℕ) (answers : List (Option (T × T))) (k : ℕ) (hk : k < answers.length),
      (answers[k]'hk).isSome = true →
      ∃ stamp outRat,
        T.pair (num (base + k)) (.pair stamp outRat) ∈
          NarrowCensusFieldMountCm.entries base answers
  | _, [], _, hk, _ => nomatch (Nat.not_lt_zero _ hk)
  | base, none :: _, 0, _, hSome => by simp at hSome
  | base, some (stamp, outRat) :: _, 0, _, _ =>
    ⟨stamp, outRat, by simp [NarrowCensusFieldMountCm.entries]⟩
  | base, opt :: rest, k + 1, hk, hSome => by
    have hk' : k < rest.length := by simp only [List.length_cons] at hk; omega
    obtain ⟨stamp, outRat, hMem⟩ :=
      mem_entries_of_getElem_isSome (base + 1) rest k hk' hSome
    have hEq : base + 1 + k = base + (k + 1) := by omega
    rw [hEq] at hMem
    refine ⟨stamp, outRat, ?_⟩
    cases opt <;> simp [NarrowCensusFieldMountCm.entries, hMem]

/-- Helper: when `anyRow (rs.map need) row = false` and `row.length = rs.length`, every
`x ∈ rs` with `need x = true` has a non-nil entry in `row`! -/
private theorem anyRow_false_non_nil {α : Type*} (need : α → Bool) :
    ∀ (rs : List α) (rows : List T) (hLen : rs.length = rows.length),
      NarrowReachedReportUnionCm.anyRow (rs.map need) rows = false →
      ∀ (idx : ℕ) (hIdx : idx < rs.length),
        need (rs[idx]'hIdx) = true →
        (rows[idx]'(hIdx.trans_eq hLen)) ≠ .nil
  | [], _, _, _, _, hIdx, _ => nomatch (Nat.not_lt_zero _ hIdx)
  | _ :: _, [], hLen, _, _, _, _ => by simp at hLen
  | x :: xs, y :: ys, hLen, hFalse, 0, _, hNeed => by
    change need x = true at hNeed
    change (NarrowReachedReportUnionCm.flag (need x) y ||
      NarrowReachedReportUnionCm.anyRow (xs.map need) ys) = false at hFalse
    rw [Bool.or_eq_false_iff] at hFalse
    have h1 := hFalse.1
    unfold NarrowReachedReportUnionCm.flag at h1
    rw [hNeed, Bool.true_and, decide_eq_false_iff_not] at h1
    exact h1
  | _ :: xs, _ :: ys, hLen, hFalse, idx + 1, hIdx, hNeed => by
    simp only [List.map_cons, NarrowReachedReportUnionCm.anyRow,
      Bool.or_eq_false_iff] at hFalse
    have hLen' : xs.length = ys.length := by simp only [List.length_cons] at hLen; omega
    have hIdx' : idx < xs.length := by simp only [List.length_cons] at hIdx; omega
    exact anyRow_false_non_nil need xs ys hLen' hFalse.2 idx hIdx' hNeed

/-- Exact reachable-leaf characterization of `NarrowAlgebraicReaderReachedCm.field`: every
reachable output `rows` has `rows.length = rs.length` and at index `idx` equals
`reply f rs[idx] (accepted f rs[idx] alg) alg` for some `alg : Report`! -/
private theorem field_read_shape {rh : RiemannHypothesis} {cg : CharacterAbel.GRH}
    {N : ℕ} {entry : T} {R : BitYSource.Rank.Request N} (f : Field entry R) :
    ∀ (rs : List (Carrier R)) (word : List Bool) (rows : List T) (tail : List Bool),
      (NarrowAlgebraicReaderReachedCm.field rh cg f rs).read word = some (rows, tail) →
      ∃ (hLen : rows.length = rs.length),
        ∀ (idx : ℕ) (hIdx : idx < rs.length),
          ∃ alg : FifthPrintedGateWiring.Report,
            rows[idx]'(hIdx.trans_eq hLen.symm) =
              reply f (rs[idx]'hIdx)
                (NarrowGroupedStripAlgebraicTranscriptCm.accepted f (rs[idx]'hIdx) alg) alg
  | [], _, rows, _, hRead => by
    simp only [NarrowAlgebraicReaderReachedCm.field, Reader.read, Option.some.injEq,
      Prod.mk.injEq] at hRead
    obtain ⟨rfl, _⟩ := hRead
    exact ⟨rfl, fun _ h => nomatch (Nat.not_lt_zero _ h)⟩
  | r :: rs, word, rows, tail, hRead => by
    simp only [NarrowAlgebraicReaderReachedCm.field, mapped, Reader.execute_bind] at hRead
    cases hHd : (NarrowAlgebraicReaderReachedCm.reader rh cg
        (NarrowGroupedStripAlgebraicTranscriptCm.job f r)).read word with
    | none => simp [hHd] at hRead
    | some p1 =>
      obtain ⟨alg, rest⟩ := p1
      simp only [hHd] at hRead
      cases hTl : (NarrowAlgebraicReaderReachedCm.field rh cg f rs).read rest with
      | none => simp [hTl] at hRead
      | some p2 =>
        obtain ⟨ys, rem⟩ := p2
        simp only [hTl, Reader.read, Option.some.injEq, Prod.mk.injEq] at hRead
        obtain ⟨rfl, rfl⟩ := hRead
        obtain ⟨hLen, hAt⟩ := field_read_shape f rs rest ys rem hTl
        refine ⟨by simp [hLen], ?_⟩
        intro idx hIdx
        cases idx with
        | zero => exact ⟨alg, rfl⟩
        | succ k =>
          have hk : k < rs.length := by simp only [List.length_cons] at hIdx; omega
          exact hAt k hk

/-- Exact reachable-leaf characterization of `NarrowAlgebraicReaderReachedCm.allFields`! -/
private theorem allFields_read_shape {rh : RiemannHypothesis} {cg : CharacterAbel.GRH}
    {N : ℕ} {entry : T} {R : BitYSource.Rank.Request N}
    (rs : List (Carrier R)) :
    ∀ (fs : List (Field entry R)) (word : List Bool) (yss : List (List T)) (tail : List Bool),
      (NarrowAlgebraicReaderReachedCm.allFields rh cg rs fs).read word = some (yss, tail) →
      ∃ (hYLen : yss.length = fs.length),
        ∀ (fIdx : ℕ) (hf : fIdx < fs.length),
          let rows := yss[fIdx]'(hf.trans_eq hYLen.symm)
          ∃ (hRLen : rows.length = rs.length),
            ∀ (cIdx : ℕ) (hc : cIdx < rs.length),
              ∃ alg : FifthPrintedGateWiring.Report,
                rows[cIdx]'(hc.trans_eq hRLen.symm) =
                  reply (fs[fIdx]'hf) (rs[cIdx]'hc)
                    (NarrowGroupedStripAlgebraicTranscriptCm.accepted
                      (fs[fIdx]'hf) (rs[cIdx]'hc) alg) alg
  | [], _, yss, _, hRead => by
    simp only [NarrowAlgebraicReaderReachedCm.allFields, Reader.read, Option.some.injEq,
      Prod.mk.injEq] at hRead
    obtain ⟨rfl, _⟩ := hRead
    exact ⟨rfl, fun _ h => nomatch (Nat.not_lt_zero _ h)⟩
  | f :: fs, word, yss, tail, hRead => by
    simp only [NarrowAlgebraicReaderReachedCm.allFields, mapped, Reader.execute_bind] at hRead
    cases hHd : (NarrowAlgebraicReaderReachedCm.field rh cg f rs).read word with
    | none => simp [hHd] at hRead
    | some p1 =>
      obtain ⟨row, rest⟩ := p1
      simp only [hHd] at hRead
      cases hTl : (NarrowAlgebraicReaderReachedCm.allFields rh cg rs fs).read rest with
      | none => simp [hTl] at hRead
      | some p2 =>
        obtain ⟨more, rem⟩ := p2
        simp only [hTl, Reader.read, Option.some.injEq, Prod.mk.injEq] at hRead
        obtain ⟨rfl, rfl⟩ := hRead
        obtain ⟨hRowLen, hRowAt⟩ := field_read_shape f rs word row rest hHd
        obtain ⟨hMoreLen, hMoreAt⟩ := allFields_read_shape rs fs rest more rem hTl
        refine ⟨by simp [hMoreLen], ?_⟩
        intro fIdx hf
        cases fIdx with
        | zero => exact ⟨hRowLen, hRowAt⟩
        | succ k =>
          have hk : k < fs.length := by simp only [List.length_cons] at hf; omega
          exact hMoreAt k hk

private theorem anyField_false_at {N : ℕ} {entry : T} {R : BitYSource.Rank.Request N}
    (Y₀ : ℕ) (rs : List (Carrier R)) :
    ∀ (fs : List (Field entry R)) (yss : List (List T)) (hLen : yss.length = fs.length),
      NarrowReachedReportUnionCm.anyField
        (fs.map (fun f => rs.map (smoothAlgNeed Y₀ f))) yss = false →
      ∀ (fIdx : ℕ) (hf : fIdx < fs.length),
        NarrowReachedReportUnionCm.anyRow
          (rs.map (smoothAlgNeed Y₀ (fs[fIdx]'hf)))
          (yss[fIdx]'(hf.trans_eq hLen.symm)) = false
  | [], _, _, _, _, hf => nomatch (Nat.not_lt_zero _ hf)
  | _ :: _, [], hLen, _, _, _ => by simp at hLen
  | _ :: _, _ :: _, _, hFalse, 0, _ => by
    simp only [List.map_cons, NarrowReachedReportUnionCm.anyField,
      Bool.or_eq_false_iff] at hFalse
    exact hFalse.1
  | _ :: fs, _ :: yss, hLen, hFalse, fIdx + 1, hf => by
    simp only [List.map_cons, NarrowReachedReportUnionCm.anyField,
      Bool.or_eq_false_iff] at hFalse
    have hLen' : yss.length = fs.length := by simp only [List.length_cons] at hLen; omega
    have hf' : fIdx < fs.length := by simp only [List.length_cons] at hf; omega
    exact anyField_false_at Y₀ rs fs yss hLen' hFalse.2 fIdx hf'

/-- One-group smooth-report completeness predicate on `ys : List (List T)` produced by
`NarrowOneGroupReaderCm.reader a rh cg bulk`:
whenever group `g` is unclipped at `cap` (every `CertifiedPaid` census has `≤ cap` hits),
every smooth valid rational rank `i < fuel R.s` (`smoothRankDemand Y₀ R bulk i`) and every
field `f ∈ a.fields` whose algebraic trial at rank `i` is smooth (`Y₀ ≤ f.request.params.Y`,
`fast = false`, `0 < norm ≤ N ^ 3`, `smooth Y norm`) emits an accepted non-nil archive row
`BandCandidateArchiveCm.row (BandCandidateCm.metadata false f.id f.request i) rat alg ∈ ys.flatten`
with `accepts R.params.y ratCof rat.factors` and `accepts f.request.params.Y algCof alg.factors`! -/
def OneGroupSmoothComplete
    {N : ℕ} {entry : T} {cap L C : ℕ} {g : Group N}
    (Y₀ : ℕ) (a : NarrowOneGroupReaderCm.Ready entry cap L C g) (bulk : Bool)
    (ys : List (List T)) : Prop :=
  (∀ answers, CertifiedPaid g.head.request bulk a.field 0 answers →
    answers.countP Option.isSome ≤ cap) →
  ∀ i < fuel g.head.request.s, smoothRankDemand Y₀ g.head.request bulk i →
    ∀ f ∈ a.fields,
      f.request.params.fast = false →
      Y₀ ≤ f.request.params.Y →
      0 < BitPrivateInternalInput.norm f.request.F (f.request.job i).v →
      BitPrivateInternalInput.norm f.request.F (f.request.job i).v ≤ N ^ 3 →
      SmoothIntervals.smooth f.request.params.Y
        (BitPrivateInternalInput.norm f.request.F (f.request.job i).v) →
      ∃ (rat alg : FifthPrintedGateWiring.Report),
        FifthPrintedGateWiring.accepts g.head.request.params.y
          (NarrowGroupedStripRationalSoundCm.job g.head.request bulk i).quotient.cofactor
          rat.factors ∧
        FifthPrintedGateWiring.accepts f.request.params.Y
          (BitPrivateInternalInput.norm f.request.F (f.request.job i).v) alg.factors ∧
        BandCandidateArchiveCm.row
          (BandCandidateCm.metadata false f.id f.request i) rat alg ∈ ys.flatten

/-- One-group smooth-miss expectation bound on `NarrowOneGroupReaderCm.reader a rh cg bulk`:
`≤ ((rawRoom + a.fields.length * cap : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss N`! -/
theorem oneGroup_smooth_miss_mean (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH)
    {N : ℕ} {entry : T} {cap L C rawRoom : ℕ} {g : Group N}
    (a : NarrowOneGroupReaderCm.Ready entry cap L C g) (bulk : Bool)
    (hRaw : fuel g.head.request.s ≤ rawRoom) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    let Y₀ := globalRecognitionCutoff rh grh
    (NarrowOneGroupReaderCm.reader a rh cg bulk).mean
      (fun ys => indicator (¬ OneGroupSmoothComplete Y₀ a bulk ys)) ≤
      ((rawRoom + a.fields.length * cap : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss N := by
  intro cg Y₀
  let R := g.head.request
  by_cases hUnclip : ∀ answers, CertifiedPaid R bulk a.field 0 answers →
      answers.countP Option.isSome ≤ cap
  · rw [NarrowOneGroupReaderCm.reader, Reader.mean_bind]
    have hCenMean := census_smooth_miss_mean rh grh R bulk a.field 0 (fuel R.s)
    have hReachLe :
        (NarrowRationalReaderReachedCm.census rh cg R bulk a.field 0 (fuel R.s)).mean
          (fun answers =>
            (NarrowOneGroupReaderCm.finish a rh cg bulk answers).mean
              (fun ys => indicator (¬ OneGroupSmoothComplete Y₀ a bulk ys))) ≤
        (NarrowRationalReaderReachedCm.census rh cg R bulk a.field 0 (fuel R.s)).mean
          (fun answers =>
            indicator (censusSmoothMiss Y₀ R bulk 0 answers = true) +
              ((a.fields.length * cap : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss N) := by
      apply reader_mean_le_of_reachable
      intro word answers tail hReadCen
      obtain ⟨_, _, hLenAns, hScan⟩ :=
        NarrowRationalReaderReachedCm.physical a.ready a.stock a.counts a.slots hReadCen
      have hCert : CertifiedPaid R bulk a.field 0 answers :=
        (NarrowGroupedStripRationalTranscriptCm.Scan.project a.ready hScan).2
      unfold NarrowOneGroupReaderCm.finish
      rw [dite_eq_left hCert]
      let rs := NarrowOneGroupReaderCm.carriers hCert cap
      have hRsSpec := (NarrowGroupedStripCarriersCm.receipt
        (NarrowGroupedStripClipCm.typed (NarrowGroupedStripRationalSoundCm.encoded hCert) cap)).choose_spec
      change rs.map Carrier.tree = _ ∧ rs.length = _ at hRsSpec
      have hRsLen : rs.length ≤ cap := by
        rw [hRsSpec.2, NarrowGroupedStripClipCm.count]
        exact min_le_left _ _
      by_cases hCenMiss : censusSmoothMiss Y₀ R bulk 0 answers = true
      · rw [show indicator (censusSmoothMiss Y₀ R bulk 0 answers = true) = 1
            from by simp [indicator, hCenMiss]]
        have hOne : (NarrowAlgebraicReaderReachedCm.allFields rh cg rs a.fields).mean
            (fun ys => indicator (¬ OneGroupSmoothComplete Y₀ a bulk ys)) ≤ 1 := by
          have h1 := PrintedDovetailRound.mean_mono
            (NarrowAlgebraicReaderReachedCm.allFields rh cg rs a.fields)
            (fun ys => (by by_cases hP : ¬ OneGroupSmoothComplete Y₀ a bulk ys <;>
              simp [indicator, hP] : indicator (¬ OneGroupSmoothComplete Y₀ a bulk ys) ≤ 1))
          rwa [Reader.mean_const] at h1
        have hNonneg : (0 : ℝ) ≤ ((a.fields.length * cap : ℕ) : ℝ) *
            NarrowExactOrdinaryMissCm.loss N :=
          mul_nonneg (Nat.cast_nonneg _) (loss_nonneg N)
        exact hOne.trans (le_add_of_nonneg_right hNonneg)
      · have hCenFalse : censusSmoothMiss Y₀ R bulk 0 answers = false :=
          Bool.eq_false_iff.mpr hCenMiss
        rw [show indicator (censusSmoothMiss Y₀ R bulk 0 answers = true) = 0
            from by simp [indicator, hCenMiss], zero_add]
        have hClipEq : NarrowGroupedStripClipCm.clip cap answers = answers :=
          clip_eq_self_of_countP_le cap answers (hUnclip answers hCert)
        have hDom :
            (NarrowAlgebraicReaderReachedCm.allFields rh cg rs a.fields).mean
              (fun ys => indicator (¬ OneGroupSmoothComplete Y₀ a bulk ys)) ≤
            (NarrowAlgebraicReaderReachedCm.allFields rh cg rs a.fields).mean
              (fun ys => indicator
                (NarrowReachedReportUnionCm.anyField
                  (a.fields.map (fun f => rs.map (smoothAlgNeed Y₀ f))) ys = true)) := by
          apply reader_mean_le_of_reachable
          intro wordAlg ys tailAlg hReadAlg
          apply indicator_imp_le
          intro hNotComp
          by_contra hNotAny
          have hAnyFalse : NarrowReachedReportUnionCm.anyField
              (a.fields.map (fun f => rs.map (smoothAlgNeed Y₀ f))) ys = false :=
            Bool.eq_false_iff.mpr hNotAny
          apply hNotComp
          intro _ i hi hDem f hf hFast hYF hPosF hCubeF hSmF
          have hiAns : i < answers.length := hLenAns.symm ▸ hi
          have hIsSome := censusSmoothMiss_false_at Y₀ R bulk 0 answers i hiAns hCenFalse
            (by simpa only [Nat.zero_add] using hDem)
          obtain ⟨stamp, outRat, hMemEnt⟩ :=
            mem_entries_of_getElem_isSome 0 answers i hiAns hIsSome
          simp only [Nat.zero_add] at hMemEnt
          have hMemClipEnt : T.pair (num i) (.pair stamp outRat) ∈
              NarrowCensusFieldMountCm.entries 0 (NarrowGroupedStripClipCm.clip cap answers) := by
            rwa [hClipEq]
          rw [← hRsSpec.1] at hMemClipEnt
          obtain ⟨c, hcMem, hcTree⟩ := List.mem_map.mp hMemClipEnt
          have hcOrd : c.ordinal = i :=
            BitYLocal.num_inj (congrArg T.left hcTree)
          have hInOrigEnt : c.tree ∈ NarrowCensusFieldMountCm.entries 0 answers := by
            rw [← hClipEq, ← hRsSpec.1]
            exact List.mem_map_of_mem hcMem
          obtain ⟨ratOrig, hRatOutEq, _, hRatReply⟩ :=
            NarrowGroupedStripOriginCm.carrier hCert c hInOrigEnt
          have hRatAccTest : BitPrivatePointInput.acceptTest R.params.y
              (NarrowGroupedStripRationalSoundCm.job R bulk c.ordinal).quotient.cofactor
              ratOrig.factors = true :=
            NarrowGroupedStripRationalSoundCm.accepted R bulk c.ordinal ratOrig hRatReply
          have hRatAcc : FifthPrintedGateWiring.accepts R.params.y
              (NarrowGroupedStripRationalSoundCm.job R bulk i).quotient.cofactor
              c.rational.factors := by
            have h1 := (BitPrivatePointInput.accept_test rh cg _ _ _).mp hRatAccTest
            rw [hcOrd] at h1
            have hFactorsEq : c.rational.factors = ratOrig.factors :=
              factorsTree_injective (congrArg T.left hRatOutEq)
            rwa [hFactorsEq]
          obtain ⟨fIdx, hfIdx, hfEq⟩ := List.mem_iff_getElem.mp hf
          obtain ⟨cIdx, hcIdx, hcEq⟩ := List.mem_iff_getElem.mp hcMem
          obtain ⟨hYsLen, hYsAt⟩ := allFields_read_shape rs a.fields wordAlg ys tailAlg hReadAlg
          obtain ⟨hRowLen, hRowAt⟩ := hYsAt fIdx hfIdx
          obtain ⟨alg, hCellEq⟩ := hRowAt cIdx hcIdx
          have hAnyRowFalse := anyField_false_at Y₀ rs a.fields ys hYsLen hAnyFalse fIdx hfIdx
          have hNeedTrue : smoothAlgNeed Y₀ (a.fields[fIdx]'hfIdx) (rs[cIdx]'hcIdx) = true := by
            unfold smoothAlgNeed
            rw [hfEq, hcEq]
            apply decide_eq_true
            have hCut : (NarrowGroupedStripAlgebraicTranscriptCm.job f c).cutoff =
                f.request.params.Y := rfl
            have hCof : (NarrowGroupedStripAlgebraicTranscriptCm.job f c).cofactor =
                BitPrivateInternalInput.norm f.request.F (f.request.job i).v := by
              change BitPrivateInternalInput.norm f.request.F (f.request.job c.ordinal).v = _
              rw [hcOrd]
            have hFst : (NarrowGroupedStripAlgebraicTranscriptCm.job f c).fast =
                f.request.params.fast := rfl
            exact ⟨hFst.trans hFast, hCut ▸ hYF, hCof ▸ hPosF, hCof ▸ hCubeF,
              hCut ▸ hCof ▸ hSmF⟩
          have hNonNil := anyRow_false_non_nil (smoothAlgNeed Y₀ (a.fields[fIdx]'hfIdx))
            rs (ys[fIdx]'(hfIdx.trans_eq hYsLen.symm)) hRowLen.symm hAnyRowFalse cIdx hcIdx hNeedTrue
          rw [hCellEq] at hNonNil
          rw [hfEq, hcEq] at hCellEq hNonNil
          cases hAccBool : NarrowGroupedStripAlgebraicTranscriptCm.accepted f c alg with
          | false =>
            rw [hAccBool] at hNonNil
            exact (hNonNil rfl).elim
          | true =>
            rw [hAccBool] at hCellEq
            have hAlgAcc := (BitPrivatePointInput.accept_test rh cg _ _ _).mp hAccBool
            have hCut : (NarrowGroupedStripAlgebraicTranscriptCm.job f c).cutoff =
                f.request.params.Y := rfl
            have hCof : (NarrowGroupedStripAlgebraicTranscriptCm.job f c).cofactor =
                BitPrivateInternalInput.norm f.request.F (f.request.job i).v := by
              change BitPrivateInternalInput.norm f.request.F (f.request.job c.ordinal).v = _
              rw [hcOrd]
            rw [hCut, hCof] at hAlgAcc
            have hRowMem : (ys[fIdx]'(hfIdx.trans_eq hYsLen.symm))[cIdx]'(hcIdx.trans_eq hRowLen.symm) ∈
                ys.flatten :=
              List.mem_flatten.mpr ⟨ys[fIdx]'(hfIdx.trans_eq hYsLen.symm),
                List.getElem_mem _, List.getElem_mem _⟩
            rw [hCellEq] at hRowMem
            simp only [reply, ite_true, hcOrd] at hRowMem
            exact ⟨c.rational, alg, hRatAcc, hAlgAcc, hRowMem⟩
        have hAlgBound := allFields_smooth_miss_mean rh grh rs a.fields
        have hMulLe : ((a.fields.length * rs.length : ℕ) : ℝ) ≤
            ((a.fields.length * cap : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left a.fields.length hRsLen
        exact hDom.trans (hAlgBound.trans (mul_le_mul_of_nonneg_right hMulLe (loss_nonneg N)))
    rw [Reader.mean_add, Reader.mean_const] at hReachLe
    have hRawCast : (fuel R.s : ℝ) ≤ (rawRoom : ℝ) := by exact_mod_cast hRaw
    have hCenCast : (fuel R.s : ℝ) * NarrowExactOrdinaryMissCm.loss N ≤
        (rawRoom : ℝ) * NarrowExactOrdinaryMissCm.loss N :=
      mul_le_mul_of_nonneg_right hRawCast (loss_nonneg N)
    have hTot := hReachLe.trans (add_le_add (hCenMean.trans hCenCast) le_rfl)
    have hCast : ((rawRoom + a.fields.length * cap : ℕ) : ℝ) *
          NarrowExactOrdinaryMissCm.loss N =
        (rawRoom : ℝ) * NarrowExactOrdinaryMissCm.loss N +
          ((a.fields.length * cap : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss N := by
      push_cast; ring
    rw [hCast]
    exact hTot
  · have hZero : (fun ys : List (List T) =>
        indicator (¬ OneGroupSmoothComplete Y₀ a bulk ys)) = fun _ => 0 := by
      funext ys
      have hV : OneGroupSmoothComplete Y₀ a bulk ys :=
        fun h => (hUnclip h).elim
      simp [indicator, hV]
    rw [hZero, Reader.mean_const]
    exact mul_nonneg (Nat.cast_nonneg _) (loss_nonneg N)

/-- Ordered-group smooth-report completeness predicate on `out : List Cell` produced by
`NarrowOrderedGroupReaderCm.reader rh cg bulk plans`. -/
def OrderedGroupsSmoothComplete
    {N : ℕ} {entry : T} {cap L C rawRoom : ℕ}
    (Y₀ : ℕ) (bulk : Bool) :
    List (@Plan N entry cap L C rawRoom) → List Cell → Prop
  | [], out => out = []
  | a :: rest, out =>
      ∃ (head : List (List T)) (tailOut : List Cell),
        OneGroupSmoothComplete Y₀ a.ready bulk head ∧
        OrderedGroupsSmoothComplete Y₀ bulk rest tailOut ∧
        out = tailOut ++ NarrowCensusFieldsCm.archives head

/-- Ticket upper bound for `NarrowOrderedGroupReaderCm.reader rh cg bulk plans`:
`plans.length * rawRoom + (joined (plans.map Plan.group)).length * cap`. -/
def groupReportTickets {N : ℕ} {entry : T} {cap L C rawRoom : ℕ}
    (plans : List (@Plan N entry cap L C rawRoom)) : ℕ :=
  plans.length * rawRoom + (joined (plans.map Plan.group)).length * cap

/-- Ordered-group smooth-miss expectation bound on `NarrowOrderedGroupReaderCm.reader`:
`≤ (groupReportTickets plans : ℝ) * NarrowExactOrdinaryMissCm.loss N`! -/
theorem orderedGroups_smooth_miss_mean (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH)
    {N : ℕ} {entry : T} {cap L C rawRoom : ℕ}
    (bulk : Bool) (plans : List (@Plan N entry cap L C rawRoom)) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    let Y₀ := globalRecognitionCutoff rh grh
    (NarrowOrderedGroupReaderCm.reader rh cg bulk plans).mean
      (fun out => indicator (¬ OrderedGroupsSmoothComplete Y₀ bulk plans out)) ≤
      (groupReportTickets plans : ℝ) * NarrowExactOrdinaryMissCm.loss N := by
  intro cg Y₀
  induction plans with
  | nil =>
    simp [NarrowOrderedGroupReaderCm.reader, OrderedGroupsSmoothComplete,
      groupReportTickets, joined, indicator, Reader.mean]
  | cons a rest ih =>
    simp only [NarrowOrderedGroupReaderCm.reader, Reader.mean_bind]
    have hFuelRaw : fuel a.group.head.request.s ≤ rawRoom :=
      (min_le_right _ _).trans a.raw
    have hHead := oneGroup_smooth_miss_mean rh grh a.ready bulk hFuelRaw
    have hFieldsEq : a.ready.fields.length = a.group.jobs.length := by
      have h1 : (a.ready.fields.map Field.template).length = a.group.raw.length :=
        congrArg List.length a.ready.templates
      simpa only [List.length_map, NarrowAddressRunsCm.Group.raw] using h1
    have hPerHead (head : List (List T)) :
        (mapped (NarrowOrderedGroupReaderCm.reader rh cg bulk rest)
          (fun out => out ++ NarrowCensusFieldsCm.archives head)).mean
          (fun out => indicator (¬ OrderedGroupsSmoothComplete Y₀ bulk (a :: rest) out)) ≤
        indicator (¬ OneGroupSmoothComplete Y₀ a.ready bulk head) +
          (groupReportTickets rest : ℝ) * NarrowExactOrdinaryMissCm.loss N := by
      rw [map_mean]
      have hMono := PrintedDovetailRound.mean_mono
        (NarrowOrderedGroupReaderCm.reader rh cg bulk rest)
        (fun tailOut => by
          have hImp : (¬ OrderedGroupsSmoothComplete Y₀ bulk (a :: rest)
              (tailOut ++ NarrowCensusFieldsCm.archives head)) →
              (¬ OneGroupSmoothComplete Y₀ a.ready bulk head ∨
               ¬ OrderedGroupsSmoothComplete Y₀ bulk rest tailOut) := by
            intro hNot
            by_cases h1 : OneGroupSmoothComplete Y₀ a.ready bulk head
            · right; intro h2; exact hNot ⟨head, tailOut, h1, h2, rfl⟩
            · exact Or.inl h1
          exact (indicator_imp_le hImp).trans (indicator_or_le _ _))
      rw [Reader.mean_add, Reader.mean_const] at hMono
      exact hMono.trans (add_le_add le_rfl ih)
    have hBound := PrintedDovetailRound.mean_mono
      (NarrowOneGroupReaderCm.reader a.ready rh cg bulk) hPerHead
    rw [Reader.mean_add, Reader.mean_const] at hBound
    have hTot := hBound.trans (add_le_add hHead le_rfl)
    have hTktEq : rawRoom + a.ready.fields.length * cap + groupReportTickets rest =
        groupReportTickets (a :: rest) := by
      unfold groupReportTickets
      rw [hFieldsEq]
      simp only [List.map_cons, List.length_cons, joined, List.flatMap_cons,
        List.length_append, Nat.succ_mul, Nat.add_mul]
      omega
    have hTktCast : ((rawRoom + a.ready.fields.length * cap : ℕ) : ℝ) *
          NarrowExactOrdinaryMissCm.loss N +
        (groupReportTickets rest : ℝ) * NarrowExactOrdinaryMissCm.loss N =
        (groupReportTickets (a :: rest) : ℝ) * NarrowExactOrdinaryMissCm.loss N := by
      rw [← hTktEq]
      push_cast
      ring
    linarith only [hTot, hTktCast]

/-! ### Section 2. Concrete Single-Band Shell Reader (`SingleBandPlanSpec`,
`singleBandShellReader`, `BandSmoothComplete`) & Exact Per-Band Bounds -/

/-- Sequential coin reader running `NarrowOrderedGroupReaderCm.reader rh cg false` across each
demanded source window's plan list in chronological order (matching `NarrowShellWindowQueueCm.Trace`). -/
def sourceWindowsReader (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {N : ℕ} {entry : T} {cap L C rawRoom : ℕ} :
    List (List (@Plan N entry cap L C rawRoom)) → Reader (List (List Cell))
  | [] => .done []
  | ps :: rest =>
      (NarrowOrderedGroupReaderCm.reader rh cg false ps).bind fun head =>
        (sourceWindowsReader rh cg rest).bind fun later =>
          .done (head :: later)

/-- Multi-window smooth completeness predicate for `sourceWindowsReader`. -/
def SourceWindowsSmoothComplete
    {N : ℕ} {entry : T} {cap L C rawRoom : ℕ} (Y₀ : ℕ) :
    List (List (@Plan N entry cap L C rawRoom)) → List (List Cell) → Prop
  | [], outs => outs = []
  | ps :: rest, outs =>
      ∃ (hd : List Cell) (tl : List (List Cell)),
        OrderedGroupsSmoothComplete Y₀ false ps hd ∧
        SourceWindowsSmoothComplete Y₀ rest tl ∧
        outs = hd :: tl

/-- Sum of `groupReportTickets` across all source windows in one band. -/
def sourceWindowsTickets {N : ℕ} {entry : T} {cap L C rawRoom : ℕ}
    (srcPlans : List (List (@Plan N entry cap L C rawRoom))) : ℕ :=
  (srcPlans.map groupReportTickets).sum

/-- Sum of `NarrowOrderedGroupDepthCm.allowance` across all source windows in one band. -/
def sourceWindowsAllowance {N : ℕ} {entry : T} {cap L C rawRoom : ℕ}
    (srcPlans : List (List (@Plan N entry cap L C rawRoom))) : ℕ :=
  (srcPlans.map fun ps =>
    allowance entry false N L C cap rawRoom ps.length
      (joined (ps.map Plan.group)).length).sum

theorem sourceWindowsReader_depth_le (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {N : ℕ} {entry : T} {cap L C rawRoom : ℕ}
    (srcPlans : List (List (@Plan N entry cap L C rawRoom))) :
    (sourceWindowsReader rh cg srcPlans).depth ≤ sourceWindowsAllowance srcPlans := by
  induction srcPlans with
  | nil => simp [sourceWindowsReader, sourceWindowsAllowance, Reader.depth]
  | cons ps rest ih =>
    unfold sourceWindowsReader sourceWindowsAllowance
    simp only [List.map_cons, List.sum_cons]
    have h1 := NarrowOrderedGroupDepthCm.depth_bound (rh := rh) (grh := cg) (bulk := false) ps
    have hBind := Wave3GConcretePhaseChronologyCm.reader_depth_bind
      (NarrowOrderedGroupReaderCm.reader rh cg false ps)
      (fun head => (sourceWindowsReader rh cg rest).bind fun later => .done (head :: later))
      (sourceWindowsAllowance rest)
      (fun head => by
        rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
        exact ih)
    unfold sourceWindowsAllowance at hBind
    omega

theorem sourceWindows_smooth_miss_mean (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH)
    {N : ℕ} {entry : T} {cap L C rawRoom : ℕ}
    (srcPlans : List (List (@Plan N entry cap L C rawRoom))) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    let Y₀ := globalRecognitionCutoff rh grh
    (sourceWindowsReader rh cg srcPlans).mean
      (fun outs => indicator (¬ SourceWindowsSmoothComplete Y₀ srcPlans outs)) ≤
      (sourceWindowsTickets srcPlans : ℝ) * NarrowExactOrdinaryMissCm.loss N := by
  intro cg Y₀
  induction srcPlans with
  | nil =>
    simp [sourceWindowsReader, SourceWindowsSmoothComplete, sourceWindowsTickets,
      indicator, Reader.mean]
  | cons ps rest ih =>
    unfold sourceWindowsReader
    rw [Reader.mean_bind]
    have hHead := orderedGroups_smooth_miss_mean rh grh false ps
    have hPerHead (hd : List Cell) :
        ((sourceWindowsReader rh cg rest).bind fun later => .done (hd :: later)).mean
          (fun outs => indicator (¬ SourceWindowsSmoothComplete Y₀ (ps :: rest) outs)) ≤
        indicator (¬ OrderedGroupsSmoothComplete Y₀ false ps hd) +
          (sourceWindowsTickets rest : ℝ) * NarrowExactOrdinaryMissCm.loss N := by
      rw [Reader.mean_bind]
      have hPt : ∀ tl : List (List Cell),
          (Reader.done (hd :: tl)).mean
            (fun outs => indicator (¬ SourceWindowsSmoothComplete Y₀ (ps :: rest) outs)) ≤
          indicator (¬ OrderedGroupsSmoothComplete Y₀ false ps hd) +
            indicator (¬ SourceWindowsSmoothComplete Y₀ rest tl) := by
        intro tl
        change indicator (¬ SourceWindowsSmoothComplete Y₀ (ps :: rest) (hd :: tl)) ≤ _
        have hImp : (¬ SourceWindowsSmoothComplete Y₀ (ps :: rest) (hd :: tl)) →
            (¬ OrderedGroupsSmoothComplete Y₀ false ps hd ∨
             ¬ SourceWindowsSmoothComplete Y₀ rest tl) := by
          intro hNot
          by_cases h1 : OrderedGroupsSmoothComplete Y₀ false ps hd
          · right; intro h2; exact hNot ⟨hd, tl, h1, h2, rfl⟩
          · exact Or.inl h1
        exact (indicator_imp_le hImp).trans (indicator_or_le _ _)
      have hMono := PrintedDovetailRound.mean_mono
        (sourceWindowsReader rh cg rest) hPt
      rw [Reader.mean_add, Reader.mean_const] at hMono
      exact hMono.trans (add_le_add le_rfl ih)
    have hBound := PrintedDovetailRound.mean_mono
      (NarrowOrderedGroupReaderCm.reader rh cg false ps) hPerHead
    rw [Reader.mean_add, Reader.mean_const] at hBound
    have hTot := hBound.trans (add_le_add hHead le_rfl)
    unfold sourceWindowsTickets at hTot ⊢
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    exact hTot

/-- Complete physical single-band plan & deterministic post-shell decoder specification. -/
structure SingleBandPlanSpec (N : ℕ) where
  Lsrc : ℕ
  Csrc : ℕ
  rawSrc : ℕ
  srcPlans : List (List (@Plan N CompactSourceTemplateCm.entry
    (scheduledCap N .source) Lsrc Csrc rawSrc))
  Lev : ℕ
  Cev : ℕ
  rawEv : ℕ
  evenPlans : List (@Plan N CompactSourceTemplateCm.entry
    (scheduledCap N .evenBulk) Lev Cev rawEv)
  Lod : ℕ
  Cod : ℕ
  rawOd : ℕ
  oddPlans : List (@Plan N CompactSourceTemplateCm.entry
    (scheduledCap N .oddBulk) Lod Cod rawOd)
  assemble : List (List Cell) → List Cell → List Cell → BandReadOut

/-- Total report-ticket count across all source windows + `.evenBulk` + `.oddBulk` in `spec`. -/
def SingleBandPlanSpec.totalTickets {N : ℕ} (spec : SingleBandPlanSpec N) : ℕ :=
  sourceWindowsTickets spec.srcPlans +
    groupReportTickets spec.evenPlans +
    groupReportTickets spec.oddPlans

/-- Total coin-depth allowance across all source windows + `.evenBulk` + `.oddBulk` in `spec`. -/
def SingleBandPlanSpec.totalAllowance {N : ℕ} (spec : SingleBandPlanSpec N) : ℕ :=
  sourceWindowsAllowance spec.srcPlans +
    allowance CompactSourceTemplateCm.entry true N spec.Lev spec.Cev
      (scheduledCap N .evenBulk) spec.rawEv spec.evenPlans.length
      (joined (spec.evenPlans.map Plan.group)).length +
    allowance CompactSourceTemplateCm.entry true N spec.Lod spec.Cod
      (scheduledCap N .oddBulk) spec.rawOd spec.oddPlans.length
      (joined (spec.oddPlans.map Plan.group)).length

/-- Exact single-band coin reader running `sourceWindowsReader`, `.evenBulk`, and `.oddBulk` in
their physical `NarrowBandShellsCm.block` order (`cSrc ++ (cEv ++ cOd)`), then applying
`spec.assemble` deterministically! -/
def singleBandShellReader (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {N : ℕ} (spec : SingleBandPlanSpec N) : Reader BandReadOut :=
  (sourceWindowsReader rh cg spec.srcPlans).bind fun srcLists =>
    (NarrowOrderedGroupReaderCm.reader rh cg true spec.evenPlans).bind fun evCells =>
      (NarrowOrderedGroupReaderCm.reader rh cg true spec.oddPlans).bind fun odCells =>
        .done (spec.assemble srcLists evCells odCells)

/-- Exact coin-read decomposition for `singleBandShellReader`: unpacks directly into the 3 physical
passes (`sourceWindowsReader`, `.evenBulk`, `.oddBulk`) for `buildSingleBandProducerExec`! -/
theorem singleBandShellReader_read_iff (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {N : ℕ} (spec : SingleBandPlanSpec N) (word rem : List Bool) (out : BandReadOut) :
    (singleBandShellReader rh cg spec).read word = some (out, rem) ↔
      ∃ (srcLists : List (List Cell)) (mid1 : List Bool)
        (evCells : List Cell) (mid2 : List Bool)
        (odCells : List Cell),
        (sourceWindowsReader rh cg spec.srcPlans).read word = some (srcLists, mid1) ∧
        (NarrowOrderedGroupReaderCm.reader rh cg true spec.evenPlans).read mid1 =
          some (evCells, mid2) ∧
        (NarrowOrderedGroupReaderCm.reader rh cg true spec.oddPlans).read mid2 =
          some (odCells, rem) ∧
        spec.assemble srcLists evCells odCells = out := by
  unfold singleBandShellReader
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  constructor
  · rintro ⟨srcLists, mid1, h1, hRest1⟩
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRest1
    obtain ⟨evCells, mid2, h2, hRest2⟩ := hRest1
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRest2
    obtain ⟨odCells, rem', h3, hDone⟩ := hRest2
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hDone
    obtain ⟨hOut, rfl⟩ := hDone
    exact ⟨srcLists, mid1, evCells, mid2, odCells, h1, h2, h3, hOut⟩
  · rintro ⟨srcLists, mid1, evCells, mid2, odCells, h1, h2, h3, rfl⟩
    refine ⟨srcLists, mid1, h1, ?_⟩
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨evCells, mid2, h2, ?_⟩
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    exact ⟨odCells, rem, h3, rfl⟩

/-- Exact depth bound `(singleBandShellReader rh cg spec).depth ≤ spec.totalAllowance`. -/
theorem singleBandShellReader_depth_le (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {N : ℕ} (spec : SingleBandPlanSpec N) :
    (singleBandShellReader rh cg spec).depth ≤ spec.totalAllowance := by
  unfold singleBandShellReader SingleBandPlanSpec.totalAllowance
  have hSrc := sourceWindowsReader_depth_le rh cg spec.srcPlans
  have hEv := NarrowOrderedGroupDepthCm.depth_bound (rh := rh) (grh := cg) (bulk := true)
    spec.evenPlans
  have hOd := NarrowOrderedGroupDepthCm.depth_bound (rh := rh) (grh := cg) (bulk := true)
    spec.oddPlans
  let capEv := allowance CompactSourceTemplateCm.entry true N spec.Lev spec.Cev
    (scheduledCap N .evenBulk) spec.rawEv spec.evenPlans.length
    (joined (spec.evenPlans.map Plan.group)).length
  let capOd := allowance CompactSourceTemplateCm.entry true N spec.Lod spec.Cod
    (scheduledCap N .oddBulk) spec.rawOd spec.oddPlans.length
    (joined (spec.oddPlans.map Plan.group)).length
  have h1 := Wave3GConcretePhaseChronologyCm.reader_depth_bind
    (sourceWindowsReader rh cg spec.srcPlans)
    (fun srcLists =>
      (NarrowOrderedGroupReaderCm.reader rh cg true spec.evenPlans).bind fun evCells =>
        (NarrowOrderedGroupReaderCm.reader rh cg true spec.oddPlans).bind fun odCells =>
          .done (spec.assemble srcLists evCells odCells))
    (capEv + capOd)
    (fun srcLists => by
      have h2 := Wave3GConcretePhaseChronologyCm.reader_depth_bind
        (NarrowOrderedGroupReaderCm.reader rh cg true spec.evenPlans)
        (fun evCells =>
          (NarrowOrderedGroupReaderCm.reader rh cg true spec.oddPlans).bind fun odCells =>
            .done (spec.assemble srcLists evCells odCells))
        capOd
        (fun evCells => by
          rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
          exact hOd)
      dsimp only [capEv, capOd] at h2 ⊢
      omega)
  dsimp only [capEv, capOd] at h1
  omega

/-- Exact identity between `NarrowOddTargetCommitQueueCm.missed (readable slots)` and
`LaterBandTargetLatchCm.missed (slots.map Option.isSome)` for every `slots`! -/
theorem commitQueue_missed_eq_latch_missed :
    ∀ (slots : List (Option Certificate)),
      NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable slots) =
        missed (slots.map Option.isSome)
  | [] => rfl
  | none :: rest => rfl
  | some c :: rest => by
    change (!NarrowOddTargetCommitQueueCm.retained (NarrowOddTargetRowsCm.raw (some c)) ||
        NarrowOddTargetCommitQueueCm.missed (NarrowOddHistoryEvidenceCm.readable rest)) =
      (!true || missed (rest.map Option.isSome))
    rw [commitQueue_missed_eq_latch_missed rest]
    rfl

/-- Combined smooth-report completeness across all three physical passes of one band. -/
def BandSmoothComplete
    {N : ℕ} (Y₀ : ℕ) (spec : SingleBandPlanSpec N)
    (srcLists : List (List Cell)) (evCells odCells : List Cell) : Prop :=
  SourceWindowsSmoothComplete Y₀ spec.srcPlans srcLists ∧
  OrderedGroupsSmoothComplete Y₀ true spec.evenPlans evCells ∧
  OrderedGroupsSmoothComplete Y₀ true spec.oddPlans odCells

/-- Single-band `reportGap` / target-miss expectation bound: whenever `BandSmoothComplete`
on the 3 reader supports implies
`LaterBandTargetLatchCm.missed (spec.assemble srcLists evCells odCells).bandReport = false`,
`(bandMissReaderOfBandReadOut (singleBandShellReader rh cg spec)).mean (indicator (· = true))`
`≤ (spec.totalTickets : ℝ) * NarrowExactOrdinaryMissCm.loss N`! -/
theorem singleBandShellReader_miss_mean_le (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH)
    {N : ℕ} (spec : SingleBandPlanSpec N)
    (hSound :
      let cg := Link1AcceptedClosure.production_character_grh grh
      let Y₀ := globalRecognitionCutoff rh grh
      ∀ srcLists evCells odCells,
        (∃ c1, (sourceWindowsReader rh cg spec.srcPlans).read c1 = some (srcLists, [])) →
        (∃ c2, (NarrowOrderedGroupReaderCm.reader rh cg true spec.evenPlans).read c2 =
          some (evCells, [])) →
        (∃ c3, (NarrowOrderedGroupReaderCm.reader rh cg true spec.oddPlans).read c3 =
          some (odCells, [])) →
        BandSmoothComplete Y₀ spec srcLists evCells odCells →
        missed (spec.assemble srcLists evCells odCells).bandReport = false) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    (bandMissReaderOfBandReadOut (singleBandShellReader rh cg spec)).mean
      (fun b => indicator (b = true)) ≤
      (spec.totalTickets : ℝ) * NarrowExactOrdinaryMissCm.loss N := by
  intro cg
  let Y₀ := globalRecognitionCutoff rh grh
  unfold bandMissReaderOfBandReadOut singleBandShellReader
  simp only [Reader.mean_bind, Reader.mean]
  have hSrcMean := sourceWindows_smooth_miss_mean rh grh spec.srcPlans
  have hEvMean := orderedGroups_smooth_miss_mean rh grh true spec.evenPlans
  have hOdMean := orderedGroups_smooth_miss_mean rh grh true spec.oddPlans
  have hPerSrc (srcLists : List (List Cell))
      (hSup1 : ∃ c1, (sourceWindowsReader rh cg spec.srcPlans).read c1 = some (srcLists, [])) :
      (NarrowOrderedGroupReaderCm.reader rh cg true spec.evenPlans).mean
        (fun evCells =>
          (NarrowOrderedGroupReaderCm.reader rh cg true spec.oddPlans).mean
            (fun odCells =>
              indicator (missed (spec.assemble srcLists evCells odCells).bandReport = true))) ≤
      indicator (¬ SourceWindowsSmoothComplete Y₀ spec.srcPlans srcLists) +
        ((groupReportTickets spec.evenPlans : ℝ) * NarrowExactOrdinaryMissCm.loss N +
         (groupReportTickets spec.oddPlans : ℝ) * NarrowExactOrdinaryMissCm.loss N) := by
    have hPerEv (evCells : List Cell)
        (hSup2 : ∃ c2, (NarrowOrderedGroupReaderCm.reader rh cg true spec.evenPlans).read c2 =
          some (evCells, [])) :
        (NarrowOrderedGroupReaderCm.reader rh cg true spec.oddPlans).mean
          (fun odCells =>
            indicator (missed (spec.assemble srcLists evCells odCells).bandReport = true)) ≤
        (indicator (¬ SourceWindowsSmoothComplete Y₀ spec.srcPlans srcLists) +
         indicator (¬ OrderedGroupsSmoothComplete Y₀ true spec.evenPlans evCells)) +
          (groupReportTickets spec.oddPlans : ℝ) * NarrowExactOrdinaryMissCm.loss N := by
      have hMonoOd := reader_mean_mono_support
        (NarrowOrderedGroupReaderCm.reader rh cg true spec.oddPlans)
        (fun odCells =>
          indicator (missed (spec.assemble srcLists evCells odCells).bandReport = true))
        (fun odCells =>
          (indicator (¬ SourceWindowsSmoothComplete Y₀ spec.srcPlans srcLists) +
           indicator (¬ OrderedGroupsSmoothComplete Y₀ true spec.evenPlans evCells)) +
          indicator (¬ OrderedGroupsSmoothComplete Y₀ true spec.oddPlans odCells))
        (fun odCells hSup3 => by
          have hImp : (missed (spec.assemble srcLists evCells odCells).bandReport = true) →
              ((¬ SourceWindowsSmoothComplete Y₀ spec.srcPlans srcLists ∨
                ¬ OrderedGroupsSmoothComplete Y₀ true spec.evenPlans evCells) ∨
               ¬ OrderedGroupsSmoothComplete Y₀ true spec.oddPlans odCells) := by
            intro hMissTrue
            by_cases h1 : SourceWindowsSmoothComplete Y₀ spec.srcPlans srcLists
            · by_cases h2 : OrderedGroupsSmoothComplete Y₀ true spec.evenPlans evCells
              · by_cases h3 : OrderedGroupsSmoothComplete Y₀ true spec.oddPlans odCells
                · have hFalse := hSound srcLists evCells odCells hSup1 hSup2 hSup3 ⟨h1, h2, h3⟩
                  rw [hFalse] at hMissTrue; cases hMissTrue
                · exact Or.inr h3
              · exact Or.inl (Or.inr h2)
            · exact Or.inl (Or.inl h1)
          exact (indicator_imp_le hImp).trans
            ((indicator_or_le _ _).trans
              (add_le_add (indicator_or_le _ _) le_rfl)))
      rw [Reader.mean_add, Reader.mean_const] at hMonoOd
      exact hMonoOd.trans (add_le_add le_rfl hOdMean)
    have hMonoEv := reader_mean_mono_support
      (NarrowOrderedGroupReaderCm.reader rh cg true spec.evenPlans)
      (fun evCells =>
        (NarrowOrderedGroupReaderCm.reader rh cg true spec.oddPlans).mean
          (fun odCells =>
            indicator (missed (spec.assemble srcLists evCells odCells).bandReport = true)))
      (fun evCells =>
        (indicator (¬ SourceWindowsSmoothComplete Y₀ spec.srcPlans srcLists) +
         indicator (¬ OrderedGroupsSmoothComplete Y₀ true spec.evenPlans evCells)) +
          (groupReportTickets spec.oddPlans : ℝ) * NarrowExactOrdinaryMissCm.loss N)
      hPerEv
    rw [Reader.mean_add, Reader.mean_const, Reader.mean_add, Reader.mean_const] at hMonoEv
    have h1 := hMonoEv.trans (add_le_add (add_le_add le_rfl hEvMean) le_rfl)
    linarith only [h1]
  have hMonoSrc := reader_mean_mono_support
    (sourceWindowsReader rh cg spec.srcPlans)
    (fun srcLists =>
      (NarrowOrderedGroupReaderCm.reader rh cg true spec.evenPlans).mean
        (fun evCells =>
          (NarrowOrderedGroupReaderCm.reader rh cg true spec.oddPlans).mean
            (fun odCells =>
              indicator (missed (spec.assemble srcLists evCells odCells).bandReport = true))))
    (fun srcLists =>
      indicator (¬ SourceWindowsSmoothComplete Y₀ spec.srcPlans srcLists) +
        ((groupReportTickets spec.evenPlans : ℝ) * NarrowExactOrdinaryMissCm.loss N +
         (groupReportTickets spec.oddPlans : ℝ) * NarrowExactOrdinaryMissCm.loss N))
    hPerSrc
  rw [Reader.mean_add, Reader.mean_const] at hMonoSrc
  have hTot := hMonoSrc.trans (add_le_add hSrcMean le_rfl)
  unfold SingleBandPlanSpec.totalTickets
  push_cast
  linarith only [hTot]

/-! ### Section 3. Guarded Concrete Per-Band Reader (`concreteBandReaderOfSpec`,
`concreteRawRsN`), Elementary Super-Exponential Decay, & Room Eventual Bounds -/

/-- Default deterministic non-missing `BandReadOut` returned outside the clean post-Wide state. -/
def dfltBandReadOut : BandReadOut := ⟨[], [], [], []⟩

/-- Combined per-band coin-depth cap fitting BOTH `narrowBandBudget column fresh N`
(for `not_concreteAuxBadFull_unpack`) AND `narrowSummaryCap column fresh N / (m + 1)`
(for `hNarRead_of_phys` / `guardedNarrowSummaryReader`)! -/
def concreteBandDepthCap (column : Parameters) (fresh N : ℕ) [NeZero N] : ℕ :=
  min (narrowBandBudget column fresh N)
    (narrowSummaryCap column fresh N / (column.descending.length + 1))

theorem concreteBandDepthCap_le_bandBudget (column : Parameters) (fresh N : ℕ) [NeZero N] :
    concreteBandDepthCap column fresh N ≤ narrowBandBudget column fresh N :=
  min_le_left _ _

theorem concreteBandDepthCap_mul_le_summaryCap (column : Parameters) (fresh N : ℕ) [NeZero N] :
    column.descending.length * concreteBandDepthCap column fresh N ≤
      narrowSummaryCap column fresh N := by
  have h1 : concreteBandDepthCap column fresh N ≤
      narrowSummaryCap column fresh N / (column.descending.length + 1) :=
    min_le_right _ _
  calc column.descending.length * concreteBandDepthCap column fresh N
      ≤ (column.descending.length + 1) * concreteBandDepthCap column fresh N :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ ≤ (column.descending.length + 1) *
          (narrowSummaryCap column fresh N / (column.descending.length + 1)) :=
        Nat.mul_le_mul_left _ h1
    _ ≤ narrowSummaryCap column fresh N := Nat.mul_div_le _ _

/-- Elementary inequality `(s : ℝ) ≤ (2 : ℝ) ^ s` for all `s : ℕ`. -/
private theorem nat_cast_le_two_pow : ∀ s : ℕ, (s : ℝ) ≤ (2 : ℝ) ^ s
  | 0 => by norm_num
  | s + 1 => by
    have ih := nat_cast_le_two_pow s
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih, h1]

/-- Elementary super-exponential decay bound: as soon as `3 ≤ N.size` and
`40 * (column.descending.length + 1) ≤ N.size`,
`((2 ^ (64 * N.size) : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss N ≤ narrowBandThreshold40 column`! -/
theorem loss_times_2pow64_le_threshold (column : Parameters) (N : ℕ)
    (h3 : 3 ≤ N.size)
    (hLarge : 40 * (column.descending.length + 1) ≤ N.size) :
    ((2 ^ (64 * N.size) : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss N ≤
      narrowBandThreshold40 column := by
  let s := N.size
  have hsPos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have h128 : (128 * s : ℕ) = 64 * s + 64 * s := by omega
  have hProd : ((2 ^ (64 * s) : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss N =
      (6 * (s : ℝ)) / (2 : ℝ) ^ (64 * s) := by
    unfold NarrowExactOrdinaryMissCm.loss
    dsimp only [s]
    push_cast
    rw [show 128 * N.size = 64 * N.size + 64 * N.size by omega, pow_add]
    have hne : (2 : ℝ) ^ (64 * N.size) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hne]
  rw [hProd]
  have hs2 : (s : ℝ) ≤ (2 : ℝ) ^ s := nat_cast_le_two_pow s
  have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ s := by
    have hp : (2 : ℕ) ^ 3 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) h3
    exact_mod_cast hp
  have hPowGe : (2 : ℝ) ^ (s + s + s) ≤ (2 : ℝ) ^ (64 * s) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hNumDen : (6 * (s : ℝ)) * (s : ℝ) ≤ (2 : ℝ) ^ (64 * s) := by
    have hStep1 : (6 * (s : ℝ)) * (s : ℝ) ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ s * (2 : ℝ) ^ s := by
      have h6s : 6 * (s : ℝ) ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ s := by
        nlinarith only [hs2, h8]
      exact mul_le_mul h6s hs2 hsPos.le (by positivity)
    rw [← pow_add, ← pow_add] at hStep1
    exact hStep1.trans hPowGe
  have hInvS : (6 * (s : ℝ)) / (2 : ℝ) ^ (64 * s) ≤ 1 / (s : ℝ) := by
    have hPowPos : (0 : ℝ) < (2 : ℝ) ^ (64 * s) := pow_pos (by norm_num) _
    rw [div_le_div_iff₀ hPowPos hsPos, one_mul]
    exact hNumDen
  have hThresh : 1 / (s : ℝ) ≤ narrowBandThreshold40 column := by
    unfold narrowBandThreshold40
    have hDenPos : (0 : ℝ) < 40 * ((column.descending.length : ℝ) + 1) := by positivity
    have hCast : 40 * ((column.descending.length : ℝ) + 1) ≤ (s : ℝ) := by
      exact_mod_cast hLarge
    exact one_div_le_one_div_of_le hDenPos hCast
  exact hInvS.trans hThresh

theorem loss_times_2pow64_le_threshold_eventual (column : Parameters) :
    ∀ᶠ N : ℕ in atTop,
      ((2 ^ (64 * N.size) : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss N ≤
        narrowBandThreshold40 column := by
  filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop
      (max 3 (40 * (column.descending.length + 1)))] with N hSz
  exact loss_times_2pow64_le_threshold column N
    ((le_max_left _ _).trans hSz) ((le_max_right _ _).trans hSz)

/-- Clean-state & ticket/allowance-guarded concrete `Reader BandReadOut`:
runs `singleBandShellReader rh cg spec` whenever:
1. `¬ rawBadGroupedCleanShell rh grh room (u * v) nOut.1.1.1.1.2` holds (providing
   `StepPrimeCleanHit` for every rough prime in band `i`!),
2. `rawSpecOf pOut nOut i = some spec`,
3. `spec.totalTickets ≤ 2 ^ (64 * (u * v).size)`,
4. `spec.totalAllowance ≤ concreteBandDepthCap column fresh (u * v)`, and
5. `BandSmoothComplete` implies `missed (spec.assemble ...).bandReport = false`;
and returns `.done dfltBandReadOut` (`missed [] = false`, `depth = 0`) otherwise! -/
def concreteBandReaderOfSpec
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [NeZero (u * v)]
    (column : Parameters) (fresh : ℕ)
    (rawSpecOf :
      CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
        NarrowTailOut u v → Fin column.descending.length →
        Option (SingleBandPlanSpec (u * v)))
    (pOut : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (nOut : NarrowTailOut u v)
    (i : Fin column.descending.length) : Reader BandReadOut :=
  let cg := Link1AcceptedClosure.production_character_grh grh
  let Y₀ := globalRecognitionCutoff rh grh
  let gs := nOut.1.1.1.1.2
  match rawSpecOf pOut nOut i with
  | none => .done dfltBandReadOut
  | some spec =>
      if ¬ rawBadGroupedCleanShell rh grh room (u * v) gs ∧
         spec.totalTickets ≤ 2 ^ (64 * (u * v).size) ∧
         spec.totalAllowance ≤ concreteBandDepthCap column fresh (u * v) ∧
         (∀ srcLists evCells odCells,
            (∃ c1, (sourceWindowsReader rh cg spec.srcPlans).read c1 = some (srcLists, [])) →
            (∃ c2, (NarrowOrderedGroupReaderCm.reader rh cg true spec.evenPlans).read c2 =
              some (evCells, [])) →
            (∃ c3, (NarrowOrderedGroupReaderCm.reader rh cg true spec.oddPlans).read c3 =
              some (odCells, [])) →
            BandSmoothComplete Y₀ spec srcLists evCells odCells →
            missed (spec.assemble srcLists evCells odCells).bandReport = false)
      then singleBandShellReader rh cg spec
      else .done dfltBandReadOut

/-- Concrete per-band boolean `reportGap` / target-miss reader `concreteRawRsN` matching
`PhysReadersConfig.bandReaders` and `Stage34RawReaders.rawRsN` (`bandMissReaderOfBandReadOut`)! -/
def concreteRawRsN
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (fresh : ℕ)
    (rawSpecOf :
      CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
        NarrowTailOut u v → Fin column.descending.length →
        Option (SingleBandPlanSpec (u * v)))
    (_y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
      NarrowTailOut u v)
    (i : Fin column.descending.length) : Reader Bool :=
  bandMissReaderOfBandReadOut
    (concreteBandReaderOfSpec rh grh room column fresh rawSpecOf aN.1 aN.2 i)

/-- Unconditional depth bound for `concreteBandReaderOfSpec`:
`≤ concreteBandDepthCap column fresh (u * v)` (fitting BOTH `narrowBandBudget` and
`narrowSummaryCap`) for EVERY `(pOut, nOut, i)`! -/
theorem concreteBandReaderOfSpec_depth_le
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [NeZero (u * v)]
    (column : Parameters) (fresh : ℕ)
    (rawSpecOf :
      CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
        NarrowTailOut u v → Fin column.descending.length →
        Option (SingleBandPlanSpec (u * v)))
    (pOut : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (nOut : NarrowTailOut u v)
    (i : Fin column.descending.length) :
    (concreteBandReaderOfSpec rh grh room column fresh rawSpecOf pOut nOut i).depth ≤
      concreteBandDepthCap column fresh (u * v) := by
  unfold concreteBandReaderOfSpec
  dsimp only
  cases rawSpecOf pOut nOut i with
  | none => simp [Reader.depth]
  | some spec =>
    dsimp only
    split_ifs with hClean
    · exact (singleBandShellReader_depth_le rh
        (Link1AcceptedClosure.production_character_grh grh) spec).trans hClean.2.2.1
    · simp [Reader.depth]

/-- Unconditional `hBandDepth` for `concreteRawRsN`:
`(concreteRawRsN ... y aN i).depth ≤ narrowBandBudget column fresh (u * v)` for ALL `y, aN, i`! -/
theorem concreteRawRsN_depth_le
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (fresh : ℕ)
    (rawSpecOf :
      CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
        NarrowTailOut u v → Fin column.descending.length →
        Option (SingleBandPlanSpec (u * v)))
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
      NarrowTailOut u v)
    (i : Fin column.descending.length) :
    (concreteRawRsN rh grh room column privateRates fresh rawSpecOf y aN i).depth ≤
      narrowBandBudget column fresh (u * v) := by
  unfold concreteRawRsN
  rw [bandMissReaderOfBandReadOut_depth]
  exact (concreteBandReaderOfSpec_depth_le rh grh room column fresh rawSpecOf aN.1 aN.2 i).trans
    (concreteBandDepthCap_le_bandBudget column fresh (u * v))

/-- Pointwise `hBandMean` for `concreteRawRsN` whenever `3 ≤ (u * v).size` and
`40 * (column.descending.length + 1) ≤ (u * v).size`! -/
theorem concreteRawRsN_mean_le
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (fresh : ℕ)
    (rawSpecOf :
      CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
        NarrowTailOut u v → Fin column.descending.length →
        Option (SingleBandPlanSpec (u * v)))
    (h3 : 3 ≤ (u * v).size)
    (hLarge : 40 * (column.descending.length + 1) ≤ (u * v).size)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
      NarrowTailOut u v)
    (i : Fin column.descending.length) :
    (concreteRawRsN rh grh room column privateRates fresh rawSpecOf y aN i).mean
      (fun b => indicator (b = true)) ≤
      narrowBandThreshold40 column := by
  unfold concreteRawRsN concreteBandReaderOfSpec
  dsimp only
  cases rawSpecOf aN.1 aN.2 i with
  | none =>
    simp only [bandMissReaderOfBandReadOut, dfltBandReadOut, missed, Reader.mean_bind,
      Reader.mean, Bool.false_eq_true, indicator, ite_false]
    exact narrowBandThreshold40_nonneg column
  | some spec =>
    dsimp only
    split_ifs with hClean
    · have h1 := singleBandShellReader_miss_mean_le rh grh spec hClean.2.2.2
      have hTkt : (spec.totalTickets : ℝ) ≤ ((2 ^ (64 * (u * v).size) : ℕ) : ℝ) := by
        exact_mod_cast hClean.2.1
      have h2 := h1.trans (mul_le_mul_of_nonneg_right hTkt (loss_nonneg (u * v)))
      exact h2.trans (loss_times_2pow64_le_threshold column (u * v) h3 hLarge)
    · simp only [bandMissReaderOfBandReadOut, dfltBandReadOut, missed, Reader.mean_bind,
        Reader.mean, Bool.false_eq_true, indicator, ite_false]
      exact narrowBandThreshold40_nonneg column

/-- Eventual `hBandMean` theorem across ALL `N`, ALL factorizations `u * v = N`, ALL `rawSpecOf`,
ALL `fresh`, ALL `y`, ALL `aN`, and ALL `i : Fin column.descending.length`! -/
theorem concreteRawRsN_mean_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)],
        u * v = N →
        ∀ (fresh : ℕ)
          (rawSpecOf :
            CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
              NarrowTailOut u v → Fin column.descending.length →
              Option (SingleBandPlanSpec (u * v)))
          (y : Classes u v ×
            (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
          (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
            NarrowTailOut u v)
          (i : Fin column.descending.length),
          (concreteRawRsN rh grh room column privateRates fresh rawSpecOf y aN i).mean
            (fun b => indicator (b = true)) ≤
            narrowBandThreshold40 column := by
  filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop
      (max 3 (40 * (column.descending.length + 1)))] with N hSz
  intro u v _ _ _ hN fresh rawSpecOf y aN i
  subst hN
  exact concreteRawRsN_mean_le rh grh room column privateRates fresh rawSpecOf
    ((le_max_left _ _).trans hSz) ((le_max_right _ _).trans hSz) y aN i

/-- Clean-state unwrapping lemma: when `¬ rawBadGroupedCleanShell rh grh room (u * v) gs` holds
and `spec` satisfies the ticket/allowance/soundness conditions, `concreteBandReaderOfSpec` is
identically `singleBandShellReader rh cg spec`! -/
theorem concreteBandReaderOfSpec_eq_on_clean
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [NeZero (u * v)]
    (column : Parameters) (fresh : ℕ)
    (rawSpecOf :
      CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
        NarrowTailOut u v → Fin column.descending.length →
        Option (SingleBandPlanSpec (u * v)))
    (pOut : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (nOut : NarrowTailOut u v)
    (i : Fin column.descending.length)
    (spec : SingleBandPlanSpec (u * v))
    (hSpec : rawSpecOf pOut nOut i = some spec)
    (hCleanGs : ¬ rawBadGroupedCleanShell rh grh room (u * v) nOut.1.1.1.1.2)
    (hTickets : spec.totalTickets ≤ 2 ^ (64 * (u * v).size))
    (hAllow : spec.totalAllowance ≤ concreteBandDepthCap column fresh (u * v))
    (hSound :
      let cg := Link1AcceptedClosure.production_character_grh grh
      let Y₀ := globalRecognitionCutoff rh grh
      ∀ srcLists evCells odCells,
        (∃ c1, (sourceWindowsReader rh cg spec.srcPlans).read c1 = some (srcLists, [])) →
        (∃ c2, (NarrowOrderedGroupReaderCm.reader rh cg true spec.evenPlans).read c2 =
          some (evCells, [])) →
        (∃ c3, (NarrowOrderedGroupReaderCm.reader rh cg true spec.oddPlans).read c3 =
          some (odCells, [])) →
        BandSmoothComplete Y₀ spec srcLists evCells odCells →
        missed (spec.assemble srcLists evCells odCells).bandReport = false) :
    concreteBandReaderOfSpec rh grh room column fresh rawSpecOf pOut nOut i =
      singleBandShellReader rh (Link1AcceptedClosure.production_character_grh grh) spec := by
  unfold concreteBandReaderOfSpec
  dsimp only
  rw [hSpec]
  dsimp only
  exact ite_eq_left ⟨hCleanGs, hTickets, hAllow, hSound⟩

/-- Clean-state unwrapping lemma directly on `concreteRawRsN`. -/
theorem concreteRawRsN_eq_on_clean
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (fresh : ℕ)
    (rawSpecOf :
      CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
        NarrowTailOut u v → Fin column.descending.length →
        Option (SingleBandPlanSpec (u * v)))
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
      NarrowTailOut u v)
    (i : Fin column.descending.length)
    (spec : SingleBandPlanSpec (u * v))
    (hSpec : rawSpecOf aN.1 aN.2 i = some spec)
    (hCleanGs : ¬ rawBadGroupedCleanShell rh grh room (u * v) aN.2.1.1.1.1.2)
    (hTickets : spec.totalTickets ≤ 2 ^ (64 * (u * v).size))
    (hAllow : spec.totalAllowance ≤ concreteBandDepthCap column fresh (u * v))
    (hSound :
      let cg := Link1AcceptedClosure.production_character_grh grh
      let Y₀ := globalRecognitionCutoff rh grh
      ∀ srcLists evCells odCells,
        (∃ c1, (sourceWindowsReader rh cg spec.srcPlans).read c1 = some (srcLists, [])) →
        (∃ c2, (NarrowOrderedGroupReaderCm.reader rh cg true spec.evenPlans).read c2 =
          some (evCells, [])) →
        (∃ c3, (NarrowOrderedGroupReaderCm.reader rh cg true spec.oddPlans).read c3 =
          some (odCells, [])) →
        BandSmoothComplete Y₀ spec srcLists evCells odCells →
        missed (spec.assemble srcLists evCells odCells).bandReport = false) :
    concreteRawRsN rh grh room column privateRates fresh rawSpecOf y aN i =
      bandMissReaderOfBandReadOut
        (singleBandShellReader rh (Link1AcceptedClosure.production_character_grh grh) spec) := by
  unfold concreteRawRsN
  rw [concreteBandReaderOfSpec_eq_on_clean rh grh room column fresh rawSpecOf
    aN.1 aN.2 i spec hSpec hCleanGs hTickets hAllow hSound]

/-- Automatic `hMissLatch` discharge for `concreteRawRsN` + `narrowAfterWide`:
when `(narrowAfterWide (concreteBandReaderOfSpec ... aN.1 aN.2)).read midN = some (res, midS)` and
`anyBandMiss` on `concreteRawRsN` returns `false`, `¬ LaterBandTargetLatchCm.missed res.report`! -/
theorem concreteRawRsN_not_missed_of_anyBandMiss_false
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (fresh : ℕ)
    (rawSpecOf :
      CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
        NarrowTailOut u v → Fin column.descending.length →
        Option (SingleBandPlanSpec (u * v)))
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
      NarrowTailOut u v)
    (midN midS remMiss : List Bool)
    (res : NarrowAfterWideOut)
    (hNar : (narrowAfterWide
      (concreteBandReaderOfSpec rh grh room column fresh rawSpecOf aN.1 aN.2)).read midN =
      some (res, midS))
    (hFalse : (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
      (concreteRawRsN rh grh room column privateRates fresh rawSpecOf y aN)).read midN =
      some (false, remMiss)) :
    ¬ missed res.report :=
  not_missed_of_anyBandMiss_false
    (concreteBandReaderOfSpec rh grh room column fresh rawSpecOf aN.1 aN.2)
    midN midS remMiss res hNar hFalse

/-! ### Section 4. Room-Level Eventual Discharge of Band Allowance, Ticket Cap, and
`globalRecognitionCutoff` on Every Peeling Band! -/

/-- Eventual room theorem discharging ALL three numerical guards of `concreteBandReaderOfSpec`
for any `Rate (2 * B column + margin / 2)` single-band allowance `bandAllow` and any
`Rate aTkt` ticket bound `bandTkt` (with `aTkt ≤ 10`):
1. `bandAllow N x ≤ concreteBandDepthCap column s.toAdmitted.fresh (u * v)` (and
   `16 * setupCoinsCap (auxCount column (u * v)) (u * v) ≤ s.toAdmitted.fresh`),
2. `bandTkt N x ≤ 2 ^ (64 * (u * v).size)`,
3. for EVERY `step ∈ room.chain`, BOTH `globalRecognitionCutoff rh grh ≤ alphabet kappa_u step.lower N`
   AND `globalRecognitionCutoff rh grh ≤ alphabet kappa_u step.anchor N` (and
   `globalRecognitionCutoff rh grh ≤ alphabet kappa_u room.algebraic N`)! -/
theorem concreteBandAllowance_and_cutoffs_eventual {X : ℕ → Type}
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve)
    (genEq : gen k = g) (colEq : value column.base = room.common)
    (auxEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k)
    (bandAllow bandTkt : Cost X) {aTkt : ℝ}
    (hAllowRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) bandAllow)
    (hTktRate : Rate aTkt bandTkt) (hATktLe : aTkt ≤ 10) :
    ∀ᶠ N : ℕ in atTop,
      (∀ step ∈ room.chain,
        globalRecognitionCutoff rh grh ≤ alphabet kappa_u step.lower N ∧
        globalRecognitionCutoff rh grh ≤ alphabet kappa_u step.anchor N ∧
        globalRecognitionCutoff rh grh ≤ alphabet kappa_u room.algebraic N) ∧
      (∀ x : X N, bandTkt N x ≤ 2 ^ (64 * N.size)) ∧
      ∀ (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)]
        (odd : Odd (u * v)) (pos : 0 < u * v),
        u * v = N →
        ∀ (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh
            column privateRates margin k odd pos),
          letI : NeZero (u * v) := ⟨pos.ne'⟩
          16 * setupCoinsCap (auxCount column (u * v)) (u * v) ≤ s.toAdmitted.fresh ∧
          ∀ x : X N, bandAllow N x ≤ concreteBandDepthCap column s.toAdmitted.fresh (u * v) := by
  have hStrict : 2 * (B column : ℝ) + (margin : ℝ) / 2 < (BitYCutoffCm.coefficient (gen k) : ℝ) :=
    (Wave3GConcretePublicClockFitsCm.room_rate_strict_bounds room column privateRates z margin k
      zp mp mr genEq colEq hclock).2.2.1
  have hCoeffEq : (BitYCutoffCm.coefficient (gen k) : ℝ) = coefficient k := rfl
  rw [hCoeffEq] at hStrict
  have hBColLt : (B column : ℝ) < 2 * (B column : ℝ) + (margin : ℝ) / 2 := by
    have hBPos : (0 : ℝ) < (B column : ℝ) := by
      have h1 : (value column.base : ℝ) = (room.common : ℝ) := by exact_mod_cast colEq
      change 0 < (value column.base : ℝ)
      rw [h1]
      exact (b_copp_pos.trans room.narrowLower).trans room.wider
    linarith
  have haux : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxEq, room.countValue]
    linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  have hEta13 : eta_copp ≤ 13 / 100 := by
    linarith only [eta_add_a, a_copp_bounds.1, b_copp_bounds.2]
  have hAlgPos : 0 < (room.algebraic : ℝ) := by
    linarith only [room.algebraicLow, room.narrowLower, b_copp_bounds.1, hEta13]
  -- 1. Uniform cutoff `Y₀ ≤ alphabet kappa_u ... N` across ALL steps via `cMin > 0`!
  let cMin : ℝ := min (room.narrow : ℝ) (room.algebraic : ℝ)
  have hcMinPos : 0 < cMin := lt_min (b_copp_pos.trans room.narrowLower) hAlgPos
  have hAlphaMono : ∀ {e f : ℝ}, e ≤ f → ∀ N, alphabet kappa_u e N ≤ alphabet kappa_u f N := by
    intro e f hle N
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    unfold AuxiliaryPrintedScales.bits
    exact Nat.ceil_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) kappa_u_pos.le)
  -- 2. Ticket bound `bandTkt N x ≤ 2 ^ (64 * N.size)` via `hTktRate.bound 1` + `wide 1`
  have hTktEv : ∀ᶠ N : ℕ in atTop, ∀ x : X N, bandTkt N x ≤ 2 ^ (64 * N.size) := by
    filter_upwards [
      hTktRate.bound 1 zero_lt_one,
      AuxiliaryActualRootLaw.wide 1 zero_lt_one,
      FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0,
      InputDegreeScale.sizeTop.eventually_ge_atTop 1]
      with N hTktB hWide1 hH0 hSz1 x
    have hSzR : (1 : ℝ) ≤ (N.size : ℝ) := Nat.one_le_cast.mpr hSz1
    have hSqrt : Real.sqrt (N.size : ℝ) ≤ (N.size : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, le_self_pow₀ hSzR (by decide : (2 : ℕ) ≠ 0)⟩
    have hHLeSz : IntegerInputScales.H N ≤ (N.size : ℝ) := by
      have h1 := hWide1.trans hSqrt
      linarith only [h1]
    have hLog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    have hExpArg : (aTkt + 1) * IntegerInputScales.H N ≤
        ((64 * N.size : ℕ) : ℝ) * Real.log 2 := by
      have h1 : (aTkt + 1) * IntegerInputScales.H N ≤ 11 * IntegerInputScales.H N :=
        mul_le_mul_of_nonneg_right (by linarith only [hATktLe]) hH0
      have h2 : 11 * IntegerInputScales.H N ≤ 11 * (N.size : ℝ) :=
        mul_le_mul_of_nonneg_left hHLeSz (by norm_num)
      have h3 : 11 * (N.size : ℝ) ≤ 64 * (N.size : ℝ) * (1 / 2 : ℝ) := by
        nlinarith only [hSzR]
      have h4 : 64 * (N.size : ℝ) * (1 / 2 : ℝ) ≤ 64 * (N.size : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hLog2 (by positivity)
      push_cast
      linarith only [h1, h2, h3, h4]
    have hPowEq : Real.exp (((64 * N.size : ℕ) : ℝ) * Real.log 2) =
        ((2 ^ (64 * N.size) : ℕ) : ℝ) := by
      have hPos : (0 : ℝ) < ((2 ^ (64 * N.size) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pow_pos (by decide))
      rw [← Real.exp_log hPos]
      congr 1
      push_cast
      rw [Real.log_pow]
      push_cast
      ring
    have hLeR : (bandTkt N x : ℝ) ≤ ((2 ^ (64 * N.size) : ℕ) : ℝ) :=
      (hTktB x).trans ((Real.exp_le_exp.mpr hExpArg).trans_eq hPowEq)
    exact_mod_cast hLeR
  -- 3. Setup cap & scaled band allowance fit inside `publicBudget k N ≤ s.toAdmitted.fresh`
  have hu13 : Rate (X := fun _ => Unit) (13 / 100)
      (fun N _ => LatePrivateCutoffs.units (13 / 100) N) := by
    have h := RetimedMainFloorSharpRateCm.units_rate (X := fun _ => Unit)
      (b := (13 / 100 : ℚ)) (by norm_num)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  have hSetupRate : Rate (X := fun _ => Unit) (5 / 8)
      (fun N _ => 2 * setupCoinsCap (LatePrivateCutoffs.units (13 / 100) N) N) := by
    have hf : Rate (X := fun _ => Unit) (5 / 8) (fun N _ => Wave3GConcreteOpeningWiringCm.probeFuel N) :=
      FixedCompactProbeBudgetCm.fuel_rate
    have hp37 : Rate (X := fun _ => Unit) (5 / 8) (fun N _ => 20 * N.size ^ 37) :=
      ((Rate.c 20).left ((Rate.bits (X := fun _ => Unit)).pow 37)).widen (by norm_num)
    have hp38 : Rate (X := fun _ => Unit) (5 / 8)
        (fun N _ => 160 * N.size ^ 38 * (LatePrivateCutoffs.units (13 / 100) N + 1)) := by
      have hpoly : Rate (X := fun _ => Unit) 0 (fun N _ => 160 * N.size ^ 38) :=
        (Rate.c 160).left ((Rate.bits (X := fun _ => Unit)).pow 38)
      have hu1 : Rate (X := fun _ => Unit) (13 / 100)
          (fun N _ => LatePrivateCutoffs.units (13 / 100) N + 1) :=
        hu13.add ((Rate.c 1).widen (by norm_num))
      exact (hpoly.left hu1).widen (by norm_num)
    exact (Rate.c 2).left (((((hp37.add hf).add hp38).add hf).add hp37).add hf)
  have hStrict58 : (5 / 8 : ℝ) < coefficient k := by
    have h1 : (value column.base : ℝ) = (room.common : ℝ) := by exact_mod_cast colEq
    have h2 : (5 / 8 : ℝ) < (room.common : ℝ) := by
      have hb := b_copp_bounds.1
      have hn := room.narrowLower
      have hw := room.wider
      linarith
    linarith
  let M_scale : ℕ := 6 * (column.descending.length + 1)
  have hScaledAllowRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N (x : X N) => M_scale * (bandAllow N x + 1)) :=
    (Rate.c M_scale).left (hAllowRate.add ((Rate.c 1).widen hAllowRate.sign))
  filter_upwards [
    (AuxiliaryRationalReference.alphTop kappa_u cMin kappa_u_pos hcMinPos).eventually_ge_atTop
      (globalRecognitionCutoff rh grh),
    hTktEv,
    Wave3GConcreteOpeningWiringCm.setup_scales_eventual rh grh room column privateRates
      z k zp colEq privateSlack marginBase hclock haux,
    Wave3GConcretePublicBudgetRoomCm.cost_fits_publicBudget_16 k
      (fun N _ => 2 * setupCoinsCap (LatePrivateCutoffs.units (13 / 100) N) N)
      hSetupRate hStrict58,
    Wave3GConcretePublicBudgetRoomCm.cost_fits_publicBudget_16 k
      (fun N (x : X N) => M_scale * (bandAllow N x + 1))
      hScaledAllowRate hStrict]
    with N hAlphY₀ hTktN hScN hSetup32 hAllow16
  refine ⟨?_, hTktN, ?_⟩
  · intro step hStepMem
    obtain ⟨hLoGe, _, _, hStepValid⟩ := peelingChain_steps_valid room.chain room.valid step hStepMem
    obtain ⟨_, _, _, a1lo, _, _⟩ := hStepValid
    change ((room.narrow : ℝ) - eta_copp) + room.margin ≤ (step.anchor : ℝ) at a1lo
    have hAnchorGe : cMin ≤ (step.anchor : ℝ) := by
      have h2 : cMin ≤ (room.algebraic : ℝ) := min_le_right _ _
      linarith [room.marginPos, room.algebraicHigh, room.countLow, a1lo, h2]
    have hLoMin : cMin ≤ (step.lower : ℝ) := (min_le_left _ _).trans hLoGe
    have hAlgMin : cMin ≤ (room.algebraic : ℝ) := min_le_right _ _
    exact ⟨hAlphY₀.trans (hAlphaMono hLoMin N),
      hAlphY₀.trans (hAlphaMono hAnchorGe N),
      hAlphY₀.trans (hAlphaMono hAlgMin N)⟩
  · intro u v _ _ odd pos hN s
    subst hN
    letI : NeZero (u * v) := ⟨pos.ne'⟩
    have hPubFresh : publicBudget k (u * v) ≤ s.toAdmitted.fresh := by
      rw [s.fresh_eq]; exact le_max_left _ _
    have hAuxQ : value column.auxiliaryCount ≤ (13 / 100 : ℚ) := by
      have haux' : (value column.auxiliaryCount : ℝ) ≤ ((13 / 100 : ℚ) : ℝ) := by
        simpa using haux
      exact_mod_cast haux'
    have hAuxLe13 : auxCount column (u * v) ≤ LatePrivateCutoffs.units (13 / 100) (u * v) :=
      units_mono_q hAuxQ (u * v)
    have hCapMono : setupCoinsCap (auxCount column (u * v)) (u * v) ≤
        setupCoinsCap (LatePrivateCutoffs.units (13 / 100) (u * v)) (u * v) := by
      unfold setupCoinsCap
      have hmul : 160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1) ≤
          160 * (u * v).size ^ 38 * (LatePrivateCutoffs.units (13 / 100) (u * v) + 1) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right hAuxLe13 1)
      omega
    have h32Setup : 32 * setupCoinsCap (auxCount column (u * v)) (u * v) ≤
        s.toAdmitted.fresh := by
      have h1 := hSetup32 ()
      have h2 : 32 * setupCoinsCap (auxCount column (u * v)) (u * v) ≤
          16 * (2 * setupCoinsCap (LatePrivateCutoffs.units (13 / 100) (u * v)) (u * v)) := by
        omega
      exact h2.trans (h1.trans hPubFresh)
    have h16Setup : 16 * setupCoinsCap (auxCount column (u * v)) (u * v) ≤
        s.toAdmitted.fresh := by omega
    refine ⟨h16Setup, ?_⟩
    intro x
    have h96Allow : 96 * ((column.descending.length + 1) * (bandAllow (u * v) x + 1)) ≤
        s.toAdmitted.fresh := by
      have h1 := (hAllow16 x).trans hPubFresh
      dsimp only [M_scale] at h1
      have hAssoc : 16 * (6 * (column.descending.length + 1) * (bandAllow (u * v) x + 1)) =
          96 * ((column.descending.length + 1) * (bandAllow (u * v) x + 1)) := by ring
      rwa [hAssoc] at h1
    have hMainD : (rMainPool (u * v) (B column)).depth ≤
        setupCoinsCap (auxCount column (u * v)) (u * v) := by
      have h1 : (rMainPool (u * v) (B column)).depth ≤ 20 * (u * v).size ^ 37 :=
        rMainPool_depth_le (u * v) (B column) hScN.hpos hScN.h64
          (by have := hScN.hdeg2Main; omega) hScN.hradMain
      unfold setupCoinsCap
      omega
    have hTailCap : tailAfterSetupCap column (u * v) ≤
        setupCoinsCap (auxCount column (u * v)) (u * v) := by
      have hEq := Wave3GConcreteGoldenPhysReadersCm.setupCoinsCap_eq_add column (u * v)
      omega
    unfold concreteBandDepthCap narrowBandBudget narrowSummaryCap postSetupRemBudget
      sparseTailBudget narrowTailBudget
    have hm1Pos : 0 < column.descending.length + 1 := Nat.succ_pos _
    have hFit1 : bandAllow (u * v) x ≤
        (s.toAdmitted.fresh - (rMainPool (u * v) (B column)).depth -
          (s.toAdmitted.fresh - (rMainPool (u * v) (B column)).depth) / 2) /
          (column.descending.length + 1) := by
      rw [Nat.le_div_iff_mul_le hm1Pos, Nat.mul_comm]
      have hSub : (column.descending.length + 1) * bandAllow (u * v) x ≤
          (column.descending.length + 1) * (bandAllow (u * v) x + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      omega
    have hFit2 : bandAllow (u * v) x ≤
        (((s.toAdmitted.fresh - (rMainPool (u * v) (B column)).depth) / 2 -
          tailAfterSetupCap column (u * v)) / 3) /
          (column.descending.length + 1) := by
      rw [Nat.le_div_iff_mul_le hm1Pos, Nat.le_div_iff_mul_le (by decide : 0 < 3),
        Nat.mul_assoc, Nat.mul_comm (bandAllow (u * v) x)]
      have hSub : (column.descending.length + 1) * 3 * bandAllow (u * v) x ≤
          3 * ((column.descending.length + 1) * (bandAllow (u * v) x + 1)) := by ring_nf; omega
      omega
    exact le_min hFit1 hFit2

end Wave3GConcreteGoldenOddNarrowLossCm

#print axioms Wave3GConcreteGoldenOddNarrowLossCm.reader_mean_congr_reachable
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.reader_mean_le_of_reachable
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.reader_mean_mono_support
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.concreteRawRsN_eq_on_clean
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.globalRecognitionCutoff
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.globalRecognitionCutoff_spec
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.clip_eq_self_of_countP_le
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.atRank_smooth_miss_mean
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.census_smooth_miss_mean
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.allFields_smooth_miss_mean
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.oneGroup_smooth_miss_mean
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.orderedGroups_smooth_miss_mean
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.sourceWindowsReader_depth_le
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.sourceWindows_smooth_miss_mean
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.singleBandShellReader_read_iff
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.singleBandShellReader_depth_le
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.commitQueue_missed_eq_latch_missed
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.singleBandShellReader_miss_mean_le
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.concreteBandDepthCap_le_bandBudget
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.concreteBandDepthCap_mul_le_summaryCap
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.loss_times_2pow64_le_threshold
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.loss_times_2pow64_le_threshold_eventual
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.concreteBandReaderOfSpec_depth_le
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.concreteRawRsN_depth_le
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.concreteRawRsN_mean_le
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.concreteRawRsN_mean_eventual
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.concreteBandReaderOfSpec_eq_on_clean
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.concreteRawRsN_not_missed_of_anyBandMiss_false
#print axioms Wave3GConcreteGoldenOddNarrowLossCm.concreteBandAllowance_and_cutoffs_eventual
