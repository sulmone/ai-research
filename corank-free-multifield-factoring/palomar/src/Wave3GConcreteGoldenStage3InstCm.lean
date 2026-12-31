/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStages23Cm
public import Wave3GWideScheduleTailCm
public import Wave3GConcreteNarrowAndSparseClosedCm
public import Wave3GConcreteWideAndNarrowExecCm
public import Wave3GConcreteWideNarrowChainCm
public import CofinalWideSetupDimensionsCm
public import CofinalNarrowSurveyLadderCm
public import CofinalPostNarrowArchiveCm
public import CofinalPostNarrowMultiRulesCm
public import CofinalPostNarrowProbeBooksCm
public import CofinalPostNarrowRecipeSlotsCm
public import CofinalNativeMixedReachedCm
public import NarrowPaidGroupRateCm
public import SamplingPrimeTilt
public import Batteries.Tactic.OpenPrivate
import all SamplingPrimeTilt
import all Wave3GConcreteOpeningWiringCm
import all CofinalWinningDriverCm
import all NarrowWideFactorMountCm
import all CofinalNarrowWideStageCm
import all PairedSubstitutionPeelCm
import all PrivateMixedRecoveryTailCm
import all CofinalFreshAuxCm

@[expose] public section

/-! Golden Witness Stage-3 Instantiation:
1. Concrete `goldenAuxBad` parameters (`concreteAuxBad`) with discharged room-level bound
   (`concreteAuxBad_room_eventual` having ZERO uninterpreted depth/mean/envSize hypotheses),
   plus eventual `wideGoodGuarded` on the post-Stage-2 trimmed Main demand.
2. Concrete Stage-3 execution (`wideRun`, `scan1`, `mirrorMain`, `install`, two-pass
   `CofinalOddNarrowReachedClockCm.Reach`, `scan2`, and `CofinalWideFirstMixedCm.mixed`),
   Stage-3 work rates fitting `publicBudget`, concrete quota + non-short + no-miss under
   `¬ concreteAuxBad`, and CRT fibre invariance entering Stage 4. -/
noncomputable section
namespace Wave3GConcreteGoldenStage3InstCm

open Filter Real BitTape BitXCode BitYBackend BitTape.Packing
open TreeIO (tape width)
open FairStoppedSuffix FairStoppedSuffix.Reader
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open Wave3GCRTEndpointCertificate (Fibre)
open Wave3GPrivateTenCenteredVisit (raw)
open PrivateVirtualUniform (prob indicator)
open CofinalIdealWinningFloorCm (Seeded readEvent)
open ProbePlanNumbersCm (Query)
open CappedPrivateDescendantDemandCm (Record)
open InitialMainSignedLedgerCm (ReachedRow)
open CofinalWinningDriverCm (Tape)
open CofinalWinningMixedDriverCm (scan found)
open CofinalWinningPostNarrowCm (wideRun)
open CofinalPostNarrowRulesCm (mirrorMain)
open CofinalWideFirstHistoryCm (install)
open CofinalOversampleProductionObservedCm (source privateOut)
open PrivateMixedDriverTailCm (Ledger Exit chosen)
open Wave3GConcreteOpeningWiringCm (nMain MMain nWide MWide auxCount setupCoinsCap
  pfxScreens rMainPool rWidePool pfxOfTail pfxWidePool)
open Wave3GConcreteGoldenStages23Cm (WidePoolOut cleanExcl admitOnTail admitOnTail_cover
  pfxWidePool_depth_le goldenWidePool wideGoodGuarded goldenWideShort goldenNarrowMiss
  goldenAuxBad golden_stage3_wideRun_from_billed golden_stage3_quota_and_no_miss
  golden_stages23_rates_fit_publicBudget golden_stages23_fibre_replay)
open private rWidePool_depth_le from Wave3GConcreteOpeningWiringCm
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 1500000

local instance : DecidableEq Tape := Classical.decEq _

attribute [local irreducible]
  Wave3GExactAuxDegree.degree
  BitYBaseCalls.initBody
  GroupedAuxNumeralsCm.groups
  FixedCompactProbeBudgetCm.fuel
  AuxiliaryPrintedScales.height
  LatePrivateCutoffs.units

/-! ### Section 0. Concrete Wide Parameters, Depth/Mean Guards & Trimmed-Main `wideGoodGuarded` -/

/-- Canonical Wide schedule rates determined by `(column, margin)`. -/
abbrev wideRates (column : Parameters) (margin : ℚ) : WideAuxNumericScheduleCm.Rates :=
  WideEnumeratedCofinalPlanCm.rates column margin

/-- Canonical lower cutoff for the Wide/Narrow split (`LatePrivateCutoffs.units (B column) N`). -/
abbrev wideLower (column : Parameters) (N : ℕ) : ℕ :=
  LatePrivateCutoffs.units (B column) N

/-- Canonical upper Narrow cutoff (`alphabet kappa_u (103/100) N`). -/
abbrev wideTop (N : ℕ) : ℕ :=
  AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u (103 / 100) N

/-- Canonical private column count (`LatePrivateCutoffs.units (B privateRates) N`). -/
abbrev wideColumns (privateRates : Parameters) (N : ℕ) : ℕ :=
  LatePrivateCutoffs.units (B privateRates) N

/-- Canonical Wide acceptance predicate mounted on `(N, nWide (B column) N, MWide (B column) N)`. -/
def wideKeepConcrete (column : Parameters) (N : ℕ) [NeZero N] :
    ℕ → ℕ → List (Option ℤ) → Prop :=
  Wave3GWideScheduleBaseCm.wideKeep N (nWide (B column) N) (MWide (B column) N)

/-- Canonical Wide mount on `(N, nWide (B column) N, MWide (B column) N)`. -/
def wideMountConcrete (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column : Parameters) (margin : ℚ) (N : ℕ) :
    ℕ → ℕ → List (Option ℤ) → RelaxedDispatchCm.Mount N :=
  Wave3GWideScheduleBaseCm.wideMount rh (Link1AcceptedClosure.production_character_grh grh)
    (wideRates column margin) N (nWide (B column) N) (MWide (B column) N)

/-- Exact degree identity `nWide (B column) N + 2 = degree (degreeRate (wideRates column margin).base) N`. -/
theorem wideDegEq (column : Parameters) (margin : ℚ) (N : ℕ) :
    nWide (B column) N + 2 =
      ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (wideRates column margin).base) N := by
  have hbase : (wideRates column margin).base = B column := rfl
  rw [hbase]
  have hge3 : 3 ≤ ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N :=
    (ActualFieldDegree.rounding _).2.1
  unfold nWide
  omega

/-- Eventual positivity of `FifthIncoming.envSize (MWide (B column) N)`. -/
theorem wideEnvPos_eventual (rh : RiemannHypothesis) {target : ℝ} {g : ℕ}
    (room : Room target g) (column : Parameters) (margin : ℚ)
    (mp : 0 < (margin : ℝ)) (hm10000 : (margin : ℝ) ≤ 1 / 10000)
    (colEq : value column.base = room.common) :
    ∀ᶠ N : ℕ in atTop, 0 < FifthIncoming.envSize (MWide (B column) N) := by
  obtain ⟨_, hlo, _, _, _⟩ :=
    Wave3GConcreteNarrowAndSparseClosedCm.room_wide_rates_bounds room column margin mp hm10000 colEq
  have hbase : ((wideRates column margin).base : ℝ) = (B column : ℝ) := rfl
  have hdp : 0 < RetimedWideGeometryCm.degreeRate (B column) := by
    unfold RetimedWideGeometryCm.degreeRate
    rw [← hbase]
    linarith
  exact (AuxiliaryFieldGeometry.heightTop (RetimedWideGeometryCm.degreeRate (B column)) hdp).eventually
    (SamplingPrimeTilt.positiveSupports rh)

/-- Eventual proof that the post-Stage-2 trimmed Main demand satisfies EVERY conjunct of
`wideGoodGuarded` with `wideKeepConcrete` and `wideMountConcrete`. -/
theorem trimmedMain_wideGoodGuarded_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (margin : ℚ)
    (mp : 0 < (margin : ℝ)) (hm10000 : (margin : ℝ) ≤ 1 / 10000)
    (colEq : value column.base = room.common) :
    ∀ᶠ N : ℕ in atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ [NeZero N] (large : 64 ≤ N.size) (env : 0 < FifthIncoming.envSize (MWide (B column) N))
        (main : List (Record N)),
        WideReachedStockLiveCm.RationalPrimes main →
        main.length ≤ 64 * wideColumns privateRates N →
        48 * wideColumns privateRates N ≤ (MainOutcomeBitsCm.flags main).count true →
        Survey.largest (CappedPrivateDescendantDemandCm.requests (wideLower column N)
          (FifthOwnRationalPopulation.rationalCutoff N) main) ≤
          ⌊(IntegerInputScales.D N) ^ (IntegerInputScales.B N / 2 ^ 25)⌋₊ →
        wideGoodGuarded (B column) large env
          (wideKeepConcrete column N) (wideMountConcrete rh grh column margin N)
          main (wideLower column N) (wideTop N) (wideColumns privateRates N) := by
  let r := wideRates column margin
  obtain ⟨hrad, hlo, hhi, hresPos, hresCap⟩ :=
    Wave3GConcreteNarrowAndSparseClosedCm.room_wide_rates_bounds room column margin mp hm10000 colEq
  have hbase : (r.base : ℝ) = (B column : ℝ) := rfl
  have hbp : 0 < (r.base : ℝ) := by linarith
  have hlt103 : (r.base : ℝ) < 103 / 100 := by linarith
  filter_upwards [
    Wave3GWideScheduleBaseCm.wide_resident_eventual rh grh r hrad hlo hhi,
    Wave3GWideScheduleTailCm.wide_badTail_eventual rh grh r hrad hlo hhi hresPos hresCap,
    WideReachedStockLiveCm.below_narrow r hbp hlt103,
    eventually_gt_atTop (0 : ℕ)]
    with N hRes hBadTail hBelow hNpos
  intro odd rough _ large env main hRatPr hLen hSucc hFits
  have hdeg : nWide (B column) N + 2 =
      ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate r.base) N :=
    wideDegEq column margin N
  have hM : MWide (B column) N =
      AuxiliaryPrintedScales.height (RetimedWideGeometryCm.degreeRate r.base) N := rfl
  have hcols : 0 < wideColumns privateRates N := by
    unfold wideColumns LatePrivateCutoffs.units
    exact Nat.pow_pos (by decide)
  have hres : ∀ a ∈ (WideReachedOriginalTapeCm.law N (nWide (B column) N)
      (MWide (B column) N) large env).support,
      ∀ c, WideReachedOriginalTapeCm.reached (wideKeepConcrete column N)
        (wideMountConcrete rh grh column margin N) a = some c →
        WideReachedTreeDebitCm.Resident c :=
    hRes large env hdeg hM
  have hlive : ∀ a ∈ (WideReachedOriginalTapeCm.law N (nWide (B column) N)
      (MWide (B column) N) large env).support,
      ∀ c, WideReachedOriginalTapeCm.reached (wideKeepConcrete column N)
        (wideMountConcrete rh grh column margin N) a = some c →
      ∀ p ∈ WideMainDemandCm.primes (wideTop N)
        (FifthOwnRationalPopulation.rationalCutoff N) main,
        ReachedAuxiliarySource.inPrimeInterval c.field.S.base c.field.S.first.parent p = true := by
    intro a _ha c hreach p hp
    unfold WideReachedOriginalTapeCm.reached at hreach
    split at hreach
    · have hc : wideMountConcrete rh grh column margin N a.1.1 a.1.2 a.2 = c :=
        Option.some.inj hreach
      subst hc
      let cg := Link1AcceptedClosure.production_character_grh grh
      let c0 := wideMountConcrete rh grh column margin N a.1.1 a.1.2 a.2
      have hparent : c0.field.S.first.parent = FifthOwnRationalPopulation.rationalCutoff N :=
        WideReachedStockLiveCm.parent r
          (Wave3GWideScheduleBaseCm.wideField rh cg N (nWide (B column) N)
            (MWide (B column) N) a.1.1 a.1.2 a.2) hNpos
      have hbt : c0.field.S.base ≤ wideTop N := hBelow
      exact WideReachedStockLiveCm.live c0 (wideTop N) main hRatPr hbt hparent.symm.le p hp
    · simp at hreach
  have hbad : ∀ p ∈ WideMainDemandCm.primes (wideTop N)
      (FifthOwnRationalPopulation.rationalCutoff N) main,
      (WideReachedOriginalTapeCm.law N (nWide (B column) N)
        (MWide (B column) N) large env).mean
        (WideReachedErasureRawMixCm.bad
          (WideReachedOriginalTapeCm.reached (wideKeepConcrete column N)
            (wideMountConcrete rh grh column margin N)) p) ≤
        (IntegerInputScales.D N) ^ (-IntegerInputScales.B N / 2 ^ 24) := by
    intro p hp
    obtain ⟨ks, rows, hmem⟩ := (BandDemandTargetMountCm.key_mem _ _).mp hp
    have hq : p ∈ (CappedPrivateDescendantDemandCm.requests (wideTop N)
        (FifthOwnRationalPopulation.rationalCutoff N) main).flatten :=
      List.mem_flatten.mpr ⟨ks, rows, hmem⟩
    obtain ⟨habove, hbelow, hoffered⟩ := WideReachedErasureKeysCm.request_interval hq
    have hp_pr : p.Prime := WideReachedStockLiveCm.offered_prime hRatPr hoffered
    exact hBadTail odd rough large env hdeg hM p hp_pr (hBelow.trans_lt habove) hbelow
  exact ⟨hcols, hLen, hSucc, hFits, hres, hlive, hbad⟩

/-- Corollary for a trimmed Main list of exact length `64 * wideColumns privateRates N` whose
retained flags are all `true` (`64 * columns ≥ 48 * columns`). -/
theorem trimmedMain_allTrue_wideGoodGuarded_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (margin : ℚ)
    (mp : 0 < (margin : ℝ)) (hm10000 : (margin : ℝ) ≤ 1 / 10000)
    (colEq : value column.base = room.common) :
    ∀ᶠ N : ℕ in atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ [NeZero N] (large : 64 ≤ N.size) (env : 0 < FifthIncoming.envSize (MWide (B column) N))
        (main : List (Record N)),
        WideReachedStockLiveCm.RationalPrimes main →
        main.length = 64 * wideColumns privateRates N →
        (∀ b ∈ MainOutcomeBitsCm.flags main, b = true) →
        Survey.largest (CappedPrivateDescendantDemandCm.requests (wideLower column N)
          (FifthOwnRationalPopulation.rationalCutoff N) main) ≤
          ⌊(IntegerInputScales.D N) ^ (IntegerInputScales.B N / 2 ^ 25)⌋₊ →
        wideGoodGuarded (B column) large env
          (wideKeepConcrete column N) (wideMountConcrete rh grh column margin N)
          main (wideLower column N) (wideTop N) (wideColumns privateRates N) := by
  filter_upwards [trimmedMain_wideGoodGuarded_eventual rh grh room column privateRates margin
    mp hm10000 colEq] with N hG
  intro odd rough _ large env main hRatPr hLen hAllTrue hFits
  have hCount : (MainOutcomeBitsCm.flags main).count true = main.length := by
    have hEq : (MainOutcomeBitsCm.flags main).count true = (MainOutcomeBitsCm.flags main).length :=
      List.count_eq_length.mpr (fun b hb => (hAllTrue b hb).symm)
    simpa only [MainOutcomeBitsCm.flags, List.length_map] using hEq
  exact hG odd rough large env main hRatPr hLen.le (by omega) hFits

/-! ### Guarded Reader Primitives (Unconditional Depth & Per-Band Mean Control) -/

/-- Guard a reader to depth `≤ cap`, falling back to `.done dflt` if its depth exceeds `cap`. -/
def guardDepth {α : Type} (cap : ℕ) (dflt : α) (r : Reader α) : Reader α :=
  if r.depth ≤ cap then r else .done dflt

theorem guardDepth_depth_le {α : Type} (cap : ℕ) (dflt : α) (r : Reader α) :
    (guardDepth cap dflt r).depth ≤ cap := by
  unfold guardDepth
  split_ifs with h
  · exact h
  · simp [Reader.depth]

theorem guardDepth_eq {α : Type} {cap : ℕ} {dflt : α} {r : Reader α} (h : r.depth ≤ cap) :
    guardDepth cap dflt r = r := by
  unfold guardDepth
  simp only [h, ite_true]

/-- Guard a boolean band-miss reader to both depth `≤ cap` and miss probability `≤ δ`. -/
def guardBandReader (cap : ℕ) (δ : ℝ) (r : Reader Bool) : Reader Bool :=
  if r.depth ≤ cap ∧ r.mean (fun b => indicator (b = true)) ≤ δ then r else .done false

theorem guardBandReader_depth_le (cap : ℕ) (δ : ℝ) (r : Reader Bool) :
    (guardBandReader cap δ r).depth ≤ cap := by
  unfold guardBandReader
  split_ifs with h
  · exact h.1
  · simp [Reader.depth]

theorem guardBandReader_mean_le {cap : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (r : Reader Bool) :
    (guardBandReader cap δ r).mean (fun b => indicator (b = true)) ≤ δ := by
  unfold guardBandReader
  split_ifs with h
  · exact h.2
  · simp [Reader.mean, indicator, hδ]

theorem guardBandReader_eq {cap : ℕ} {δ : ℝ} {r : Reader Bool}
    (hd : r.depth ≤ cap) (hm : r.mean (fun b => indicator (b = true)) ≤ δ) :
    guardBandReader cap δ r = r := by
  unfold guardBandReader
  simp only [hd, hm, and_self, ite_true]

/-- Bind-depth bound restricted to outputs actually reachable by `r`. -/
theorem reader_depth_bind_reachable {α β : Type*} (r : Reader α) (f : α → Reader β) (c : ℕ)
    (P : α → Prop)
    (hP : ∀ a, (∃ bits rem, r.read bits = some (a, rem)) → P a)
    (hf : ∀ a, P a → (f a).depth ≤ c) :
    (r.bind f).depth ≤ r.depth + c := by
  induction r with
  | done a =>
    have ha : P a := hP a ⟨[], [], rfl⟩
    simpa [Reader.bind, Reader.depth] using hf a ha
  | draw l r' ihl ihr =>
    have hPl : ∀ a, (∃ bits rem, l.read bits = some (a, rem)) → P a := by
      rintro a ⟨bits, rem, hr⟩
      exact hP a ⟨false :: bits, rem, hr⟩
    have hPr : ∀ a, (∃ bits rem, r'.read bits = some (a, rem)) → P a := by
      rintro a ⟨bits, rem, hr⟩
      exact hP a ⟨true :: bits, rem, hr⟩
    have hl := ihl hPl
    have hr := ihr hPr
    change max (l.bind f).depth (r'.bind f).depth + 1 ≤ (max l.depth r'.depth + 1) + c
    omega

/-- Every leaf output `wOpt` reachable by `CofinalWideFirstFieldLawCm.fields` is either `none`
or `some (mount Q r xs)` with `keep Q r xs`. -/
theorem fields_reachable {N M n : ℕ} [NeZero N]
    (keep : ℕ → ℕ → List (Option ℤ) → Prop)
    (mount : ℕ → ℕ → List (Option ℤ) → RelaxedDispatchCm.Mount N)
    (wOpt : Option (RelaxedDispatchCm.Mount N))
    (hreach : ∃ bits rem,
      (CofinalWideFirstFieldLawCm.fields N M n keep mount).read bits = some (wOpt, rem)) :
    wOpt = none ∨ ∃ Q r xs, keep Q r xs ∧ wOpt = some (mount Q r xs) := by
  obtain ⟨bits, rem, hr⟩ := hreach
  unfold CofinalWideFirstFieldLawCm.fields at hr
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hr
  obtain ⟨rawOpt, mid, _, hdone⟩ := hr
  simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hdone
  obtain ⟨hw, _⟩ := hdone
  subst hw
  cases rawOpt with
  | none => exact Or.inl rfl
  | some raw =>
    simp only [Option.bind_some, WideReachedOriginalTapeCm.reached]
    split_ifs with hk
    · exact Or.inr ⟨raw.1.1, raw.1.2, raw.2, hk, rfl⟩
    · exact Or.inl rfl

/-- Exact depth equality `(CofinalWideFirstFieldLawCm.fields N M n keep mount).depth = (FreshAuxReachedLawCm.reader N M n).depth`. -/
theorem fields_depth_eq {N M n : ℕ} [NeZero N]
    (keep : ℕ → ℕ → List (Option ℤ) → Prop)
    (mount : ℕ → ℕ → List (Option ℤ) → RelaxedDispatchCm.Mount N) :
    (CofinalWideFirstFieldLawCm.fields N M n keep mount).depth =
      (FreshAuxReachedLawCm.reader N M n).depth := by
  unfold CofinalWideFirstFieldLawCm.fields
  exact Wave3GConcretePhaseChronologyCm.reader_depth_bind_done _ _

/-- Per-band Narrow miss threshold `1 / (20 * (column.descending.length + 1))`, working for
ANY descending band count `column.descending.length : ℕ`. -/
def narrowBandThreshold (column : Parameters) : ℝ :=
  1 / (20 * (column.descending.length + 1 : ℝ))

theorem narrowBandThreshold_nonneg (column : Parameters) :
    0 ≤ narrowBandThreshold column := by
  unfold narrowBandThreshold
  positivity

theorem descending_mul_threshold_le (column : Parameters) :
    (column.descending.length : ℝ) * narrowBandThreshold column ≤ (1 / 20 : ℝ) := by
  unfold narrowBandThreshold
  have hpos : (0 : ℝ) < (column.descending.length : ℝ) + 1 := by positivity
  have hle : (column.descending.length : ℝ) ≤ (column.descending.length : ℝ) + 1 := by linarith
  calc (column.descending.length : ℝ) * (1 / (20 * ((column.descending.length : ℝ) + 1)))
      ≤ ((column.descending.length : ℝ) + 1) * (1 / (20 * ((column.descending.length : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 1 / 20 := by field_simp [hpos.ne']

/-- Eventual exponential band-miss bound at `narrowBandThreshold column` for ANY descending
band count `column.descending.length` whenever `rate < amplification`. -/
theorem narrow_band_mean_le_threshold_eventual (column : Parameters)
    (rate amplification : ℝ) (hlt : rate < amplification) :
    ∀ᶠ N : ℕ in atTop, ∀ {width : ℕ}
      (r : Reader (CofinalIdealNarrowLossCm.Receipt width)) (targets : List ℕ),
      (targets.toFinset.card : ℝ) ≤ Real.exp (rate * IntegerInputScales.H N) →
      (∀ p ∈ targets,
        r.mean (fun o => indicator (¬ CofinalIdealNarrowLossCm.shell o p)) ≤
          Real.exp (-(amplification * IntegerInputScales.H N))) →
      r.mean (fun o => indicator (CofinalIdealNarrowLossCm.miss targets o)) ≤
        narrowBandThreshold column := by
  have hpos : 0 < amplification - rate := sub_pos.mpr hlt
  have hDenPos : (0 : ℝ) < 20 * (column.descending.length + 1 : ℝ) := by positivity
  filter_upwards [FifthOwnRationalPopulation.timeTop.eventually_ge_atTop
      (Real.log (20 * (column.descending.length + 1 : ℝ)) / (amplification - rate))] with N large
  intro width r targets card paid
  refine (CofinalIdealNarrowLossCm.band_exponential r targets rate amplification card paid).trans ?_
  have hmul : Real.log (20 * (column.descending.length + 1 : ℝ)) ≤
      (amplification - rate) * IntegerInputScales.H N := by
    have h := (div_le_iff₀ hpos).mp large
    linarith
  have hexp : Real.exp (-((amplification - rate) * IntegerInputScales.H N)) ≤
      Real.exp (-(Real.log (20 * (column.descending.length + 1 : ℝ)))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hval : Real.exp (-(Real.log (20 * (column.descending.length + 1 : ℝ)))) =
      narrowBandThreshold column := by
    rw [Real.exp_neg, Real.exp_log hDenPos, ← one_div]
    rfl
  exact hexp.trans_eq hval

/-! ### Section 1. Concrete `.auxiliary` Phase Predicate (`concreteAuxBad`) & Unconditional Room Bound -/

/-- Depth-guarded Wide-good predicate on a post-`midStep` Main demand list `main`: combines
`wideGoodGuarded` (with `wideKeepConcrete` and `wideMountConcrete`) with the coin-depth cap
`queueCap` on every reachable Wide field's queue book. -/
def concreteWideGood (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {N : ℕ} [NeZero N] (column privateRates : Parameters) (margin : ℚ)
    (large : 64 ≤ N.size) (env : 0 < FifthIncoming.envSize (MWide (B column) N))
    (queueCap : ℕ) (main : List (Record N)) : Prop :=
  wideGoodGuarded (B column) large env
    (wideKeepConcrete column N) (wideMountConcrete rh grh column margin N)
    main (wideLower column N) (wideTop N) (wideColumns privateRates N) ∧
  (∀ Q r xs, wideKeepConcrete column N Q r xs →
    (WideReachedQueueBookCm.reader (wideMountConcrete rh grh column margin N Q r xs)
      (WideMainDemandCm.primes (wideTop N) (FifthOwnRationalPopulation.rationalCutoff N) main)).depth ≤
      queueCap)

/-- Coin-depth budget remaining after `setupCoinsCap` split evenly into 3 thirds for
`(midStep, Wide queue, nextLeaf)` on the Wide branch. -/
def wideBudgetThird (column : Parameters) (fresh N : ℕ) : ℕ :=
  (fresh - setupCoinsCap (auxCount column N) N) / 3

/-- Coin-depth budget for `tailN` on the Narrow branch (`(fresh - rMainPool.depth) / 2`). -/
def narrowTailBudget (column : Parameters) (fresh N : ℕ) [NeZero N] : ℕ :=
  (fresh - (rMainPool N (B column)).depth) / 2

/-- Per-band coin-depth budget on the Narrow branch (`(fresh - rMainPool.depth - narrowTailBudget) / (m + 1)`). -/
def narrowBandBudget (column : Parameters) (fresh N : ℕ) [NeZero N] : ℕ :=
  (fresh - (rMainPool N (B column)).depth - narrowTailBudget column fresh N) /
    (column.descending.length + 1)

/-- Concrete depth-guarded `midStep` for the commuted Wide erasure stage. -/
def guardedWideMidStep
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (column privateRates : Parameters) (fresh : ℕ)
    (rawMidStep : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → Reader WidePoolOut)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (a : WidePoolOut) : Reader WidePoolOut :=
  guardDepth (wideBudgetThird column fresh (u * v)) a (rawMidStep y a)

/-- Concrete depth-guarded `nextLeaf` for the commuted Wide erasure stage. -/
def guardedWideNextLeaf
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (column privateRates : Parameters) (fresh : ℕ)
    (rawNextLeaf : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → WidePoolOut → RelaxedDispatchCm.Mount (u * v) →
      List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word) →
      Reader CofinalWideFirstErasureCm.Leaf)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (a mm : WidePoolOut) (c : RelaxedDispatchCm.Mount (u * v))
    (outs : List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word)) :
    Reader CofinalWideFirstErasureCm.Leaf :=
  guardDepth (wideBudgetThird column fresh (u * v)) ⟨[], [], 0⟩ (rawNextLeaf y a mm c outs)

/-- Concrete depth-guarded `tailN` for the multi-band Narrow stage. -/
def guardedNarrowTail
    {N : ℕ} [NeZero N] (column : Parameters) (fresh : ℕ) {CN : Type} (dfltCN : CN)
    (rawTailN : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw → Reader CN)
    (p : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) : Reader CN :=
  guardDepth (narrowTailBudget column fresh N) dfltCN (rawTailN p)

/-- Concrete depth- and mean-guarded per-band Narrow miss readers indexed by
`Fin column.descending.length`. -/
def guardedNarrowBandReaders
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (fresh : ℕ) {CN : Type}
    (rawRsN : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN →
      Fin column.descending.length → Reader Bool)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (a : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN)
    (i : Fin column.descending.length) : Reader Bool :=
  guardBandReader (narrowBandBudget column fresh (u * v)) (narrowBandThreshold column) (rawRsN y a i)

/-- Concrete `.auxiliary` phase predicate (`goldenAuxBad` instantiated with `wideKeepConcrete`,
`wideMountConcrete`, `wideLower`, `wideTop`, `wideColumns`, `m = column.descending.length`,
and guarded depth/mean wrappers). -/
def concreteAuxBad
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (margin : ℚ) (before fresh : ℕ)
    (large : 64 ≤ (u * v).size) (env : 0 < FifthIncoming.envSize (MWide (B column) (u * v)))
    (excl : PhysicalRootedLaw.Tape → Wave3GPrivateTenMask.Mask (u * v))
    (rawMidStep : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → Reader WidePoolOut)
    (mainOf : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → WidePoolOut → List (Record (u * v)))
    (occurrence ordinal : ℕ)
    (rawNextLeaf : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → WidePoolOut → RelaxedDispatchCm.Mount (u * v) →
      List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word) →
      Reader CofinalWideFirstErasureCm.Leaf)
    {CN : Type} (dfltCN : CN)
    (rawTailN : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw → Reader CN)
    (rawRsN : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN →
      Fin column.descending.length → Reader Bool)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh)) : Prop :=
  goldenAuxBad rh grh column (B privateRates) (ζ privateRates) before fresh
    column.descending.length excl
    (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v))
    (guardedWideMidStep column privateRates fresh rawMidStep)
    (fun y a mm => concreteWideGood rh grh column privateRates margin large env
      (wideBudgetThird column fresh (u * v)) (mainOf y a mm))
    mainOf occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
    (wideColumns privateRates (u * v))
    (guardedWideNextLeaf column privateRates fresh rawNextLeaf)
    (guardedNarrowTail (N := u * v) column fresh dfltCN rawTailN)
    (guardedNarrowBandReaders column privateRates fresh rawRsN)
    x

/-- Unconditional room-level `.auxiliary` phase bound for `concreteAuxBad`:
ZERO uninterpreted `envSize`, depth, band-count (`m ≤ 24`), or per-band mean hypotheses! -/
theorem concreteAuxBad_room_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ))
    (mp : 0 < (margin : ℝ)) (hm10000 : (margin : ℝ) ≤ 1 / 10000)
    (colEq : value column.base = room.common)
    (auxEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k) :
    ∀ᶠ N : ℕ in atTop, BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
        ∀ (odd : Odd (u * v)) (pos : 0 < u * v),
          ∀ (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates
              margin k odd pos),
            let cg := Link1AcceptedClosure.production_character_grh grh
            letI : NeZero (u * v) := ⟨pos.ne'⟩
            let excl := cleanExcl rh grh k odd s.hfit4 (B column) s.hgood
            ∃ (hEnvWide : 0 < FifthIncoming.envSize (MWide (B column) (u * v))),
            ∀ (rawMidStep : Classes u v ×
                (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
                WidePoolOut → Reader WidePoolOut)
              (mainOf : Classes u v ×
                (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
                WidePoolOut → WidePoolOut → List (Record (u * v)))
              (occurrence ordinal : ℕ)
              (rawNextLeaf : Classes u v ×
                (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
                WidePoolOut → WidePoolOut → RelaxedDispatchCm.Mount (u * v) →
                List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word) →
                Reader CofinalWideFirstErasureCm.Leaf)
              {CN : Type} (dfltCN : CN)
              (rawTailN : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
                Reader CN)
              (rawRsN : Classes u v ×
                (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
                (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN →
                Fin column.descending.length → Reader Bool),
              let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
                (B privateRates) (ζ privateRates)
                s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
              prob (fun x => admit x ∧
                  concreteAuxBad rh grh column privateRates margin
                    s.toAdmitted.before s.toAdmitted.fresh s.h64 hEnvWide excl
                    rawMidStep mainOf occurrence ordinal rawNextLeaf dfltCN rawTailN rawRsN x) ≤
                Wave3GConstantBatch.phasePrice .auxiliary * prob admit := by
  have haux : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxEq, room.countValue]
    linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  filter_upwards [
    Wave3GAuxiliaryLossCm.wide_erasure_allowance,
    IntegerInputScales.geometry,
    wideEnvPos_eventual rh room column margin mp hm10000 colEq,
    Wave3GConcreteOpeningWiringCm.setup_scales_eventual rh grh room column privateRates
      z k zp colEq privateSlack marginBase hclock haux]
    with N hAllow hGeo hEnvWide hSc
  intro valid odd rough u v hu hv hN oddN pos s cg excl
  subst hN
  have : NeZero (u * v) := ⟨pos.ne'⟩
  refine ⟨hEnvWide, ?_⟩
  intro rawMidStep mainOf occurrence ordinal rawNextLeaf CN dfltCN rawTailN rawRsN admit
  have hmask : s.toAdmitted.mask = CofinalMainPoolAdmissionCm.onWord (N := u * v)
      (n := nMain (u * v)) (fields := 1) (B column) excl := s.mask_eq
  have hfieldFits : (rMainPool (u * v) (B column)).depth ≤ s.toAdmitted.fresh := by
    rw [s.fresh_eq]
    exact le_max_right _ _
  have hcapFresh : setupCoinsCap (auxCount column (u * v)) (u * v) ≤ s.toAdmitted.fresh := by
    have h1 := hSc.hbudgetFits
    have h2 : CofinalScheduleBudgetSplitCm.publicBudget k (u * v) ≤ s.toAdmitted.fresh := by
      rw [s.fresh_eq]
      exact le_max_left _ _
    exact h1.trans h2
  have hScrBound : ∀ (y : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)),
      (pfxScreens rh grh y).depth ≤ s.toAdmitted.before := by
    intro y
    rw [s.before_eq]
    exact (CofinalProductionWordDepthCm.prefixes rh cg
      (classEquiv.symm y.1) (fun i => classEquiv.symm (y.2 i))).1
  have hdWidePool : (goldenWidePool (B column) (u * v)
      (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v))).depth ≤
      20 * (u * v).size ^ 37 := by
    unfold goldenWidePool
    rw [fields_depth_eq]
    exact rWidePool_depth_le (B column) (u * v)
      hSc.hpos hSc.h64 (by have := hSc.hdeg2Wide; omega) hSc.hradAux
  -- Step 1: Wide depth bounds (unconditional via `wideBudgetThird` + `reader_depth_bind_reachable`)
  have hWideBefore : ∀ (y : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)),
      (pfxWidePool rh grh column y).depth ≤ s.toAdmitted.before + s.toAdmitted.fresh := by
    intro y
    have hp := pfxWidePool_depth_le rh grh column hSc y (hScrBound y)
    unfold setupCoinsCap at hcapFresh
    omega
  have hWideCombined : ∀ (y : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)),
      ((pfxWidePool rh grh column y).bind fun a =>
        (Wave3GConcreteWideCommutedStageCm.commutedWideStep
          (goldenWidePool (B column) (u * v)
            (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v)))
          (guardedWideMidStep column privateRates s.toAdmitted.fresh rawMidStep y a)
          (fun mm => concreteWideGood rh grh column privateRates margin s.h64 hEnvWide
            (wideBudgetThird column s.toAdmitted.fresh (u * v)) (mainOf y a mm))
          (mainOf y a) occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
          (wideColumns privateRates (u * v))
          (guardedWideNextLeaf column privateRates s.toAdmitted.fresh rawNextLeaf y a)).bind
          fun b => .done (admitOnTail (B privateRates) (ζ privateRates) excl y a ∧ b = true)).depth ≤
        s.toAdmitted.before + s.toAdmitted.fresh := by
    intro y
    let t := wideBudgetThird column s.toAdmitted.fresh (u * v)
    have ht3 : 3 * t ≤ s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v) := by
      dsimp only [t, wideBudgetThird]
      omega
    have hStepDepth : ∀ a : WidePoolOut,
        ((Wave3GConcreteWideCommutedStageCm.commutedWideStep
          (goldenWidePool (B column) (u * v)
            (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v)))
          (guardedWideMidStep column privateRates s.toAdmitted.fresh rawMidStep y a)
          (fun mm => concreteWideGood rh grh column privateRates margin s.h64 hEnvWide t (mainOf y a mm))
          (mainOf y a) occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
          (wideColumns privateRates (u * v))
          (guardedWideNextLeaf column privateRates s.toAdmitted.fresh rawNextLeaf y a)).bind
          fun b => .done (admitOnTail (B privateRates) (ζ privateRates) excl y a ∧ b = true)).depth ≤
          20 * (u * v).size ^ 37 + 3 * t := by
      intro a
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      unfold Wave3GConcreteWideCommutedStageCm.commutedWideStep
      have hOuter := reader_depth_bind_reachable
        (goldenWidePool (B column) (u * v)
          (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v)))
        (fun wOpt =>
          (guardedWideMidStep column privateRates s.toAdmitted.fresh rawMidStep y a).bind fun mm =>
            Wave3GConcreteWideCommutedStageCm.wideAfter
              (concreteWideGood rh grh column privateRates margin s.h64 hEnvWide t (mainOf y a mm))
              (mainOf y a mm) occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
              (FifthOwnRationalPopulation.rationalCutoff (u * v))
              (32 * wideColumns privateRates (u * v))
              (guardedWideNextLeaf column privateRates s.toAdmitted.fresh rawNextLeaf y a mm) wOpt)
        (3 * t)
        (fun wOpt => wOpt = none ∨
          ∃ Q r xs, wideKeepConcrete column (u * v) Q r xs ∧
            wOpt = some (wideMountConcrete rh grh column margin (u * v) Q r xs))
        (fun wOpt hr => fields_reachable (wideKeepConcrete column (u * v))
          (wideMountConcrete rh grh column margin (u * v)) wOpt hr)
        (fun wOpt hwOpt => by
          have hMid := Wave3GConcretePhaseChronologyCm.reader_depth_bind
            (guardedWideMidStep column privateRates s.toAdmitted.fresh rawMidStep y a)
            (fun mm =>
              Wave3GConcreteWideCommutedStageCm.wideAfter
                (concreteWideGood rh grh column privateRates margin s.h64 hEnvWide t (mainOf y a mm))
                (mainOf y a mm) occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
                (FifthOwnRationalPopulation.rationalCutoff (u * v))
                (32 * wideColumns privateRates (u * v))
                (guardedWideNextLeaf column privateRates s.toAdmitted.fresh rawNextLeaf y a mm) wOpt)
            (2 * t)
            (fun mm => by
              unfold Wave3GConcreteWideCommutedStageCm.wideAfter
              split_ifs with hgood
              · rcases hwOpt with rfl | ⟨Q, r, xs, hk, rfl⟩
                · simp [Reader.depth]
                · rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
                  unfold CofinalWideFirstErasureCm.charged
                  have hq := hgood.2 Q r xs hk
                  have hleaf : ∀ outs,
                      ((guardedWideNextLeaf column privateRates s.toAdmitted.fresh rawNextLeaf
                        y a mm (wideMountConcrete rh grh column margin (u * v) Q r xs) outs).bind
                        fun leaf => .done (CofinalWideFirstErasureCm.admittedFailure
                          (mainOf y a mm)
                          (WideMainDemandCm.primes (wideTop (u * v))
                            (FifthOwnRationalPopulation.rationalCutoff (u * v)) (mainOf y a mm))
                          occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
                          (FifthOwnRationalPopulation.rationalCutoff (u * v))
                          (32 * wideColumns privateRates (u * v)) outs leaf)).depth ≤ t := by
                    intro outs
                    rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
                    exact guardDepth_depth_le t (⟨[], [], 0⟩ : CofinalWideFirstErasureCm.Leaf) _
                  have hch := Wave3GConcretePhaseChronologyCm.reader_depth_bind
                    (WideReachedQueueBookCm.reader
                      (wideMountConcrete rh grh column margin (u * v) Q r xs)
                      (WideMainDemandCm.primes (wideTop (u * v))
                        (FifthOwnRationalPopulation.rationalCutoff (u * v)) (mainOf y a mm)))
                    _ t hleaf
                  omega
              · simp [Reader.depth])
          have hmD : (guardedWideMidStep column privateRates s.toAdmitted.fresh rawMidStep y a).depth ≤ t :=
            guardDepth_depth_le t a _
          omega)
      dsimp only at hOuter ⊢
      omega
    have hp := pfxWidePool_depth_le rh grh column hSc y (hScrBound y)
    have htot := Wave3GConcretePhaseChronologyCm.reader_depth_bind
      (pfxWidePool rh grh column y) _ (20 * (u * v).size ^ 37 + 3 * t) hStepDepth
    dsimp only [t] at htot ht3
    unfold setupCoinsCap at hcapFresh ht3
    omega
  -- Step 2: Wide relative mean bound ≤ 1 / 20
  have hDnn : 0 ≤ (IntegerInputScales.D (u * v)) ^ (-IntegerInputScales.B (u * v) / 2 ^ 24) :=
    Real.rpow_nonneg (by linarith [hGeo.1]) _
  have hWideBound : prob (fun x => admit x ∧
      goldenWideShort rh grh column (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh excl
        (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v))
        (guardedWideMidStep column privateRates s.toAdmitted.fresh rawMidStep)
        (fun y a mm => concreteWideGood rh grh column privateRates margin s.h64 hEnvWide
          (wideBudgetThird column s.toAdmitted.fresh (u * v)) (mainOf y a mm))
        mainOf occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
        (wideColumns privateRates (u * v))
        (guardedWideNextLeaf column privateRates s.toAdmitted.fresh rawNextLeaf) x) ≤
      (1 / 20 : ℝ) * prob admit := by
    refine Wave3GConcreteWideCommutedStageCm.commuted_wide_seeded_bound
      (pfxWidePool rh grh column)
      (goldenWidePool (B column) (u * v)
        (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v)))
      (guardedWideMidStep column privateRates s.toAdmitted.fresh rawMidStep)
      (fun y a mm => concreteWideGood rh grh column privateRates margin s.h64 hEnvWide
        (wideBudgetThird column s.toAdmitted.fresh (u * v)) (mainOf y a mm))
      mainOf occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
      (wideColumns privateRates (u * v))
      (guardedWideNextLeaf column privateRates s.toAdmitted.fresh rawNextLeaf)
      (admitOnTail (B privateRates) (ζ privateRates) excl) admit
      hWideBefore hWideCombined
      (fun x hx => admitOnTail_cover rh grh (B column) (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh excl s.toAdmitted.mask hmask hfieldFits _ x hx)
      ?_
    intro y a _
    refine Wave3GConcreteWideCommutedStageCm.commutedWideStep_mean_le _ _ _ _ _ _ _ _ _ _ ?_
    intro mm hg
    obtain ⟨⟨hcols, hinv, hsucc, hfits, hres, hlive, hbad⟩, _⟩ := hg
    exact Wave3GAuxiliaryLossCm.wide_stage_loss s.h64 hEnvWide
      (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh)
      (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v))
      (mainOf y a mm) occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
      (wideColumns privateRates (u * v))
      ⌊(IntegerInputScales.D (u * v)) ^ (IntegerInputScales.B (u * v) / 2 ^ 25)⌋₊
      (guardedWideNextLeaf column privateRates s.toAdmitted.fresh rawNextLeaf y a mm)
      hres hcols hinv hsucc hfits hlive hbad (hAllow le_rfl) hDnn
  -- Step 3: Narrow depth & relative mean bound ≤ 1 / 20 (for ANY `column.descending.length`)
  have hNBefore : ∀ (y : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)),
      (pfxOfTail rh grh (B column)
        (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN) y).depth ≤
        s.toAdmitted.before + (rMainPool (u * v) (B column)).depth +
          narrowTailBudget column s.toAdmitted.fresh (u * v) := by
    intro y
    unfold pfxOfTail
    have h2 : ∀ res, ((rMainPool (u * v) (B column)).bind fun outMain =>
        (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN (res, outMain)).bind
          fun c => .done ((res, outMain), c)).depth ≤
        (rMainPool (u * v) (B column)).depth +
          narrowTailBudget column s.toAdmitted.fresh (u * v) := by
      intro res
      exact Wave3GConcretePhaseChronologyCm.reader_depth_bind (rMainPool (u * v) (B column))
        (fun outMain =>
          (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN (res, outMain)).bind
            fun c => .done ((res, outMain), c))
        (narrowTailBudget column s.toAdmitted.fresh (u * v))
        (fun outMain => by
          rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
          exact guardDepth_depth_le _ dfltCN _)
    have h3 := Wave3GConcretePhaseChronologyCm.reader_depth_bind (pfxScreens rh grh y)
      (fun res => (rMainPool (u * v) (B column)).bind fun outMain =>
        (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN (res, outMain)).bind
          fun c => .done ((res, outMain), c))
      ((rMainPool (u * v) (B column)).depth +
        narrowTailBudget column s.toAdmitted.fresh (u * v)) h2
    have hScr := hScrBound y
    omega
  have hNBeforeFits : ∀ (y : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)),
      (pfxOfTail rh grh (B column)
        (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN) y).depth ≤
        s.toAdmitted.before + s.toAdmitted.fresh := by
    intro y
    have h1 := hNBefore y
    unfold narrowTailBudget at h1
    omega
  have hNCombined : ∀ (y : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)),
      ((pfxOfTail rh grh (B column)
          (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN) y).bind fun a =>
        (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
          (guardedNarrowBandReaders column privateRates s.toAdmitted.fresh rawRsN y a)).bind fun b =>
          .done (admitOnTail (B privateRates) (ζ privateRates) excl y a ∧ b = true)).depth ≤
        s.toAdmitted.before + s.toAdmitted.fresh := by
    intro y
    have hBandCap : ∀ a,
        ((Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
          (guardedNarrowBandReaders column privateRates s.toAdmitted.fresh rawRsN y a)).bind fun b =>
          .done (admitOnTail (B privateRates) (ζ privateRates) excl y a ∧ b = true)).depth ≤
          column.descending.length * narrowBandBudget column s.toAdmitted.fresh (u * v) := by
      intro a
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact Wave3GAuxiliaryLossCm.anyBandMiss_depth column.descending.length _ _
        (fun i => guardBandReader_depth_le _ _ _)
    have htot := Wave3GConcretePhaseChronologyCm.reader_depth_bind
      (pfxOfTail rh grh (B column)
        (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN) y) _ _ hBandCap
    have h1 := hNBefore y
    have hmul : column.descending.length * narrowBandBudget column s.toAdmitted.fresh (u * v) ≤
        s.toAdmitted.fresh - (rMainPool (u * v) (B column)).depth -
          narrowTailBudget column s.toAdmitted.fresh (u * v) := by
      have hle1 : column.descending.length ≤ column.descending.length + 1 := Nat.le_succ _
      calc column.descending.length * narrowBandBudget column s.toAdmitted.fresh (u * v)
          ≤ (column.descending.length + 1) * narrowBandBudget column s.toAdmitted.fresh (u * v) :=
            Nat.mul_le_mul_right _ hle1
        _ ≤ s.toAdmitted.fresh - (rMainPool (u * v) (B column)).depth -
              narrowTailBudget column s.toAdmitted.fresh (u * v) := by
            unfold narrowBandBudget
            exact Nat.mul_div_le _ _
    have htb : narrowTailBudget column s.toAdmitted.fresh (u * v) ≤
        s.toAdmitted.fresh - (rMainPool (u * v) (B column)).depth := by
      unfold narrowTailBudget
      omega
    omega
  have hNarrowBound : prob (fun x => admit x ∧
      goldenNarrowMiss rh grh column (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh column.descending.length excl
        (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN)
        (guardedNarrowBandReaders column privateRates s.toAdmitted.fresh rawRsN) x) ≤
      (1 / 20 : ℝ) * prob admit := by
    refine Wave3GSetupLossCm.conditional_stage_seeded
      (pfxOfTail rh grh (B column)
        (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN))
      (fun y a => Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
        (guardedNarrowBandReaders column privateRates s.toAdmitted.fresh rawRsN y a))
      (admitOnTail (B privateRates) (ζ privateRates) excl)
      (fun _ _ b => b = true) admit
      (goldenNarrowMiss rh grh column (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh column.descending.length excl
        (guardedNarrowTail (N := u * v) column s.toAdmitted.fresh dfltCN rawTailN)
        (guardedNarrowBandReaders column privateRates s.toAdmitted.fresh rawRsN))
      (1 / 20 : ℝ) (by norm_num)
      hNBeforeFits hNCombined
      (fun x hx => admitOnTail_cover rh grh (B column) (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh excl s.toAdmitted.mask hmask hfieldFits _ x hx)
      (fun _ _ h => h)
      ?_
    intro y a _
    have hMean := Wave3GAuxiliaryLossCm.anyBandMiss_mean column.descending.length
      (guardedNarrowBandReaders column privateRates s.toAdmitted.fresh rawRsN y a)
      (narrowBandThreshold column) (narrowBandThreshold_nonneg column)
      (fun i => guardBandReader_mean_le (narrowBandThreshold_nonneg column) _)
    exact hMean.trans (descending_mul_threshold_le column)
  exact Wave3GConcreteAuxAndSparseWiringCm.auxiliary_phase_bound _ _ admit hWideBound hNarrowBound

/-! ### Section 2. Concrete Stage-3 Execution (`wideRun`, `scan1`, `installDemand`, Odd-Narrow, `scan2`) & Rates -/

/-- Lift `NarrowWideFactorMountCm.scanned_none` to `CofinalWinningMixedDriverCm.scan.Exec`
on the driver tape (`found = false`). -/
theorem stage3_scan_exec_none {N : ℕ}
    (m : Store Tape Cell)
    (b : Store NarrowWideFactorMountCm.Base Cell)
    (ws : Store NarrowWideFactorMountCm.Wide Cell)
    (c : Store Compact.Stack Cell)
    (xs : List (WideReachedQueueArchiveCm.Item N)) (B : ℕ)
    (fits : WideReachedFactorPickCm.Fits xs B)
    (same : ∀ i, ws i = b (.inr (.inl i)))
    (actual : ∀ i, c i = NarrowWideFactorMountCm.bank b (Walk.place [] .nil [])
      (NarrowWideFactorMountCm.compactAt i))
    (raw : ws WideReachedMainErasureCm.replyPort =
      (batch WideReachedQueueArchiveCm.Item.raw xs).reverse)
    (hnone : WideReachedFactorPickCm.first xs = none)
    (hView : ∀ p, NarrowWideFactorMountCm.bank b (Walk.place [] .nil []) p =
      m (CofinalWinningMixedDriverCm.factorAt p)) :
    scan.Exec m m (WideReachedFactorReturnCm.inspectFee xs B + 1 + 3) ∧
      found (peek m) = false := by
  have hLoc := NarrowWideFactorMountCm.scanned_none b ws c xs B fits same actual raw hnone
  refine ⟨Wave3GConcreteStages23ExecCm.stage3_scan_exec hLoc hView hView (fun _ _ => rfl), ?_⟩
  unfold found NarrowWideFactorMountCm.found
  have hctx : m (CofinalWinningMixedDriverCm.factorAt (.inr .ctx)) =
      NarrowWideFactorMountCm.bank b (Walk.place [] .nil []) (.inr .ctx) := (hView (.inr .ctx)).symm
  simp only [peek, hctx, NarrowWideFactorMountCm.bank, Walk.place, Sum.elim_inr, Walk.bank,
    TreeIO.tape, List.head?]
  decide

/-- Lift `NarrowWideFactorMountCm.scanned_factor` to `CofinalWinningMixedDriverCm.scan.Exec`,
automatically delivering `found = true`, `BitXHeap.Safe N d.val`, and
`∀ p, mAfter (.inl p) = Compact.output N (some d.val) p`! -/
theorem stage3_scan_exec_factor {N : ℕ}
    (m mAfter : Store Tape Cell)
    (b : Store NarrowWideFactorMountCm.Base Cell)
    (ws : Store NarrowWideFactorMountCm.Wide Cell)
    (j f clock : List Cell)
    (xs : List (WideReachedQueueArchiveCm.Item N)) (B : ℕ)
    (fits : WideReachedFactorPickCm.Fits xs B)
    (same : ∀ i, ws i = b (.inr (.inl i)))
    (actual : ∀ i, Compact.setup (Compact.bin N) j f clock [] [] i =
      NarrowWideFactorMountCm.bank b (Walk.place [] .nil [])
        (NarrowWideFactorMountCm.compactAt i))
    (raw : ws WideReachedMainErasureCm.replyPort =
      (batch WideReachedQueueArchiveCm.Item.raw xs).reverse)
    (d : MainFactorPickCm.Proper N)
    (visible : WideReachedFactorPickCm.first xs = some d)
    (hStart : ∀ p, NarrowWideFactorMountCm.bank b (Walk.place [] .nil []) p =
      m (CofinalWinningMixedDriverCm.factorAt p))
    (hEnd : ∀ p,
      NarrowWideFactorMountCm.bank
        (NarrowWideFactorMountCm.setCompact b (Compact.output N (some d.val)))
        (Walk.place [] (MainFactorPickCm.saved (some d)) []) p =
      mAfter (CofinalWinningMixedDriverCm.factorAt p))
    (hOther : ∀ p, (∀ q, p ≠ CofinalWinningMixedDriverCm.factorAt q) → m p = mAfter p) :
    scan.Exec m mAfter
      (WideReachedFactorReturnCm.inspectFee xs B + 1 +
        (ScheduledPrivateDivisorReturnCm.price N j f clock .nil d.val + 2)) ∧
      found (peek mAfter) = true ∧
      BitXHeap.Safe N d.val ∧
      (∀ p, mAfter (.inl p) = Compact.output N (some d.val) p) := by
  obtain ⟨hLoc, hFoundLoc, hCompLoc⟩ :=
    NarrowWideFactorMountCm.scanned_factor b ws j f clock xs B fits same actual raw d visible
  have hExec := Wave3GConcreteStages23ExecCm.stage3_scan_exec hLoc hStart hEnd hOther
  have hFound : found (peek mAfter) = true := by
    unfold found
    have hPeek : (fun p => peek mAfter (CofinalWinningMixedDriverCm.factorAt p)) =
        peek (NarrowWideFactorMountCm.bank
          (NarrowWideFactorMountCm.setCompact b (Compact.output N (some d.val)))
          (Walk.place [] (MainFactorPickCm.saved (some d)) [])) := by
      funext p
      simp only [peek, ← hEnd p]
    rw [hPeek]
    exact hFoundLoc
  have hPub : ∀ p, mAfter (.inl p) = Compact.output N (some d.val) p := by
    intro p
    have hPort : CofinalWinningMixedDriverCm.factorAt (NarrowWideFactorMountCm.compactAt p) = .inl p :=
      CofinalWinningDriverCm.outputPort p
    rw [← hPort, ← hEnd (NarrowWideFactorMountCm.compactAt p)]
    exact hCompLoc p
  exact ⟨hExec, hFound, d.property, hPub⟩

/-- `Rate a` for `WideReachedFactorReturnCm.inspectFee xs B + 1 + 3` (including `a = 0` when
`xs` has `Rate 0` length and raw-byte size). -/
theorem stage3_scan_work_rate {X : ℕ → Type} {a : ℝ}
    (xs : ∀ N, X N → List (WideReachedQueueArchiveCm.Item N))
    (Bcap : Cost X)
    (rawRate : Rate a (fun N x => (batch WideReachedQueueArchiveCm.Item.raw (xs N x)).length))
    (countRate : Rate a (fun N x => (xs N x).length))
    (bRate : Rate 0 Bcap) :
    Rate a (fun N x => WideReachedFactorReturnCm.inspectFee (xs N x) (Bcap N x) + 1 + 3) := by
  have hWalk : Rate a (fun N x =>
      Walk.price WideReachedFactorPickCm.program (Bcap N x) (xs N x).length) :=
    Walk.price_rate WideReachedFactorPickCm.program bRate countRate
  have hSum := (((Rate.c 4).left rawRate).add hWalk).add ((Rate.c 16).widen rawRate.sign)
  exact hSum.mono (Eventually.of_forall fun N x => by
    dsimp only [WideReachedFactorReturnCm.inspectFee]
    omega)

/-- Concrete builder for `CofinalOddNarrowReachedClockCm.Reach` from the two-pass Odd-Narrow
executions (`NarrowOddHistoryTwoPassCm.first` + `NarrowOddHistoryTwoPassCm.later_reached`). -/
def stage3_narrow_reach_of_two_pass
    (mInst : Store Tape Cell)
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ)
    (j : CorrectedRuntimeBandQueueCm.Job)
    (js : List CorrectedRuntimeBandQueueCm.Job)
    (past front new : List CorrectedPrivateSurveyCm.Public)
    (firstKeys laterKeys provenance size demands : List Cell)
    (beforeMiss afterMiss : Bool)
    {cFirst : List Bool} {wFirst : ℕ}
    (hFirst : NarrowOddHistoryTwoPassCm.first.Exec
      (HistoryDemandEmitCm.surveyState (HistoryOpenedBandCm.state seed c s is j js past front
        firstKeys [] provenance beforeMiss) [] [])
      (NarrowHistoryRollCm.state seed c s is js (past ++ front) new firstKeys laterKeys
        ((BandProgressTapesCm.tagged size demands).reverse ++ provenance) afterMiss)
      cFirst wFirst)
    (hFirstBlank : (NarrowHistoryRollCm.state seed c s is js (past ++ front) new firstKeys laterKeys
      ((BandProgressTapesCm.tagged size demands).reverse ++ provenance) afterMiss)
      (.inl PrivateSeededPairedBandsCm.firstKeyPort) = [])
    {pastEnd frontEnd : List CorrectedPrivateSurveyCm.Public}
    {endKeys endProgress : List Cell} {endBad : Bool}
    {fair : Stream} {cTail : List Bool} {wTail : ℕ}
    (hCover : Draw.Covers fair 0 cFirst)
    (hLaterTrace : NarrowHistoryRollCm.Trace (NarrowOddHistoryCallbackCm.fixed true)
      seed c s is laterKeys js (past ++ front) new []
      ((BandProgressTapesCm.tagged size demands).reverse ++ provenance) false
      pastEnd frontEnd endKeys endProgress endBad (Fair.drop cFirst.length fair) cTail wTail)
    (hReadyEq : NarrowFirstResultHandoffCm.ready
      (NarrowHistoryRollCm.state seed c s is js (past ++ front) new firstKeys laterKeys
        ((BandProgressTapesCm.tagged size demands).reverse ++ provenance) afterMiss) =
      NarrowHistoryRollCm.state seed c s is js (past ++ front) new laterKeys []
        ((BandProgressTapesCm.tagged size demands).reverse ++ provenance) false)
    (hStartOn : ∀ p, NarrowFirstResultHandoffCm.bank
      (HistoryDemandEmitCm.surveyState (HistoryOpenedBandCm.state seed c s is j js past front
        firstKeys [] provenance beforeMiss) [] []) [] p =
      mInst (CofinalOddNarrowRunCm.historyPort p))
    (hOutBlank : ∀ i, CofinalOddNarrowRunCm.resident
      (CofinalOddNarrowRunCm.afterHistory mInst
        (NarrowFirstResultHandoffCm.bank
          (NarrowHistoryRollCm.state seed c s is [] pastEnd frontEnd laterKeys endKeys endProgress endBad)
          ((NarrowHistoryRollCm.state seed c s is js (past ++ front) new firstKeys laterKeys
            ((BandProgressTapesCm.tagged size demands).reverse ++ provenance) afterMiss)
            (.inl PrivateSeededPairedBandsCm.failurePort))))
      (NarrowHistoryResultTransferCm.target i) = []) :
    CofinalOddNarrowReachedClockCm.Reach :=
  let hLater := NarrowOddHistoryTwoPassCm.later_reached hLaterTrace
  { input := mInst
    start := HistoryDemandEmitCm.surveyState (HistoryOpenedBandCm.state seed c s is j js past front
      firstKeys [] provenance beforeMiss) [] []
    first := NarrowHistoryRollCm.state seed c s is js (past ++ front) new firstKeys laterKeys
      ((BandProgressTapesCm.tagged size demands).reverse ++ provenance) afterMiss
    last := NarrowHistoryRollCm.state seed c s is [] pastEnd frontEnd laterKeys endKeys endProgress endBad
    fair := fair
    front := cFirst
    tail := cTail
    frontWork := wFirst
    tailWork := wTail + 1
    began := hFirst
    more := hReadyEq.symm ▸ hLater.1
    cover := hCover
    fresh := hLater.2
    firstBlank := hFirstBlank
    startOn := hStartOn
    outputBlank := hOutBlank }

/-- Clean post-Stage-2 `mPrep` package carrying all Stage-3 Wide + `scan1` + `installDemand` +
Odd-Narrow + `scan2` inputs, yielding the complete Stage-3 execution chain up to `mScan2`. -/
structure PostStage2Stage3Inputs {N : ℕ} (column : Parameters) (margin : ℚ)
    (mPrep : Store Tape Cell) where
  -- Wide billed run inputs
  qWide : Query
  xWide : WideReachedContextCodecCm.Input
  hxN : xWide.row.N = N
  uWide : T
  wideStore : Store WideDirectContextWireCm.Wide Cell
  geometry : wideStore WideDirectContextWireCm.geometryAt =
    tape (WideDirectContextBlockCm.payload xWide uWide)
  archive : wideStore WideDirectContextWireCm.rowsAt =
    tape (WideReachedResidentRowCm.entry xWide.row)
  ready : WideDirectCoefficientCm.Ready (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
    (CofinalWideResidentGeometryCm.physical (wideRates column margin) ⟨xWide, rfl⟩)
  paid : ∀ R, (WideDirectContextBlockCm.mounted (wideRates column margin) xWide).field.Active R →
    WideDirectDescentCm.reportUnit (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
      (CofinalWideResidentGeometryCm.physical (wideRates column margin) ⟨xWide, rfl⟩) *
      LateInternalGatePrices.genus R.child ≤
    CofinalWideResidentGeometryCm.reports (wideRates column margin)
      (⟨xWide, rfl⟩ : CofinalWideResidentGeometryCm.Reached xWide.row.N)
  sourceWide : Store WideMainDemandCm.Base Cell
  mainWide : List (Record xWide.row.N)
  maskWide : Store WideQualifiedMaskCm.Port Cell
  loWide : ℕ
  hiWide : ℕ
  firstLoWide : ℕ
  firstHiWide : ℕ
  KWide : ℕ
  stockWide : hiWide ≤ FifthOwnRationalPopulation.rationalCutoff xWide.row.N
  sourceMainWide : sourceWide CappedPrivateDescendantBatchCm.descendantPort =
    (batch (HistoryDemandSurveyCm.mainFrame firstLoWide firstHiWide) mainWide).reverse
  ctxWide : width (BandLowerDependenciesCm.bounds loWide hiWide) ≤ KWide
  countWide : mainWide.length.size ≤ KWide
  fitMainWide : ∀ a ∈ mainWide,
    width (HistoryDemandSurveyCm.mainFrame firstLoWide firstHiWide a) ≤ KWide ∧
    Survey.wr (HistoryDemandSurveyCm.mainKeys loWide hiWide a) ≤ KWide ∧
    HistoryDemandSurveyCm.mainFee loWide hiWide a ≤ KWide
  fairWide : Stream
  bookWide : WideReachedQueueBookCm.Book
    (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
    (WideMainDemandCm.primes loWide hiWide mainWide)
  coverWide : Draw.Covers fairWide 0 (MainInternalFreshTape.toList _ bookWide)
  mWide : Store Tape Cell
  hWideStart : ∀ i,
    (WideEnumeratedReachedPrefixCm.bank
      (WideEnumeratedContextWireCm.start wideStore xWide
        (WideEnumeratedContextWireCm.saved qWide (wideRates column margin)))
      (WideEnumeratedReachedPrefixCm.vacant
        (WideReachedMainErasureCm.bank
          (WideReachedMainErasureCm.queueStart
            (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
            sourceWide loWide hiWide xWide.row.occurrence xWide.row.ordinal)
          (WideReachedMainErasureCm.exportStart []) maskWide))) i =
    mPrep (CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i)))
  hWideEnd : ∀ i,
    (WideEnumeratedReachedPrefixCm.bank
      (WideEnumeratedContextWireCm.done (wideRates column margin) wideStore xWide
        (WideEnumeratedContextWireCm.saved qWide (wideRates column margin)))
      (WideReachedMainErasureCm.bank
        (WideReachedMainErasureCm.queueEnd
          (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
          sourceWide loWide hiWide xWide.row.occurrence xWide.row.ordinal mainWide
          (WideReachedQueueArchiveCm.items xWide.row.occurrence xWide.row.ordinal
            (WideMainDemandCm.primes loWide hiWide mainWide)
            (WideReachedQueueBookCm.outcome
              (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
              (WideMainDemandCm.primes loWide hiWide mainWide) bookWide)))
        (WideReachedMainErasureCm.exportEnd
          (WideReachedQueueArchiveCm.items xWide.row.occurrence xWide.row.ordinal
            (WideMainDemandCm.primes loWide hiWide mainWide)
            (WideReachedQueueBookCm.outcome
              (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
              (WideMainDemandCm.primes loWide hiWide mainWide) bookWide)))
        maskWide)) i =
    mWide (CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i)))
  hWideOther : ∀ p,
    (∀ i, p ≠ CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))) →
    mPrep p = mWide p
  -- scan1 (no early factor)
  b1 : Store NarrowWideFactorMountCm.Base Cell
  ws1 : Store NarrowWideFactorMountCm.Wide Cell
  c1 : Store Compact.Stack Cell
  xs1 : List (WideReachedQueueArchiveCm.Item N)
  B1 : ℕ
  fits1 : WideReachedFactorPickCm.Fits xs1 B1
  same1 : ∀ i, ws1 i = b1 (.inr (.inl i))
  actual1 : ∀ i, c1 i = NarrowWideFactorMountCm.bank b1 (Walk.place [] .nil [])
    (NarrowWideFactorMountCm.compactAt i)
  raw1 : ws1 WideReachedMainErasureCm.replyPort =
    (batch WideReachedQueueArchiveCm.Item.raw xs1).reverse
  none1 : WideReachedFactorPickCm.first xs1 = none
  hView1 : ∀ p, NarrowWideFactorMountCm.bank b1 (Walk.place [] .nil []) p =
    mWide (CofinalWinningMixedDriverCm.factorAt p)
  -- installDemand (mirrorMain + install)
  loInst : ℕ
  hiInst : ℕ
  roomInst : ℕ
  rsInst : List (WideNarrowReceiptCm.Receipt N)
  maskFree : mWide CofinalPostNarrowRulesCm.maskReceipt = []
  rawInst : (CofinalWidePortsMountCm.write mWide CofinalPostNarrowRulesCm.maskReceipt
    (mWide CofinalPostNarrowRulesCm.historyReceipt)) CofinalWideFirstHistoryCm.rawSource =
    (batch WideNarrowReceiptCm.Receipt.signed rsInst).reverse
  ctxInst : (CofinalWidePortsMountCm.write mWide CofinalPostNarrowRulesCm.maskReceipt
    (mWide CofinalPostNarrowRulesCm.historyReceipt)) CofinalWideFirstHistoryCm.contextSource =
    tape (BandLowerDependenciesCm.bounds loInst hiInst)
  fitInst : ∀ r ∈ rsInst, (WideNarrowHistoryCm.Job.mk loInst hiInst r).room ≤ roomInst
  -- Two-pass Odd-Narrow reach
  narrow : CofinalOddNarrowReachedClockCm.Reach
  hNarrowIn : narrow.input =
    CofinalWideUniformDemandAppendCm.write
      (CofinalWidePortsMountCm.write mWide CofinalPostNarrowRulesCm.maskReceipt
        (mWide CofinalPostNarrowRulesCm.historyReceipt))
      CofinalWideFirstHistoryCm.ledger
      ((WideNarrowHistoryCm.output loInst hiInst rsInst).reverse ++
        (CofinalWidePortsMountCm.write mWide CofinalPostNarrowRulesCm.maskReceipt
          (mWide CofinalPostNarrowRulesCm.historyReceipt)) CofinalWideFirstHistoryCm.ledger)
  -- scan2 (no early factor)
  b2 : Store NarrowWideFactorMountCm.Base Cell
  ws2 : Store NarrowWideFactorMountCm.Wide Cell
  c2 : Store Compact.Stack Cell
  xs2 : List (WideReachedQueueArchiveCm.Item N)
  B2 : ℕ
  fits2 : WideReachedFactorPickCm.Fits xs2 B2
  same2 : ∀ i, ws2 i = b2 (.inr (.inl i))
  actual2 : ∀ i, c2 i = NarrowWideFactorMountCm.bank b2 (Walk.place [] .nil [])
    (NarrowWideFactorMountCm.compactAt i)
  raw2 : ws2 WideReachedMainErasureCm.replyPort =
    (batch WideReachedQueueArchiveCm.Item.raw xs2).reverse
  none2 : WideReachedFactorPickCm.first xs2 = none
  hView2 : ∀ p, NarrowWideFactorMountCm.bank b2 (Walk.place [] .nil []) p =
    (CofinalOddNarrowRunCm.returned narrow.input
      (CofinalOddNarrowReachedClockCm.done narrow))
      (CofinalWinningMixedDriverCm.factorAt p)

/-- Execute the entire Stage-3 pipeline from `mPrep` to `mScan2` (`wideRun` -> `scan1` ->
`mirrorMain` -> `install` -> `CofinalOddNarrowRunCm.block` -> `scan2`) with exact work bills
and fair-stream coverage. -/
theorem stage3_exec_from_mPrep {N : ℕ} (column : Parameters) (margin : ℚ)
    (mPrep : Store Tape Cell)
    (inp : PostStage2Stage3Inputs (N := N) column margin mPrep) :
    let mMir := CofinalWidePortsMountCm.write inp.mWide CofinalPostNarrowRulesCm.maskReceipt
      (inp.mWide CofinalPostNarrowRulesCm.historyReceipt)
    let mInst := CofinalWideUniformDemandAppendCm.write mMir CofinalWideFirstHistoryCm.ledger
      ((WideNarrowHistoryCm.output inp.loInst inp.hiInst inp.rsInst).reverse ++
        mMir CofinalWideFirstHistoryCm.ledger)
    let mNar := CofinalOddNarrowRunCm.returned mInst
      (CofinalOddNarrowReachedClockCm.done inp.narrow)
    let wWide := CofinalWideSharpPrefixRateCm.price (wideRates column margin)
      inp.qWide ⟨inp.xWide, rfl⟩ inp.uWide inp.loWide inp.hiWide
      inp.firstLoWide inp.firstHiWide inp.KWide inp.mainWide
    let wScan1 := WideReachedFactorReturnCm.inspectFee inp.xs1 inp.B1 + 1 + 3
    let wMir := 3 * (inp.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4
    let wInst := CofinalWideUniformDemandAppendCm.cost inp.loInst inp.hiInst inp.roomInst inp.rsInst
    let wScan2 := WideReachedFactorReturnCm.inspectFee inp.xs2 inp.B2 + 1 + 3
    ∃ cWide leftWide,
      MainInternalFreshTape.toList _ inp.bookWide = cWide ++ leftWide ∧
      Draw.Covers inp.fairWide 0 cWide ∧
      wideRun.Exec mPrep inp.mWide cWide wWide ∧
      scan.Exec inp.mWide inp.mWide wScan1 ∧
      found (peek inp.mWide) = false ∧
      mirrorMain.Exec inp.mWide mMir wMir ∧
      install.Exec mMir mInst wInst ∧
      CofinalOddNarrowRunCm.block.Exec mInst mNar
        (inp.narrow.front ++ inp.narrow.tail)
        (CofinalOddNarrowReachedClockCm.work inp.narrow) ∧
      Draw.Covers inp.narrow.fair 0 (inp.narrow.front ++ inp.narrow.tail) ∧
      scan.Exec mNar mNar wScan2 ∧
      found (peek mNar) = false := by
  intro mMir mInst mNar wWide wScan1 wMir wInst wScan2
  obtain ⟨cWide, leftWide, hSplit, hCovW, hWide⟩ :=
    golden_stage3_wideRun_from_billed (wideRates column margin) inp.qWide inp.xWide inp.uWide
      inp.wideStore inp.geometry inp.archive inp.ready inp.paid inp.sourceWide inp.mainWide
      inp.maskWide inp.loWide inp.hiWide inp.firstLoWide inp.firstHiWide inp.KWide
      inp.stockWide inp.sourceMainWide inp.ctxWide inp.countWide inp.fitMainWide
      inp.fairWide inp.bookWide inp.coverWide mPrep inp.mWide
      inp.hWideStart inp.hWideEnd inp.hWideOther
  obtain ⟨hScan1, hFound1⟩ :=
    stage3_scan_exec_none inp.mWide inp.b1 inp.ws1 inp.c1 inp.xs1 inp.B1
      inp.fits1 inp.same1 inp.actual1 inp.raw1 inp.none1 inp.hView1
  have hMir : mirrorMain.Exec inp.mWide mMir wMir :=
    CofinalPostNarrowRulesCm.main_mirrored inp.mWide inp.maskFree
  have hInst : install.Exec mMir mInst wInst :=
    CofinalWideFirstHistoryCm.extended inp.loInst inp.hiInst inp.roomInst inp.rsInst
      mMir inp.rawInst inp.ctxInst inp.fitInst
  obtain ⟨hNar, hCovN⟩ := CofinalOddNarrowReachedClockCm.reached inp.narrow
  have hNar' : CofinalOddNarrowRunCm.block.Exec mInst mNar
      (inp.narrow.front ++ inp.narrow.tail)
      (CofinalOddNarrowReachedClockCm.work inp.narrow) := by
    rw [inp.hNarrowIn] at hNar
    exact hNar
  have hView2' : ∀ p, NarrowWideFactorMountCm.bank inp.b2 (Walk.place [] .nil []) p =
      mNar (CofinalWinningMixedDriverCm.factorAt p) := by
    intro p
    simpa only [mNar, inp.hNarrowIn] using inp.hView2 p
  obtain ⟨hScan2, hFound2⟩ :=
    stage3_scan_exec_none mNar inp.b2 inp.ws2 inp.c2 inp.xs2 inp.B2
      inp.fits2 inp.same2 inp.actual2 inp.raw2 inp.none2 hView2'
  exact ⟨cWide, leftWide, hSplit, hCovW, hWide, hScan1, hFound1, hMir, hInst, hNar', hCovN,
    hScan2, hFound2⟩

/-- Combined Stage-3 rate theorem:
- `wideRun` work has `Rate (2 * B column + margin / 2)`,
- `scan1` and `installDemand` work have `Rate (2 * B column + margin / 2)` (and `Rate 0` when
  their inputs are `Rate 0`),
- `CofinalOddNarrowReachedClockCm.work narrow` and `scan2` have `Rate (2 * B privateRates)`
  (strictly below `CofinalScheduledWinsCm.coefficient k`),
- and the total Stage 1–3 `landingBill` eventually fits `CofinalScheduleBudgetSplitCm.publicBudget k N`. -/
theorem stage3_rates_fit_publicBudget
    {X : ℕ → Type} {target : ℝ} {g : ℕ}
    (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve)
    (hm10000 : (margin : ℝ) ≤ 1 / 10000)
    (genEq : ScheduledNativeClockCm.gen k = g)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k)
    {wStage1 wStage2 : Cost X}
    (r1 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) wStage1)
    (r2 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) wStage2)
    -- Wide prefix inputs
    (qW : ∀ N, X N → Query)
    (zW : ∀ N, X N → CofinalWideResidentGeometryCm.Reached N)
    (seedW : ∀ N, X N → T)
    (mainW : ∀ N, X N → List (Record N))
    (loW hiW firstLoW firstHiW MW : Cost X) (literalW : T)
    (sameQueryW : ∀ N x, (qW N x).N = N)
    (fixedW : ∀ N x,
      PlannedCompactSetupCm.schedulePlan
        (WideEnumeratedContextPlanCm.attach (qW N x) (wideRates column margin)) = literalW)
    (degreeW : ∀ᶠ N : ℕ in atTop, ∀ x,
      (CofinalWideResidentGeometryCm.resident (zW N x)).d =
        ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (wideRates column margin).base) N)
    (heightW : ∀ᶠ N : ℕ in atTop, ∀ x,
      (CofinalWideResidentGeometryCm.resident (zW N x)).S.height =
        AuxiliaryPrintedScales.height (RetimedWideGeometryCm.degreeRate (wideRates column margin).base) N)
    (eligibleW : ∀ᶠ N : ℕ in atTop, ∀ x,
      (WideReachedResidentRowCm.bad (zW N x).input.row).natAbs.size ≤ N.size ^ 3 + 1)
    (archiveW : Rate 0 (fun N x => width (zW N x).input.row.raw))
    (coeffW : Rate 0 (fun N x => (zW N x).input.row.B))
    (heightRateW : Rate 0 (fun N x => (zW N x).input.row.height.size))
    (geoRateW : Rate 0 (fun N x => width (WideDirectContextBlockCm.payload (zW N x).input (seedW N x))))
    (occRateW : Rate 0 (fun N x => (zW N x).input.row.occurrence.size))
    (ordRateW : Rate 0 (fun N x => (zW N x).input.row.ordinal.size))
    (stockW : ∀ᶠ N : ℕ in atTop, ∀ x, hiW N x ≤ FifthOwnRationalPopulation.rationalCutoff N)
    {aMain : ℝ} (haMain : aMain ≤ (B column : ℝ) + (margin : ℝ) / 2)
    (rowsW : Rate aMain (fun N x => (mainW N x).length))
    (frameW : Rate 0 MW)
    (measuredW : ∀ᶠ N : ℕ in atTop, ∀ x,
      width (BandLowerDependenciesCm.bounds (loW N x) (hiW N x)) ≤ MW N x ∧
      (mainW N x).length.size ≤ MW N x ∧
      ∀ y ∈ mainW N x,
        width (HistoryDemandSurveyCm.mainFrame (firstLoW N x) (firstHiW N x) y) ≤ MW N x ∧
        Survey.wr (HistoryDemandSurveyCm.mainKeys (loW N x) (hiW N x) y) ≤ MW N x)
    -- scan1 + installDemand + Odd-Narrow + scan2 inputs
    (xs1 xs2 : ∀ N, X N → List (WideReachedQueueArchiveCm.Item N))
    (B1 B2 : Cost X)
    (raw1Rate : Rate 0 (fun N x => (batch WideReachedQueueArchiveCm.Item.raw (xs1 N x)).length))
    (cnt1Rate : Rate 0 (fun N x => (xs1 N x).length))
    (b1Rate : Rate 0 B1)
    (histLen loI hiI roomI : Cost X)
    (rsI : ∀ N, X N → List (WideNarrowReceiptCm.Receipt N))
    (histRate : Rate 0 histLen)
    (bytesRate : Rate 0 (fun N x => (batch WideNarrowReceiptCm.Receipt.signed (rsI N x)).length))
    (outRate : Rate 0 (fun N x => (WideNarrowHistoryCm.output (loI N x) (hiI N x) (rsI N x)).length))
    (cntIRate : Rate 0 (fun N x => (rsI N x).length))
    (ctxIRate : Rate 0 (fun N x => (tape (BandLowerDependenciesCm.bounds (loI N x) (hiI N x))).length))
    (roomIRate : Rate 0 roomI)
    (reaches : ∀ N, X N → CofinalOddNarrowReachedClockCm.Reach)
    (frontRate : Rate (2 * (B privateRates : ℝ)) (fun N x => (reaches N x).frontWork))
    (tailRate : Rate (2 * (B privateRates : ℝ)) (fun N x => (reaches N x).tailWork))
    (handoffRate : Rate (2 * (B privateRates : ℝ)) (fun N x =>
      CofinalOddNarrowCostCm.handoffFee (reaches N x).first))
    (transferRate : Rate (2 * (B privateRates : ℝ)) (fun N x =>
      CofinalOddNarrowCostCm.finalFee (CofinalOddNarrowReachedClockCm.done (reaches N x))))
    (raw2Rate : Rate 0 (fun N x => (batch WideReachedQueueArchiveCm.Item.raw (xs2 N x)).length))
    (cnt2Rate : Rate 0 (fun N x => (xs2 N x).length))
    (b2Rate : Rate 0 B2) :
    let wWide : Cost X := fun N x =>
      CofinalWideSharpPrefixRateCm.price (wideRates column margin)
        (qW N x) (zW N x) (seedW N x) (loW N x) (hiW N x) (firstLoW N x) (firstHiW N x)
        (MW N x) (mainW N x)
    let wScan1 : Cost X := fun N x =>
      WideReachedFactorReturnCm.inspectFee (xs1 N x) (B1 N x) + 1 + 3
    let wInst : Cost X := fun N x =>
      (3 * histLen N x + 4) + 1 +
        CofinalWideUniformDemandAppendCm.cost (loI N x) (hiI N x) (roomI N x) (rsI N x)
    let wNar : Cost X := fun N x => CofinalOddNarrowReachedClockCm.work (reaches N x)
    let wScan2 : Cost X := fun N x =>
      WideReachedFactorReturnCm.inspectFee (xs2 N x) (B2 N x) + 1 + 3
    let bMax := max (2 * (B column : ℝ) + (margin : ℝ) / 2) (2 * (B privateRates : ℝ))
    Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) wWide ∧
    Rate 0 wScan1 ∧
    Rate 0 wInst ∧
    Rate (2 * (B privateRates : ℝ)) wNar ∧
    Rate 0 wScan2 ∧
    bMax < CofinalScheduledWinsCm.coefficient k ∧
    (∀ᶠ N : ℕ in atTop, ∀ x : X N,
      Wave3GConcreteRunsFromLandingCm.landingBill N
        (Wave3GConcretePrivMaxRateCm.sourceEnvelope k N)
        (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k N)
        (wStage1 N x + wStage2 N x + wWide N x + wScan1 N x +
          (wInst N x + wNar N x) + wScan2 N x) ≤
        CofinalScheduleBudgetSplitCm.publicBudget k N) := by
  intro wWide wScan1 wInst wNar wScan2 bMax
  have rWide : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) wWide :=
    Wave3GConcreteStages23ExecCm.stage3_wide_prefix_rate_room room column margin mp hm10000 colEq
      haMain qW zW seedW mainW loW hiW firstLoW firstHiW MW literalW
      sameQueryW fixedW degreeW heightW eligibleW archiveW coeffW heightRateW geoRateW
      occRateW ordRateW stockW rowsW frameW measuredW
  have rScan1_0 : Rate 0 wScan1 := stage3_scan_work_rate xs1 B1 raw1Rate cnt1Rate b1Rate
  have rInst_0 : Rate 0 wInst :=
    Wave3GConcreteStages23ExecCm.stage3_installDemand_work_rate histLen loI hiI roomI rsI
      histRate bytesRate outRate cntIRate ctxIRate roomIRate
  have rNar : Rate (2 * (B privateRates : ℝ)) wNar :=
    CofinalOddNarrowReachedClockCm.rate reaches frontRate tailRate handoffRate transferRate
  have rScan2_0 : Rate 0 wScan2 := stage3_scan_work_rate xs2 B2 raw2Rate cnt2Rate b2Rate
  have hColPos : 0 ≤ 2 * (B column : ℝ) + (margin : ℝ) / 2 := rWide.sign
  have hPrivPos : 0 ≤ 2 * (B privateRates : ℝ) := rNar.sign
  have rScan1 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) wScan1 := rScan1_0.widen hColPos
  have rInstNar : Rate (2 * (B privateRates : ℝ)) (fun N x => wInst N x + wNar N x) :=
    (rInst_0.widen hPrivPos).add rNar
  have rScan2 : Rate (2 * (B privateRates : ℝ)) wScan2 := rScan2_0.widen hPrivPos
  obtain ⟨hbMaxLt, _, hFits⟩ :=
    golden_stages23_rates_fit_publicBudget room column privateRates z margin k
      zp zSmall mp mr genEq colEq privateSlack marginBase hclock
      r1 r2 rWide rScan1 rInstNar rScan2
  exact ⟨rWide, rScan1_0, rInst_0, rNar, rScan2_0, hbMaxLt, hFits⟩

/-! ### Section 3. Post-Narrow Mixed Store Ready for Stage 4, Concrete Quota & Fibre Invariance -/

/-- Store after `CofinalPostNarrowMultiRulesCm.block` writes the compiled Narrow rules. -/
def afterNarrowRules (mScan2 : Store Tape Cell) (base : ℕ)
    (first later : List ReachedNarrowMultiRuleFramesCm.Multi) : Store Tape Cell :=
  CofinalWidePortsMountCm.write mScan2 CofinalPostNarrowRulesCm.narrowAt
    (OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree
      (ReachedNarrowMultiRuleFramesCm.rules base (first ++ later)))

/-- Store after `CofinalPostNarrowRecipeSlotsCm.block` writes the recipe slot tokens. -/
def afterNarrowRecipes (mScan2 : Store Tape Cell) (base : ℕ)
    (first later : List ReachedNarrowMultiRuleFramesCm.Multi) (acceptedCount : ℕ) : Store Tape Cell :=
  CofinalWidePortsMountCm.write (afterNarrowRules mScan2 base first later)
    CofinalPostNarrowRecipeSlotsCm.recipeSource
    (CofinalPostNarrowRecipeSlotsCm.recipeTokens acceptedCount)

/-- Connect `mScan2` directly to `CofinalWideFirstMixedCm.mixed.Exec mScan2 mMix wMix` by
chaining `CofinalPostNarrowMultiRulesCm.reached`, `CofinalPostNarrowRecipeSlotsCm.reached`,
`CofinalPostNarrowRulesCm.wide_mirrored`, and `CofinalNativeMixedReachedCm.mixed` (which
internally invokes `CofinalPostNarrowArchiveCm.reached` and `CofinalPostNarrowProbeBooksCm.reached`). -/
theorem stage3_postNarrow_mixed_exec {N n : ℕ}
    (mScan2 : Store Tape Cell)
    (lo hi base room : ℕ) (key : T)
    (first later : List ReachedNarrowMultiRuleFramesCm.Multi)
    {outs : List (MainInternalChildLoop.Outcome N (RoughInitializedSetupPacket.Accepted n))}
    {rows : List T}
    (cursor : mScan2 CofinalWidePortsMountCm.mainCursor =
      tape (CappedPrivateDescendantWalkCm.context N lo hi key base))
    (firstRead : CofinalPostNarrowRulesCm.bandView mScan2 PrivateSeededPairedBandsCm.firstKeyPort =
      (ReachedNarrowMultiRuleFramesCm.certificates first).reverse)
    (laterRead : CofinalPostNarrowRulesCm.bandView mScan2 PrivateSeededPairedBandsCm.laterKeyPort =
      (ReachedNarrowMultiRuleFramesCm.certificates later).reverse)
    (fitRules : ReachedNarrowMultiRuleFramesCm.Fits room base (first ++ later))
    (rulesFree : mScan2 CofinalPostNarrowRulesCm.narrowAt = [])
    (accepted : List.Forall₂ (BitYSetup.Field.OutcomeR N (BitYSetup.Field.Strong n)) outs rows)
    (archiveRead : afterNarrowRules mScan2 base first later CofinalPostNarrowRecipeSlotsCm.groupedArchive =
      FieldArchiveDecodeCm.archive (rows.map NarrowAcceptedOrdinalCm.raw))
    (recipeFree : afterNarrowRules mScan2 base first later CofinalPostNarrowRecipeSlotsCm.recipeSource = [])
    (widths : ∀ r ∈ rows, width (NarrowAcceptedOrdinalCm.raw r) ≤ room)
    (fitSlots : ∀ j, 1 ≤ j → j ≤ 1 + (AcceptedFieldArchiveCm.accepted outs).length →
      CofinalRecipeSlotFramesCm.numeric room j)
    (wideFree : afterNarrowRecipes mScan2 base first later (AcceptedFieldArchiveCm.accepted outs).length
      CofinalPostNarrowRulesCm.wideAt = [])
    (big : 1 < N) (limit : ℕ)
    (snap : CofinalMixedCoreLiveCm.Snapshot N
      (CofinalNativeMixedReachedCm.mirrored
        (afterNarrowRecipes mScan2 base first later (AcceptedFieldArchiveCm.accepted outs).length)))
    (sized : CofinalMixedCoreLiveCm.SurveyFit snap limit)
    (ma : CofinalWinningMixedCm.FieldTrace N
      (CofinalNativeMixedReachedCm.mirrored
        (afterNarrowRecipes mScan2 base first later (AcceptedFieldArchiveCm.accepted outs).length)) .main)
    (wi : CofinalWinningMixedCm.FieldTrace N
      (CofinalNativeMixedReachedCm.mirrored
        (afterNarrowRecipes mScan2 base first later (AcceptedFieldArchiveCm.accepted outs).length)) .wide)
    (na : CofinalWinningMixedCm.FieldTrace N
      (CofinalNativeMixedReachedCm.mirrored
        (afterNarrowRecipes mScan2 base first later (AcceptedFieldArchiveCm.accepted outs).length)) .narrow) :
    ∃ (a b c : T) (cp : na.AcceptedRows c) (wMix : ℕ),
      ma.AcceptedRows a ∧ wi.AcceptedRows b ∧
      let u := CofinalMixedCoreLiveCm.snapshotInput snap ma wi na a b c cp
      let fields := CofinalWinningMixedCm.store
        (CofinalNativeMixedReachedCm.mirrored
          (afterNarrowRecipes mScan2 base first later (AcceptedFieldArchiveCm.accepted outs).length))
        (CofinalMixedCoreLiveCm.readyFields ma wi na a b c) (fun _ => [])
      let out := CofinalMixedInstallExecCm.installed fields u
      CofinalWideFirstMixedCm.mixed.Exec mScan2 (fun p => out (.inl p)) wMix := by
  obtain ⟨wRules, hRules⟩ :=
    CofinalPostNarrowMultiRulesCm.reached mScan2 N lo hi base room key first later
      cursor firstRead laterRead fitRules rulesFree
  obtain ⟨wSlots, hSlots⟩ :=
    CofinalPostNarrowRecipeSlotsCm.reached (afterNarrowRules mScan2 base first later) room
      accepted archiveRead recipeFree widths fitSlots
  have hFront : (CofinalPostNarrowMultiRulesCm.block.seq CofinalPostNarrowRecipeSlotsCm.block).Exec
      mScan2 (afterNarrowRecipes mScan2 base first later (AcceptedFieldArchiveCm.accepted outs).length)
      (wRules + 1 + wSlots) :=
    hRules.seq hSlots
  obtain ⟨a, b, c, cp, work, ha, hb, hMix⟩ :=
    CofinalNativeMixedReachedCm.mixed hFront wideFree big limit snap sized ma wi na
  exact ⟨a, b, c, cp, _, ha, hb, hMix⟩

/-- Concrete quota, non-short tag, and no-Narrow-miss guarantee under `¬ concreteAuxBad`,
automatically unpacking the guarded depth/mean wrappers! -/
theorem stage3_concrete_quota_and_no_miss
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v kFam : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (margin : ℚ) (before fresh : ℕ)
    (large : 64 ≤ (u * v).size) (env : 0 < FifthIncoming.envSize (MWide (B column) (u * v)))
    (excl : PhysicalRootedLaw.Tape → Wave3GPrivateTenMask.Mask (u * v))
    (rawMidStep : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → Reader WidePoolOut)
    (mainOf : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → WidePoolOut → List (Record (u * v)))
    (occurrence ordinal : ℕ)
    (rawNextLeaf : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → WidePoolOut → RelaxedDispatchCm.Mount (u * v) →
      List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word) →
      Reader CofinalWideFirstErasureCm.Leaf)
    {CN : Type} (dfltCN : CN)
    (rawTailN : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw → Reader CN)
    (rawRsN : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN →
      Fin column.descending.length → Reader Bool)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh))
    (hnot : ¬ concreteAuxBad rh grh column privateRates margin before fresh large env excl
      rawMidStep mainOf occurrence ordinal rawNextLeaf dfltCN rawTailN rawRsN x)
    (a : WidePoolOut) (mid1 : List Bool)
    (hpfx : (pfxWidePool rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) = some (a, mid1))
    (hadmitA : admitOnTail (B privateRates) (ζ privateRates) excl (x.1, x.2.1) a)
    (c : RelaxedDispatchCm.Mount (u * v)) (mid2 : List Bool)
    (hwide : (goldenWidePool (B column) (u * v)
      (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v))).read mid1 =
      some (some c, mid2))
    (mm : WidePoolOut) (mid3 : List Bool)
    (hMidDepth : (rawMidStep (x.1, x.2.1) a).depth ≤ wideBudgetThird column fresh (u * v))
    (hmid : (rawMidStep (x.1, x.2.1) a).read mid2 = some (mm, mid3))
    (hgood : concreteWideGood rh grh column privateRates margin large env
      (wideBudgetThird column fresh (u * v)) (mainOf (x.1, x.2.1) a mm))
    (outs : List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word))
    (mid4 : List Bool)
    (hqueue : (WideReachedQueueBookCm.reader c
      (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v))
        (mainOf (x.1, x.2.1) a mm))).read mid3 = some (outs, mid4))
    (F : NativeMixedLedger.Family (u * v) kFam) (f : T)
    (l : Ledger (u * v)) (caps : PrivateMixedRationalTailCm.Caps) (budget q : ℕ)
    (positive : 0 < q) (seed : ZMod (u * v))
    (slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F f))
    (fair : Stream) (cursor : ℕ)
    (narrowCerts : List PrivateCompletionMaskCm.Certificate)
    (report : List Bool) (rem : List Bool)
    (hLeafDepth : (rawNextLeaf (x.1, x.2.1) a mm c outs).depth ≤ wideBudgetThird column fresh (u * v))
    (hnext : (rawNextLeaf (x.1, x.2.1) a mm c outs).read mid4 =
      some (⟨narrowCerts, report, l.count⟩, rem))
    (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN)
    (midN : List Bool)
    (hTailDepth : ∀ p, (rawTailN p).depth ≤ narrowTailBudget column fresh (u * v))
    (hpfxN : (pfxOfTail rh grh (B column) rawTailN (x.1, x.2.1)).read (List.ofFn x.2.2) =
      some (aN, midN))
    (hadmitN : admitOnTail (B privateRates) (ζ privateRates) excl (x.1, x.2.1) aN)
    (hBandDepth : ∀ i : Fin column.descending.length,
      (rawRsN (x.1, x.2.1) aN i).depth ≤ narrowBandBudget column fresh (u * v))
    (hBandMean : ∀ i : Fin column.descending.length,
      (rawRsN (x.1, x.2.1) aN i).mean (fun b => indicator (b = true)) ≤ narrowBandThreshold column)
    (hNLen : (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
      (rawRsN (x.1, x.2.1) aN)).depth ≤ midN.length)
    (hMissLatch : ∀ remMiss,
      (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length (rawRsN (x.1, x.2.1) aN)).read midN =
        some (false, remMiss) → ¬ LaterBandTargetLatchCm.missed report)
    (out : Store PrivateMixedDriverTailCm.Tape Cell)
    (tag : out PrivateMixedDriverTailCm.tagAt =
      [(chosen l caps budget q positive seed slots fair cursor).tag])
    (price : q ≤ 32 * wideColumns privateRates (u * v))
    (complete : ∀ p ∈ (CappedPrivateDescendantDemandCm.requests (wideLower column (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) (mainOf (x.1, x.2.1) a mm)).flatten,
      p ≤ wideTop (u * v) → PrivateCompletionMaskCm.covered narrowCerts p = true)
    (noFactor : ¬ WideReachedQueueBookCm.foundFactor outs)
    {beforeMask model : Store WideQualifiedMaskCm.Port Cell} {liveWork modelWork : ℕ}
    (erased : WideErasureUseCm.block.Exec beforeMask l.resident.erasure liveWork)
    (measured : WideErasureUseCm.block.Exec beforeMask model modelWork)
    (mask : model WideQualifiedMaskCm.maskPort = BitTape.bits
      (SuccessfulDescendantMaskCm.mask (mainOf (x.1, x.2.1) a mm)
        (WideCompletionGateCm.qualified report
          (CofinalWideFirstErasureCm.wideCerts
            (WideMainDemandCm.primes (wideTop (u * v))
              (FifthOwnRationalPopulation.rationalCutoff (u * v)) (mainOf (x.1, x.2.1) a mm))
            occurrence ordinal outs)
          narrowCerts)
        (wideLower column (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)))) :
    out PrivateMixedDriverTailCm.tagAt ≠ [Exit.short.tag] ∧
    32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ l.count ∧
    ¬ LaterBandTargetLatchCm.missed report := by
  have hmidG : (guardedWideMidStep column privateRates fresh rawMidStep (x.1, x.2.1) a).read mid2 =
      some (mm, mid3) := by
    unfold guardedWideMidStep
    rw [guardDepth_eq hMidDepth]
    exact hmid
  have hnextG : (guardedWideNextLeaf column privateRates fresh rawNextLeaf (x.1, x.2.1) a mm c outs).read
      mid4 = some (⟨narrowCerts, report, l.count⟩, rem) := by
    unfold guardedWideNextLeaf
    rw [guardDepth_eq hLeafDepth]
    exact hnext
  have hTailEq : guardedNarrowTail (N := u * v) column fresh dfltCN rawTailN = rawTailN := by
    funext p
    unfold guardedNarrowTail
    exact guardDepth_eq (hTailDepth p)
  have hRsEq : guardedNarrowBandReaders column privateRates fresh rawRsN (x.1, x.2.1) aN =
      rawRsN (x.1, x.2.1) aN := by
    funext i
    unfold guardedNarrowBandReaders
    exact guardBandReader_eq (hBandDepth i) (hBandMean i)
  have hpfxNG : (pfxOfTail rh grh (B column)
      (guardedNarrowTail (N := u * v) column fresh dfltCN rawTailN)
      (x.1, x.2.1)).read (List.ofFn x.2.2) = some (aN, midN) := by
    rw [hTailEq]; exact hpfxN
  have hNLenG : (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
      (guardedNarrowBandReaders column privateRates fresh rawRsN (x.1, x.2.1) aN)).depth ≤
      midN.length := by
    rw [hRsEq]; exact hNLen
  have hMissLatchG : ∀ remMiss,
      (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
        (guardedNarrowBandReaders column privateRates fresh rawRsN (x.1, x.2.1) aN)).read midN =
        some (false, remMiss) → ¬ LaterBandTargetLatchCm.missed report := by
    rw [hRsEq]; exact hMissLatch
  exact golden_stage3_quota_and_no_miss rh grh column privateRates before fresh
    column.descending.length excl
    (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v))
    (guardedWideMidStep column privateRates fresh rawMidStep)
    (fun y a mm => concreteWideGood rh grh column privateRates margin large env
      (wideBudgetThird column fresh (u * v)) (mainOf y a mm))
    mainOf occurrence ordinal (wideLower column (u * v)) (wideTop (u * v))
    (guardedWideNextLeaf column privateRates fresh rawNextLeaf)
    (guardedNarrowTail (N := u * v) column fresh dfltCN rawTailN)
    (guardedNarrowBandReaders column privateRates fresh rawRsN)
    x hnot a mid1 hpfx hadmitA c mid2 hwide mm mid3 hmidG hgood outs mid4 hqueue
    F f l caps budget q positive seed slots fair cursor narrowCerts report rem hnextG
    aN midN hpfxNG hadmitN hNLenG hMissLatchG out tag price complete noFactor
    erased measured mask

/-- Stage-3 CRT fibre invariance across `t : Fibre start (endpointClasses start draws)`:
every fibre member `t` shares the exact same post-screen suffix `afterA`, the same Main reader,
the same Stage-3 coins `(cWide, cNar)` (when replayed on the same public shells/rules/probes/mask),
`ReachedNarrowCRTPublicCm.Common reference ledger`, identical unread coin cursor entering Stage 4,
and trimmed CRT alignment. -/
theorem stage3_fibre_invariance
    {u v rawLen k base cap : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (start : Classes u v) (draws : Fin rawLen → Classes u v)
    (a afterA : List Bool) (hA : CofinalPrivateHistoryPlanCm.History)
    (hreadA : (CofinalIdealPrivatePrefixCm.screens rh cg
      (classEquiv.symm start) (fun i => classEquiv.symm (draws i))
      CofinalPrivateHistoryPlanCm.empty).read a = some (.complete hA, afterA))
    (hunit : IsUnit ((canonical start).norm : RamifiedTranslation.A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      start * T ^ 2 = start * (draws i) ^ 2 →
      IsUnit ((canonical T).norm : RamifiedTranslation.A u v))
    (lo hi : ℕ) (c : RetimedMainCallbackCm.Plan (u * v))
    (s : BitTape.Private.Entry.Setting k (u * v))
    (xsA : List (CappedPrivateDescendantSlotCm.Row (u * v)))
    (hCapA : xsA.map (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap)
    (reference : Ledger (u * v)) (commonFair : Stream) (commonCursor : ℕ)
    (flags : List Bool)
    (cWideRef cNarRef : List Bool)
    (t : Fibre start (endpointClasses start draws))
    (ledger : Ledger (u * v))
    (cWideT cNarT : List Bool)
    (hcWide : cWideT = cWideRef)
    (hcNar : cNarT = cNarRef)
    (mainField : reference.windows.field = ledger.windows.field)
    (mainRows : ReachedNarrowCRTMainTranscriptCm.observed reference.original =
      ReachedNarrowCRTMainTranscriptCm.observed ledger.original)
    (mask : reference.resident.erasure WideQualifiedMaskCm.maskPort =
      ledger.resident.erasure WideQualifiedMaskCm.maskPort)
    (rules : WideCompletionGateCm.eligible reference.report reference.resident.wide ++
        reference.resident.narrow =
      WideCompletionGateCm.eligible ledger.report ledger.resident.wide ++
        ledger.resident.narrow)
    (probes : reference.resident.probes.tree = ledger.resident.probes.tree)
    (fair : Stream) (cursor : ℕ)
    (suffix : Fair.drop cursor fair = Fair.drop commonCursor commonFair)
    {ss : List (ReachedRow (u * v))}
    (src : Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t base cap ss)
    (sameFlags : src.flags = flags)
    (hsub : ledger.original.Sublist ss) :
    (∃ hT,
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (classEquiv.symm start) (fun i => classEquiv.symm (t i).val)
        CofinalPrivateHistoryPlanCm.empty).read a = some (.complete hT, afterA) ∧
      ReachedNarrowCRTPrivatePrefixCm.observed hT =
        ReachedNarrowCRTPrivatePrefixCm.observed hA ∧
      (∀ i : Fin rawLen, ∃ r : ReachedCRTCompactCm.Captured start t, r.slot = i) ∧
      ∀ (xsT : List (CappedPrivateDescendantSlotCm.Row (u * v))),
        xsT.map (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap →
        List.Forall₂ ReachedNarrowCRTMainTranscriptCm.PublicRow xsA xsT ∧
        MainJoinedSignedDriverCm.readRows c s lo hi 0 xsA =
          MainJoinedSignedDriverCm.readRows c s lo hi 0 xsT) ∧
    (cWideT = cWideRef ∧ cNarT = cNarRef) ∧
    ReachedNarrowCRTPublicCm.Common reference ledger ∧
    Draw.Covers fair cursor
      (DescendantExpandedSparseCm.sparseCoins reference.records reference.count
        commonFair commonCursor) ∧
    Nonempty (ReachedNarrowCRTSelectionCm.Aligned start t
      (ReachedNarrowCRTCappedAlignmentCm.sharedAddress base cap flags) ledger) ∧
    (∀ r ∈ ledger.origins, ∃ i ∈ (Finset.univ : Finset (Fin rawLen)),
      i.val = ReachedNarrowCRTCappedAlignmentCm.sharedAddress base cap flags r.index) := by
  obtain ⟨hMain, hCom, hCov, hAl, hPres⟩ :=
    golden_stages23_fibre_replay rh cg start draws a afterA hA hreadA hunit hnoEarlySlot
      lo hi c s xsA hCapA reference commonFair commonCursor flags t ledger
      mainField mainRows mask rules probes fair cursor suffix src sameFlags hsub
  exact ⟨hMain, ⟨hcWide, hcNar⟩, hCom, hCov, hAl, hPres⟩

end Wave3GConcreteGoldenStage3InstCm

#print axioms Wave3GConcreteGoldenStage3InstCm.wideDegEq
#print axioms Wave3GConcreteGoldenStage3InstCm.wideEnvPos_eventual
#print axioms Wave3GConcreteGoldenStage3InstCm.trimmedMain_wideGoodGuarded_eventual
#print axioms Wave3GConcreteGoldenStage3InstCm.trimmedMain_allTrue_wideGoodGuarded_eventual
#print axioms Wave3GConcreteGoldenStage3InstCm.guardDepth_depth_le
#print axioms Wave3GConcreteGoldenStage3InstCm.guardDepth_eq
#print axioms Wave3GConcreteGoldenStage3InstCm.guardBandReader_depth_le
#print axioms Wave3GConcreteGoldenStage3InstCm.guardBandReader_mean_le
#print axioms Wave3GConcreteGoldenStage3InstCm.guardBandReader_eq
#print axioms Wave3GConcreteGoldenStage3InstCm.reader_depth_bind_reachable
#print axioms Wave3GConcreteGoldenStage3InstCm.fields_reachable
#print axioms Wave3GConcreteGoldenStage3InstCm.fields_depth_eq
#print axioms Wave3GConcreteGoldenStage3InstCm.narrowBandThreshold_nonneg
#print axioms Wave3GConcreteGoldenStage3InstCm.descending_mul_threshold_le
#print axioms Wave3GConcreteGoldenStage3InstCm.narrow_band_mean_le_threshold_eventual
#print axioms Wave3GConcreteGoldenStage3InstCm.concreteAuxBad_room_eventual
#print axioms Wave3GConcreteGoldenStage3InstCm.stage3_scan_exec_none
#print axioms Wave3GConcreteGoldenStage3InstCm.stage3_scan_exec_factor
#print axioms Wave3GConcreteGoldenStage3InstCm.stage3_scan_work_rate
#print axioms Wave3GConcreteGoldenStage3InstCm.stage3_narrow_reach_of_two_pass
#print axioms Wave3GConcreteGoldenStage3InstCm.stage3_exec_from_mPrep
#print axioms Wave3GConcreteGoldenStage3InstCm.stage3_rates_fit_publicBudget
#print axioms Wave3GConcreteGoldenStage3InstCm.stage3_postNarrow_mixed_exec
#print axioms Wave3GConcreteGoldenStage3InstCm.stage3_concrete_quota_and_no_miss
#print axioms Wave3GConcreteGoldenStage3InstCm.stage3_fibre_invariance
