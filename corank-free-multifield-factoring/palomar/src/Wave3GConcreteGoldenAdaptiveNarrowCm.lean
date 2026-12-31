/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenOddNarrowLossCm
public import Wave3GConcreteGoldenOddNarrowBandExecCm
public import Wave3GConcreteGoldenPhysReadersCm
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Adaptive Multi-Band Odd-Narrow Reader, Union-Bound Expectation, `PhysicalStage34Readers`
Mounting, and Exact `buildConcreteTwoPassOddNarrow` Synchronization
(`Wave3GConcreteGoldenAdaptiveNarrowCm`):

1. **Adaptive Multi-Band Chain (`readAdaptiveBandsFrom`, `adaptiveNarrowOfStep`, `adaptiveNarrowReader`)**:
   - Chains Bands `0 .. m - 1` (`m = column.descending.length`) **adaptively** via `Reader.bind`,
     threading the accumulated `(pastItems, frontItems)` (`([], [])` at Band 0, then
     `(pastItems ++ frontItems, out.items)` at each subsequent band) identically to
     `LaterBandChain` and `Wave3GConcreteGoldenOddNarrowBandExecCm.buildConcreteTwoPassOddNarrow`!
2. **Simultaneous Unconditional Depth Bounds (`adaptiveBandDepthCap`)**:
   - `(adaptiveNarrowReader ...).depth ≤ m * adaptiveBandDepthCap column fresh (u * v)`
     `≤ m * concreteBandDepthCap column fresh (u * v)`, fitting simultaneously inside
     `narrowBandBudget column fresh (u * v)`, `narrowSummaryCap column fresh (u * v)`, and
     `wideBudgetThird column fresh (u * v)` with ZERO side hypotheses!
3. **Adaptive Multi-Band Union-Bound Mean Theorem**:
   - By `Reader.bind` expectation induction across `m` adaptive steps,
     `(adaptiveNarrowReader ...).mean (fun out => indicator (missed out.report = true))`
     `≤ (m : ℝ) * ((2 ^ (64 * (u * v).size) : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss (u * v)`
     `≤ narrowBandThreshold40 column` (`1 / (40 * (m + 1))`) eventually for all `column`!
4. **Slot-Zero `PhysicalStage34Readers` Mounting (`adaptiveSummaryReader`, `adaptiveBandReaders`,
   `adaptiveNarrowLeafReader`, `adaptivePhysReaders`)**:
   - `adaptiveBandReaders _ aN i := if i.val = 0 then (adaptiveNarrowReader ...).bind (fun out => .done (missed out.report)) else .done false`
   - Proves exact `Reader Bool` identity
     `anyBandMiss m (adaptiveBandReaders ... y aN) = (adaptiveNarrowReader ...).bind (fun out => .done (missed out.report))`,
     so `anyBandMiss = some (false, rem) → missed out.report = false ∧ rem = midS`,
     `∀ i, (adaptiveBandReaders ... y aN i).depth ≤ narrowBandBudget`, and
     `∀ i, (adaptiveBandReaders ... y aN i).mean (indicator (· = true)) ≤ narrowBandThreshold40 column`!
5. **Step-for-Step Synchronization with `LaterBandChain` & `buildConcreteTwoPassOddNarrow`**:
   - Both forward (`buildTwoPass_of_adaptiveNarrowRead`) and backward
     (`adaptiveNarrowOfStep_matches_twoPass`) bridges matching `d.front ++ d.back`,
     `d.firstMulti`, `d.laterMulti`, `d.pastEnd`, `d.frontEnd`, `out.report`, `out.narrowCerts`,
     and `(d.firstBad || d.endBad) = missed out.report`! -/
noncomputable section
namespace Wave3GConcreteGoldenAdaptiveNarrowCm

open Filter Real BitTape BitXCode BitYBackend BitTape.Packing
open TreeIO (tape width)
open FairStoppedSuffix FairStoppedSuffix.Reader
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open RationalBandSpecsCm (value)
open CofinalGeneratedRoomCm (Room)
open ScheduledNativeClockCm (gen)
open CofinalScheduledWinsCm (coefficient)
open CofinalScheduleBudgetSplitCm (publicBudget)
open KalaiCompositeRow (Classes)
open Wave3GPrivateTenCenteredVisit (raw)
open PrivateVirtualUniform (indicator)
open CofinalIdealWinningFloorCm (Seeded)
open CappedPrivateDescendantDemandCm (Record)
open CorrectedPrivateSurveyCm (Public)
open CorrectedRuntimeBandQueueCm (Job)
open PrivateCompletionMaskCm (Certificate)
open ReachedNarrowMultiRuleFramesCm (Multi certificates)
open LaterBandTargetLatchCm (latch missed)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open PrivateMixedDriverTailCm (Ledger)
open CofinalWinningDriverCm (Tape)
open CofinalOddNarrowRunCm (historyPort narrowPort returned afterHistory resident)
open NarrowHistoryResultTransferCm (target)
open AuxiliaryPrintedScales (alphabet)
open Coppersmith (kappa_u kappa_u_pos eta_copp b_copp_pos)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain auxCount setupCoinsCap probeFuel rMainPool pfxScreens pfxOfTail SetupScales)
open Wave3GConcreteGoldenStages23Cm (WidePoolOut)
open Wave3GConcreteGoldenStage3InstCm
  (wideBudgetThird narrowTailBudget narrowBandBudget guardDepth guardDepth_depth_le guardDepth_eq)
open Wave3GConcreteGoldenStage4InstCm (sparseTailBudget emptyLedger)
open Wave3GConcreteGoldenOddNarrowReachCm
  (TwoPassOddNarrowData buildOddNarrowReach BandReadOut NarrowAfterWideOut assembleNarrowAfterWide)
open Wave3GConcreteGoldenStage3ExecPackCm
  (SetupTailOut NarrowTailOut PhysicalStage34Readers concreteTailN concreteTailS concreteWideMidStep
   embedRecordsInWidePoolOut extractRecordsFromWidePoolOut extractRecordsFromWidePoolOut_embed)
open Wave3GConcreteGoldenPhysReadersCm
  (tailAfterSetupCap mainCascadeCap wideQueueCap narrowSummaryCap postSetupRemBudget
   tailAfterSetup_depth_le postSetup_caps_sum_le dfltNarrowAfterWideOut
   guardedMainCascadeReader guardedWideQueueReader canonicalTrimmedMainOf)
open Wave3GConcreteGoldenStage34InstCloseCm
  (rawBadGroupedCleanShell narrowBandThreshold40 narrowBandThreshold40_nonneg)
open Wave3GConcreteGoldenOddNarrowLossCm
  (reader_mean_mono_support sourceWindowsReader
   globalRecognitionCutoff SingleBandPlanSpec singleBandShellReader singleBandShellReader_depth_le
   BandSmoothComplete singleBandShellReader_miss_mean_le dfltBandReadOut
   concreteBandDepthCap concreteBandAllowance_and_cutoffs_eventual)
open Wave3GConcreteGoldenOddNarrowBandExecCm
  (LaterBandStep LaterBandChain buildLaterChain laterBandChain_items_eq)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

local instance : DecidableEq Tape := Classical.decEq _

attribute [local irreducible]
  Wave3GExactAuxDegree.degree
  BitYBaseCalls.initBody
  GroupedAuxNumeralsCm.groups
  FixedCompactProbeBudgetCm.fuel
  AuxiliaryPrintedScales.height
  LatePrivateCutoffs.units

private theorem indicator_imp_le {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    indicator P ≤ indicator Q := by
  by_cases hp : P
  · simp [indicator, hp, h hp]
  · by_cases hq : Q <;> simp [indicator, hp, hq]

private theorem indicator_or_le (P Q : Prop) [Decidable P] [Decidable Q] :
    indicator (P ∨ Q) ≤ indicator P + indicator Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [indicator, hp, hq]

private theorem loss_nonneg (N : ℕ) : 0 ≤ NarrowExactOrdinaryMissCm.loss N := by
  unfold NarrowExactOrdinaryMissCm.loss
  positivity

/-! ### Section 1. Exact Reader Prefix / Append / `Draw.Covers` / `slotZeroBandMiss` Lemmas -/

/-- Prefix stability of `Reader.read`: appending `tail` appends `tail` to the unread remainder. -/
theorem reader_read_append {α : Type} :
    ∀ (r : Reader α) (c rem tail : List Bool) (a : α),
      r.read c = some (a, rem) →
      r.read (c ++ tail) = some (a, rem ++ tail)
  | .done _, _, _, _, _, h => by
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by rw [h.2]⟩
  | .draw _ _, [], _, _, _, h => by simp [Reader.read] at h
  | .draw l _, false :: cs, rem, tail, a, h =>
    reader_read_append l cs rem tail a h
  | .draw _ r, true :: cs, rem, tail, a, h =>
    reader_read_append r cs rem tail a h

/-- Exact consumed-prefix extraction: if `r.read bs = some (a, rem)`, then `bs = c ++ rem` for a
unique prefix `c` of length `≤ r.depth` satisfying `r.read c = some (a, [])`! -/
theorem reader_read_exact_prefix {α : Type} :
    ∀ (r : Reader α) (bs rem : List Bool) (a : α),
      r.read bs = some (a, rem) →
      ∃ c : List Bool, bs = c ++ rem ∧ c.length ≤ r.depth ∧ r.read c = some (a, [])
  | .done _, bs, rem, a, h => by
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, Nat.zero_le _, rfl⟩
  | .draw _ _, [], _, _, h => by simp [Reader.read] at h
  | .draw l r, false :: bs, rem, a, h => by
    obtain ⟨c, rfl, hlen, hread⟩ := reader_read_exact_prefix l bs rem a h
    refine ⟨false :: c, rfl, ?_, hread⟩
    simp only [List.length_cons, Reader.depth]
    have : l.depth ≤ max l.depth r.depth := le_max_left _ _
    omega
  | .draw l r, true :: bs, rem, a, h => by
    obtain ⟨c, rfl, hlen, hread⟩ := reader_read_exact_prefix r bs rem a h
    refine ⟨true :: c, rfl, ?_, hread⟩
    simp only [List.length_cons, Reader.depth]
    have : r.depth ≤ max l.depth r.depth := le_max_right _ _
    omega

/-- Split `Draw.Covers w 0 (c1 ++ c2)` into `Draw.Covers w 0 c1` and
`Draw.Covers (Fair.drop c1.length w) 0 c2`. -/
theorem covers_split_drop {w : Stream} {c1 c2 : List Bool}
    (h : Draw.Covers w 0 (c1 ++ c2)) :
    Draw.Covers w 0 c1 ∧ Draw.Covers (Fair.drop c1.length w) 0 c2 := by
  obtain ⟨h1, h2⟩ := Draw.covers_append.mp h
  refine ⟨h1, (Fair.covers_drop c1.length 0 w c2).mpr ?_⟩
  simpa only [Nat.zero_add, Nat.add_zero] using h2

/-- Structural identity `r.bind (fun b => .done (b || false)) = r` on `Reader Bool`. -/
theorem reader_bind_or_false :
    ∀ (r : Reader Bool), r.bind (fun b => .done (b || false)) = r
  | .done b => by simp [Reader.bind]
  | .draw l r => by
    change Reader.draw (l.bind fun b => .done (b || false)) (r.bind fun b => .done (b || false)) =
      Reader.draw l r
    rw [reader_bind_or_false l, reader_bind_or_false r]

/-- Structural identity `anyBandMiss m (fun _ => .done false) = .done false` for all `m : ℕ`. -/
theorem anyBandMiss_const_false :
    ∀ (m : ℕ), Wave3GAuxiliaryLossCm.anyBandMiss m (fun _ => .done false) = .done false
  | 0 => rfl
  | m + 1 => by
    unfold Wave3GAuxiliaryLossCm.anyBandMiss
    rw [anyBandMiss_const_false m]
    rfl

/-- Mount a multi-band `Reader NarrowAfterWideOut` into slot `0` of an `m`-band boolean miss family
(`slot 0` runs `r0` and reports `missed out.report`; slots `i > 0` are `.done false`). -/
def slotZeroBandMiss {m : ℕ} (r0 : Reader NarrowAfterWideOut) (i : Fin m) : Reader Bool :=
  if i.val = 0 then r0.bind (fun out => .done (missed out.report)) else .done false

/-- Exact `Reader Bool` equality for `anyBandMiss (m + 1) (slotZeroBandMiss r0)`. -/
theorem anyBandMiss_slotZero_succ (m : ℕ) (r0 : Reader NarrowAfterWideOut) :
    Wave3GAuxiliaryLossCm.anyBandMiss (m + 1) (slotZeroBandMiss r0) =
      r0.bind (fun out => .done (missed out.report)) := by
  unfold Wave3GAuxiliaryLossCm.anyBandMiss
  have h0 : slotZeroBandMiss (m := m + 1) r0 0 =
      r0.bind (fun out => .done (missed out.report)) := rfl
  have hSucc : (fun i : Fin m => slotZeroBandMiss (m := m + 1) r0 i.succ) =
      (fun _ => .done false) := by
    funext i
    simp [slotZeroBandMiss]
  rw [h0, hSucc, anyBandMiss_const_false m]
  exact reader_bind_or_false (r0.bind fun out => .done (missed out.report))

/-! ### Section 2. Simultaneous Per-Band Depth Cap & Adaptive Multi-Band Reader Chain -/

/-- Per-band coin-depth cap whose `m`-fold sum (`m = column.descending.length`) simultaneously fits
inside `narrowBandBudget`, `narrowSummaryCap`, AND `wideBudgetThird` for ALL `column, fresh, N`! -/
def adaptiveBandDepthCap (column : Parameters) (fresh N : ℕ) [NeZero N] : ℕ :=
  let m1 := column.descending.length + 1
  min (narrowBandBudget column fresh N / m1)
    (min (narrowSummaryCap column fresh N / m1)
      (wideBudgetThird column fresh N / m1))

theorem adaptiveBandDepthCap_le_concreteBandDepthCap
    (column : Parameters) (fresh N : ℕ) [NeZero N] :
    adaptiveBandDepthCap column fresh N ≤ concreteBandDepthCap column fresh N := by
  unfold adaptiveBandDepthCap concreteBandDepthCap
  refine le_min ?_ ?_
  · exact (min_le_left _ _).trans (Nat.div_le_self _ _)
  · exact ((min_le_right _ _).trans (min_le_left _ _))

private theorem mul_le_of_le_div (m X c : ℕ) (h : c ≤ X / (m + 1)) : m * c ≤ X :=
  calc m * c
      ≤ (m + 1) * c := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ ≤ (m + 1) * (X / (m + 1)) := Nat.mul_le_mul_left _ h
    _ ≤ X := Nat.mul_div_le _ _

theorem adaptiveBandDepthCap_mul_le_bandBudget
    (column : Parameters) (fresh N : ℕ) [NeZero N] :
    column.descending.length * adaptiveBandDepthCap column fresh N ≤
      narrowBandBudget column fresh N :=
  mul_le_of_le_div _ _ _ (min_le_left _ _)

theorem adaptiveBandDepthCap_mul_le_summaryCap
    (column : Parameters) (fresh N : ℕ) [NeZero N] :
    column.descending.length * adaptiveBandDepthCap column fresh N ≤
      narrowSummaryCap column fresh N :=
  mul_le_of_le_div _ _ _ ((min_le_right _ _).trans (min_le_left _ _))

theorem adaptiveBandDepthCap_mul_le_wideBudgetThird
    (column : Parameters) (fresh N : ℕ) [NeZero N] :
    column.descending.length * adaptiveBandDepthCap column fresh N ≤
      wideBudgetThird column fresh N :=
  mul_le_of_le_div _ _ _ ((min_le_right _ _).trans (min_le_right _ _))

/-- Adaptive single-band specification family: given the pre-Narrow `(a, mainRecs, wideOuts)`,
band index `i : Fin column.descending.length`, and accumulated `(pastItems, frontItems)` from
Bands `0 .. i - 1`, optionally produces Band `i`'s `SingleBandPlanSpec (u * v)`. -/
abbrev AdaptiveBandSpecFn (u v : ℕ) (column : Parameters) : Type :=
  WidePoolOut →
    List (Record (u * v)) →
    List (Outcome (u * v) Word) →
    Fin column.descending.length →
    List NarrowOddCertificateSurveyCm.Item →
    List NarrowOddCertificateSurveyCm.Item →
    Option (SingleBandPlanSpec (u * v))

/-- Adaptive sequential reader executing bands `j .. m - 1` via `Reader.bind`, threading
`(pastItems, frontItems) ↦ (pastItems ++ frontItems, out.items)` at every step! -/
def readAdaptiveBandsFrom {m : ℕ}
    (stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut) :
    (j : ℕ) →
    List NarrowOddCertificateSurveyCm.Item →
    List NarrowOddCertificateSurveyCm.Item →
    Reader (List BandReadOut)
  | j, pastItems, frontItems =>
    if h : j < m then
      (stepReader ⟨j, h⟩ pastItems frontItems).bind fun out =>
        (readAdaptiveBandsFrom stepReader (j + 1) (pastItems ++ frontItems) out.items).bind fun rest =>
          .done (out :: rest)
    else
      .done []
termination_by j _ _ => m - j

/-- Assemble the full `m`-band adaptive chain starting from `(j = 0, pastItems = [], frontItems = [])`
into `NarrowAfterWideOut`. -/
def adaptiveNarrowOfStep {m : ℕ}
    (stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut) :
    Reader NarrowAfterWideOut :=
  (readAdaptiveBandsFrom stepReader 0 [] []).bind fun outs =>
    .done (assembleNarrowAfterWide outs)

/-- Exact depth bound `(readAdaptiveBandsFrom stepReader j pastItems frontItems).depth ≤ (m - j) * bandCap`. -/
theorem readAdaptiveBandsFrom_depth_le {m : ℕ}
    (stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut)
    (bandCap : ℕ)
    (hCap : ∀ (i : Fin m) pastItems frontItems,
      (stepReader i pastItems frontItems).depth ≤ bandCap) :
    ∀ (j : ℕ) (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item),
      (readAdaptiveBandsFrom stepReader j pastItems frontItems).depth ≤ (m - j) * bandCap := by
  intro j
  induction h : m - j generalizing j with
  | zero =>
    intro pastItems frontItems
    have hGe : ¬ j < m := by omega
    rw [readAdaptiveBandsFrom, dite_eq_right hGe]
    simp [Reader.depth]
  | succ d ih =>
    intro pastItems frontItems
    have hLt : j < m := by omega
    rw [readAdaptiveBandsFrom, dite_eq_left hLt]
    have hNext : m - (j + 1) = d := by omega
    have hStep : ((stepReader ⟨j, hLt⟩ pastItems frontItems).bind fun out =>
        (readAdaptiveBandsFrom stepReader (j + 1) (pastItems ++ frontItems) out.items).bind fun rest =>
          .done (out :: rest)).depth ≤
        (stepReader ⟨j, hLt⟩ pastItems frontItems).depth + d * bandCap := by
      refine Wave3GConcretePhaseChronologyCm.reader_depth_bind
        (stepReader ⟨j, hLt⟩ pastItems frontItems) _ (d * bandCap) (fun out => ?_)
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact ih (j + 1) hNext (pastItems ++ frontItems) out.items
    calc _ ≤ (stepReader ⟨j, hLt⟩ pastItems frontItems).depth + d * bandCap := hStep
      _ ≤ bandCap + d * bandCap := Nat.add_le_add_right (hCap ⟨j, hLt⟩ pastItems frontItems) _
      _ = (d + 1) * bandCap := by rw [Nat.succ_mul, Nat.add_comm]

theorem adaptiveNarrowOfStep_depth_le {m : ℕ}
    (stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut)
    (bandCap : ℕ)
    (hCap : ∀ (i : Fin m) pastItems frontItems,
      (stepReader i pastItems frontItems).depth ≤ bandCap) :
    (adaptiveNarrowOfStep stepReader).depth ≤ m * bandCap := by
  unfold adaptiveNarrowOfStep
  rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
  simpa only [Nat.sub_zero] using readAdaptiveBandsFrom_depth_le stepReader bandCap hCap 0 [] []

/-- Clean-shell & ticket/allowance-guarded adaptive single-band step reader:
runs `singleBandShellReader rh cg spec` whenever `¬ rawBadGroupedCleanShell rh grh room (u * v) gs`
holds (`gs = a.2.1.2`) and `spec` satisfies `totalTickets ≤ 2 ^ (64 * (u * v).size)`,
`totalAllowance ≤ adaptiveBandDepthCap column fresh (u * v)`, and smooth-complete soundness;
returns `.done dfltBandReadOut` otherwise! -/
def concreteAdaptiveBandStep
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [NeZero (u * v)]
    (column : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (a : WidePoolOut)
    (mainRecs : List (Record (u * v)))
    (wideOuts : List (Outcome (u * v) Word))
    (i : Fin column.descending.length)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item) : Reader BandReadOut :=
  let cg := Link1AcceptedClosure.production_character_grh grh
  let Y₀ := globalRecognitionCutoff rh grh
  let gs := a.2.1.2
  match stepSpecOf a mainRecs wideOuts i pastItems frontItems with
  | none => .done dfltBandReadOut
  | some spec =>
      if ¬ rawBadGroupedCleanShell rh grh room (u * v) gs ∧
         spec.totalTickets ≤ 2 ^ (64 * (u * v).size) ∧
         spec.totalAllowance ≤ adaptiveBandDepthCap column fresh (u * v) ∧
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

/-- On clean `gs` with valid `spec`, `concreteAdaptiveBandStep` reduces identically to
`singleBandShellReader rh cg spec`! -/
theorem concreteAdaptiveBandStep_eq_on_clean
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [NeZero (u * v)]
    (column : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (a : WidePoolOut)
    (mainRecs : List (Record (u * v)))
    (wideOuts : List (Outcome (u * v) Word))
    (i : Fin column.descending.length)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (spec : SingleBandPlanSpec (u * v))
    (hSpec : stepSpecOf a mainRecs wideOuts i pastItems frontItems = some spec)
    (hCleanGs : ¬ rawBadGroupedCleanShell rh grh room (u * v) a.2.1.2)
    (hTickets : spec.totalTickets ≤ 2 ^ (64 * (u * v).size))
    (hAllow : spec.totalAllowance ≤ adaptiveBandDepthCap column fresh (u * v))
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
    concreteAdaptiveBandStep rh grh room column fresh stepSpecOf
        a mainRecs wideOuts i pastItems frontItems =
      singleBandShellReader rh (Link1AcceptedClosure.production_character_grh grh) spec := by
  unfold concreteAdaptiveBandStep
  dsimp only
  rw [hSpec]
  dsimp only
  exact ite_eq_left ⟨hCleanGs, hTickets, hAllow, hSound⟩

theorem concreteAdaptiveBandStep_depth_le
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [NeZero (u * v)]
    (column : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (a : WidePoolOut)
    (mainRecs : List (Record (u * v)))
    (wideOuts : List (Outcome (u * v) Word))
    (i : Fin column.descending.length)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item) :
    (concreteAdaptiveBandStep rh grh room column fresh stepSpecOf
      a mainRecs wideOuts i pastItems frontItems).depth ≤
      adaptiveBandDepthCap column fresh (u * v) := by
  unfold concreteAdaptiveBandStep
  dsimp only
  cases stepSpecOf a mainRecs wideOuts i pastItems frontItems with
  | none => simp [Reader.depth]
  | some spec =>
    dsimp only
    split_ifs with hClean
    · exact (singleBandShellReader_depth_le rh
        (Link1AcceptedClosure.production_character_grh grh) spec).trans hClean.2.2.1
    · simp [Reader.depth]

/-- Full adaptive multi-band Odd-Narrow coin reader chaining Bands `0 .. m - 1` via `Reader.bind`! -/
def adaptiveNarrowReader
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [NeZero (u * v)]
    (column : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (a : WidePoolOut)
    (mainRecs : List (Record (u * v)))
    (wideOuts : List (Outcome (u * v) Word)) : Reader NarrowAfterWideOut :=
  adaptiveNarrowOfStep
    (concreteAdaptiveBandStep rh grh room column fresh stepSpecOf a mainRecs wideOuts)

theorem adaptiveNarrowReader_depth_le_mul_adaptive
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [NeZero (u * v)]
    (column : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (a : WidePoolOut) (mainRecs : List (Record (u * v)))
    (wideOuts : List (Outcome (u * v) Word)) :
    (adaptiveNarrowReader rh grh room column fresh stepSpecOf a mainRecs wideOuts).depth ≤
      column.descending.length * adaptiveBandDepthCap column fresh (u * v) :=
  adaptiveNarrowOfStep_depth_le _ _
    (concreteAdaptiveBandStep_depth_le rh grh room column fresh stepSpecOf a mainRecs wideOuts)

theorem adaptiveNarrowReader_depth_le_mul_concrete
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [NeZero (u * v)]
    (column : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (a : WidePoolOut) (mainRecs : List (Record (u * v)))
    (wideOuts : List (Outcome (u * v) Word)) :
    (adaptiveNarrowReader rh grh room column fresh stepSpecOf a mainRecs wideOuts).depth ≤
      column.descending.length * concreteBandDepthCap column fresh (u * v) :=
  (adaptiveNarrowReader_depth_le_mul_adaptive rh grh room column fresh stepSpecOf
    a mainRecs wideOuts).trans
    (Nat.mul_le_mul_left _ (adaptiveBandDepthCap_le_concreteBandDepthCap column fresh (u * v)))

theorem adaptiveNarrowReader_depth_le_bandBudget
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [NeZero (u * v)]
    (column : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (a : WidePoolOut) (mainRecs : List (Record (u * v)))
    (wideOuts : List (Outcome (u * v) Word)) :
    (adaptiveNarrowReader rh grh room column fresh stepSpecOf a mainRecs wideOuts).depth ≤
      narrowBandBudget column fresh (u * v) :=
  (adaptiveNarrowReader_depth_le_mul_adaptive rh grh room column fresh stepSpecOf
    a mainRecs wideOuts).trans
    (adaptiveBandDepthCap_mul_le_bandBudget column fresh (u * v))

theorem adaptiveNarrowReader_depth_le_summaryCap
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [NeZero (u * v)]
    (column : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (a : WidePoolOut) (mainRecs : List (Record (u * v)))
    (wideOuts : List (Outcome (u * v) Word)) :
    (adaptiveNarrowReader rh grh room column fresh stepSpecOf a mainRecs wideOuts).depth ≤
      narrowSummaryCap column fresh (u * v) :=
  (adaptiveNarrowReader_depth_le_mul_adaptive rh grh room column fresh stepSpecOf
    a mainRecs wideOuts).trans
    (adaptiveBandDepthCap_mul_le_summaryCap column fresh (u * v))

theorem adaptiveNarrowReader_depth_le_wideBudgetThird
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [NeZero (u * v)]
    (column : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (a : WidePoolOut) (mainRecs : List (Record (u * v)))
    (wideOuts : List (Outcome (u * v) Word)) :
    (adaptiveNarrowReader rh grh room column fresh stepSpecOf a mainRecs wideOuts).depth ≤
      wideBudgetThird column fresh (u * v) :=
  (adaptiveNarrowReader_depth_le_mul_adaptive rh grh room column fresh stepSpecOf
    a mainRecs wideOuts).trans
    (adaptiveBandDepthCap_mul_le_wideBudgetThird column fresh (u * v))

/-! ### Section 3. Adaptive Multi-Band Union-Bound Mean Theorem -/

/-- Conditional single-band miss expectation bound at EVERY adaptive step `(i, pastItems, frontItems)`:
`(concreteAdaptiveBandStep ...).mean (fun out => indicator (missed out.bandReport = true))`
`≤ ((2 ^ (64 * (u * v).size) : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss (u * v)`! -/
theorem concreteAdaptiveBandStep_miss_mean_le
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [NeZero (u * v)]
    (column : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (a : WidePoolOut) (mainRecs : List (Record (u * v)))
    (wideOuts : List (Outcome (u * v) Word))
    (i : Fin column.descending.length)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item) :
    (concreteAdaptiveBandStep rh grh room column fresh stepSpecOf
      a mainRecs wideOuts i pastItems frontItems).mean
      (fun out => indicator (missed out.bandReport = true)) ≤
      ((2 ^ (64 * (u * v).size) : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss (u * v) := by
  have hNonneg : 0 ≤ ((2 ^ (64 * (u * v).size) : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss (u * v) :=
    mul_nonneg (Nat.cast_nonneg _) (loss_nonneg (u * v))
  unfold concreteAdaptiveBandStep
  dsimp only
  cases stepSpecOf a mainRecs wideOuts i pastItems frontItems with
  | none =>
    simp only [dfltBandReadOut, missed, Reader.mean, Bool.false_eq_true, indicator, ite_false]
    exact hNonneg
  | some spec =>
    dsimp only
    split_ifs with hClean
    · have h1 := singleBandShellReader_miss_mean_le rh grh spec hClean.2.2.2
      simp only [Wave3GConcreteGoldenPhysReadersCm.bandMissReaderOfBandReadOut,
        Reader.mean_bind, Reader.mean] at h1
      have hTkt : (spec.totalTickets : ℝ) ≤ ((2 ^ (64 * (u * v).size) : ℕ) : ℝ) := by
        exact_mod_cast hClean.2.1
      exact h1.trans (mul_le_mul_of_nonneg_right hTkt (loss_nonneg (u * v)))
    · simp only [dfltBandReadOut, missed, Reader.mean, Bool.false_eq_true, indicator, ite_false]
      exact hNonneg

/-- General adaptive `Reader.bind` union-bound induction across `m - j` adaptive band steps! -/
theorem readAdaptiveBandsFrom_miss_mean_le {m : ℕ}
    (stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut)
    (bandLoss : ℝ) (_hLossNonneg : 0 ≤ bandLoss)
    (hStepMean : ∀ (i : Fin m) pastItems frontItems,
      (stepReader i pastItems frontItems).mean
        (fun out => indicator (missed out.bandReport = true)) ≤ bandLoss) :
    ∀ (j : ℕ) (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item),
      (readAdaptiveBandsFrom stepReader j pastItems frontItems).mean
        (fun outs => indicator (missed (outs.flatMap BandReadOut.bandReport) = true)) ≤
        ((m - j : ℕ) : ℝ) * bandLoss := by
  intro j
  induction h : m - j generalizing j with
  | zero =>
    intro pastItems frontItems
    have hGe : ¬ j < m := by omega
    rw [readAdaptiveBandsFrom, dite_eq_right hGe]
    simp only [Reader.mean, List.flatMap_nil, missed, Bool.false_eq_true, indicator,
      ite_false, Nat.cast_zero, zero_mul, le_rfl]
  | succ d ih =>
    intro pastItems frontItems
    have hLt : j < m := by omega
    rw [readAdaptiveBandsFrom, dite_eq_left hLt]
    simp only [Reader.mean_bind, Reader.mean]
    have hNext : m - (j + 1) = d := by omega
    have hPerOut (out : BandReadOut) :
        (readAdaptiveBandsFrom stepReader (j + 1) (pastItems ++ frontItems) out.items).mean
          (fun rest =>
            indicator (missed ((out :: rest).flatMap BandReadOut.bandReport) = true)) ≤
        indicator (missed out.bandReport = true) + (d : ℝ) * bandLoss := by
      have hMono := PrintedDovetailRound.mean_mono
        (readAdaptiveBandsFrom stepReader (j + 1) (pastItems ++ frontItems) out.items)
        (fun rest => by
          have hImp : missed ((out :: rest).flatMap BandReadOut.bandReport) = true →
              (missed out.bandReport = true ∨
               missed (rest.flatMap BandReadOut.bandReport) = true) := by
            simp only [List.flatMap_cons, LaterBandTargetLatchCm.missed_append, Bool.or_eq_true]
            exact id
          exact (indicator_imp_le hImp).trans (indicator_or_le _ _))
      rw [Reader.mean_add, Reader.mean_const] at hMono
      exact hMono.trans (add_le_add le_rfl (ih (j + 1) hNext (pastItems ++ frontItems) out.items))
    have hMonoStep := PrintedDovetailRound.mean_mono
      (stepReader ⟨j, hLt⟩ pastItems frontItems) hPerOut
    rw [Reader.mean_add, Reader.mean_const] at hMonoStep
    have hTot := hMonoStep.trans (add_le_add (hStepMean ⟨j, hLt⟩ pastItems frontItems) le_rfl)
    push_cast
    linarith only [hTot, _hLossNonneg]

/-- Multi-band adaptive union-bound expectation theorem:
`(adaptiveNarrowReader ...).mean (fun out => indicator (missed out.report = true))`
`≤ (m : ℝ) * (((2 ^ (64 * (u * v).size) : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss (u * v))`! -/
theorem adaptiveNarrowReader_miss_mean_le_mul_loss
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [NeZero (u * v)]
    (column : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (a : WidePoolOut) (mainRecs : List (Record (u * v)))
    (wideOuts : List (Outcome (u * v) Word)) :
    (adaptiveNarrowReader rh grh room column fresh stepSpecOf a mainRecs wideOuts).mean
      (fun out => indicator (missed out.report = true)) ≤
      (column.descending.length : ℝ) *
        (((2 ^ (64 * (u * v).size) : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss (u * v)) := by
  unfold adaptiveNarrowReader adaptiveNarrowOfStep
  simp only [Reader.mean_bind, Reader.mean]
  have hRepEq : ∀ outs : List BandReadOut,
      (assembleNarrowAfterWide outs).report = outs.flatMap BandReadOut.bandReport := by
    intro outs; cases outs <;> rfl
  simp only [hRepEq]
  have hLossNonneg :
      0 ≤ ((2 ^ (64 * (u * v).size) : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss (u * v) :=
    mul_nonneg (Nat.cast_nonneg _) (loss_nonneg (u * v))
  simpa only [Nat.sub_zero] using
    readAdaptiveBandsFrom_miss_mean_le
      (concreteAdaptiveBandStep rh grh room column fresh stepSpecOf a mainRecs wideOuts)
      (((2 ^ (64 * (u * v).size) : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss (u * v))
      hLossNonneg
      (concreteAdaptiveBandStep_miss_mean_le rh grh room column fresh stepSpecOf
        a mainRecs wideOuts)
      0 [] []

private theorem nat_cast_le_two_pow : ∀ s : ℕ, (s : ℝ) ≤ (2 : ℝ) ^ s
  | 0 => by norm_num
  | s + 1 => by
    have ih := nat_cast_le_two_pow s
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih, h1]

/-- Elementary super-exponential decay bound for the `m`-band adaptive union bound:
as soon as `3 ≤ N.size` and `40 * (column.descending.length + 1) ^ 2 ≤ N.size`,
`(m : ℝ) * (((2 ^ (64 * N.size) : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss N) ≤ narrowBandThreshold40 column`! -/
theorem m_mul_loss_times_2pow64_le_threshold (column : Parameters) (N : ℕ)
    (h3 : 3 ≤ N.size)
    (hLarge : 40 * (column.descending.length + 1) ^ 2 ≤ N.size) :
    (column.descending.length : ℝ) *
      (((2 ^ (64 * N.size) : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss N) ≤
      narrowBandThreshold40 column := by
  let s := N.size
  let m := column.descending.length
  have hsPos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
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
  have hMulInvS : (m : ℝ) * ((6 * (s : ℝ)) / (2 : ℝ) ^ (64 * s)) ≤ (m : ℝ) / (s : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hInvS (Nat.cast_nonneg m)
    simpa [div_eq_mul_inv] using h1
  have hThresh : (m : ℝ) / (s : ℝ) ≤ narrowBandThreshold40 column := by
    unfold narrowBandThreshold40
    have hDenPos : (0 : ℝ) < 40 * ((m : ℝ) + 1) := by positivity
    rw [div_le_div_iff₀ hsPos hDenPos, one_mul]
    have hNat : m * (40 * (m + 1)) ≤ s := by
      have hSq : m * (40 * (m + 1)) ≤ 40 * (m + 1) ^ 2 := by nlinarith
      exact hSq.trans hLarge
    have hCast : (m : ℝ) * (40 * ((m : ℝ) + 1)) ≤ (s : ℝ) := by exact_mod_cast hNat
    exact hCast
  exact hMulInvS.trans hThresh

theorem m_mul_loss_times_2pow64_le_threshold_eventual (column : Parameters) :
    ∀ᶠ N : ℕ in atTop,
      (column.descending.length : ℝ) *
        (((2 ^ (64 * N.size) : ℕ) : ℝ) * NarrowExactOrdinaryMissCm.loss N) ≤
        narrowBandThreshold40 column := by
  filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop
      (max 3 (40 * (column.descending.length + 1) ^ 2))] with N hSz
  exact m_mul_loss_times_2pow64_le_threshold column N
    ((le_max_left _ _).trans hSz) ((le_max_right _ _).trans hSz)

/-! ### Section 4. `PhysicalStage34Readers` Mounting (`adaptiveSummaryReader`,
`adaptiveBandReaders`, `adaptiveNarrowLeafReader`, `adaptivePhysReaders`) -/

/-- Guarded `narrowSummaryReader` running `adaptiveNarrowReader` capped at `narrowSummaryCap`. -/
def adaptiveSummaryReader
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [NeZero (u * v)]
    (column : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (pOut : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (nOut : NarrowTailOut u v) : Reader NarrowAfterWideOut :=
  guardDepth (narrowSummaryCap column fresh (u * v)) dfltNarrowAfterWideOut
    (adaptiveNarrowReader rh grh room column fresh stepSpecOf
      (pOut, nOut.1.1.1) nOut.2.1 nOut.2.2)

/-- Because `(adaptiveNarrowReader ...).depth ≤ narrowSummaryCap` holds unconditionally,
`adaptiveSummaryReader` equals `adaptiveNarrowReader` with ZERO extra hypotheses! -/
theorem adaptiveSummaryReader_eq
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [NeZero (u * v)]
    (column : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (pOut : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (nOut : NarrowTailOut u v) :
    adaptiveSummaryReader rh grh room column fresh stepSpecOf pOut nOut =
      adaptiveNarrowReader rh grh room column fresh stepSpecOf
        (pOut, nOut.1.1.1) nOut.2.1 nOut.2.2 :=
  guardDepth_eq (adaptiveNarrowReader_depth_le_summaryCap rh grh room column fresh stepSpecOf
    (pOut, nOut.1.1.1) nOut.2.1 nOut.2.2)

/-- Slot-zero per-band `Reader Bool` mounting `adaptiveNarrowReader` into `PhysicalStage34Readers.narrowBandReaders`! -/
def adaptiveBandReaders
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (_y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
      NarrowTailOut u v)
    (i : Fin column.descending.length) : Reader Bool :=
  slotZeroBandMiss
    (adaptiveNarrowReader rh grh room column fresh stepSpecOf
      (aN.1, aN.2.1.1.1) aN.2.2.1 aN.2.2.2)
    i

/-- Unconditional `hBandDepth`: `(adaptiveBandReaders ... y aN i).depth ≤ narrowBandBudget column fresh (u * v)`
for ALL `y, aN, i`! -/
theorem adaptiveBandReaders_depth_le
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
      NarrowTailOut u v)
    (i : Fin column.descending.length) :
    (adaptiveBandReaders rh grh room column privateRates fresh stepSpecOf y aN i).depth ≤
      narrowBandBudget column fresh (u * v) := by
  unfold adaptiveBandReaders slotZeroBandMiss
  split_ifs
  · rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
    exact adaptiveNarrowReader_depth_le_bandBudget rh grh room column fresh stepSpecOf
      (aN.1, aN.2.1.1.1) aN.2.2.1 aN.2.2.2
  · simp [Reader.depth]

/-- Pointwise `hBandMean` for `adaptiveBandReaders` across ALL `i : Fin column.descending.length`! -/
theorem adaptiveBandReaders_mean_le
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (h3 : 3 ≤ (u * v).size)
    (hLarge : 40 * (column.descending.length + 1) ^ 2 ≤ (u * v).size)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
      NarrowTailOut u v)
    (i : Fin column.descending.length) :
    (adaptiveBandReaders rh grh room column privateRates fresh stepSpecOf y aN i).mean
      (fun b => indicator (b = true)) ≤
      narrowBandThreshold40 column := by
  unfold adaptiveBandReaders slotZeroBandMiss
  split_ifs
  · simp only [Reader.mean_bind, Reader.mean]
    exact (adaptiveNarrowReader_miss_mean_le_mul_loss rh grh room column fresh stepSpecOf
      (aN.1, aN.2.1.1.1) aN.2.2.1 aN.2.2.2).trans
      (m_mul_loss_times_2pow64_le_threshold column (u * v) h3 hLarge)
  · simp only [Reader.mean, Bool.false_eq_true, indicator, ite_false]
    exact narrowBandThreshold40_nonneg column

/-- Eventual `hBandMean` for `adaptiveBandReaders` across ALL `N`, ALL `u * v = N`, ALL `fresh`,
ALL `stepSpecOf`, ALL `y`, ALL `aN`, and ALL `i : Fin column.descending.length`! -/
theorem adaptiveBandReaders_mean_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)],
        u * v = N →
        ∀ (fresh : ℕ)
          (stepSpecOf : AdaptiveBandSpecFn u v column)
          (y : Classes u v ×
            (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
          (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
            NarrowTailOut u v)
          (i : Fin column.descending.length),
          (adaptiveBandReaders rh grh room column privateRates fresh stepSpecOf y aN i).mean
            (fun b => indicator (b = true)) ≤
            narrowBandThreshold40 column := by
  filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop
      (max 3 (40 * (column.descending.length + 1) ^ 2))] with N hSz
  intro u v _ _ _ hN fresh stepSpecOf y aN i
  subst hN
  exact adaptiveBandReaders_mean_le rh grh room column privateRates fresh stepSpecOf
    ((le_max_left _ _).trans hSz) ((le_max_right _ _).trans hSz) y aN i

private theorem anyBandMiss_slotZero_adaptiveNarrowOfStep :
    ∀ (m : ℕ)
      (stepReader : Fin m →
        List NarrowOddCertificateSurveyCm.Item →
        List NarrowOddCertificateSurveyCm.Item →
        Reader BandReadOut),
      Wave3GAuxiliaryLossCm.anyBandMiss m (slotZeroBandMiss (adaptiveNarrowOfStep stepReader)) =
        (adaptiveNarrowOfStep stepReader).bind (fun out => .done (missed out.report))
  | 0, stepReader => by
    unfold adaptiveNarrowOfStep
    rw [readAdaptiveBandsFrom, dite_eq_right (by omega)]
    rfl
  | m + 1, stepReader => anyBandMiss_slotZero_succ m (adaptiveNarrowOfStep stepReader)

/-- Exact `Reader Bool` identity between `anyBandMiss` on `adaptiveBandReaders` and
`(adaptiveNarrowReader ...).bind (fun out => .done (missed out.report))` for EVERY `column`
(both `column.descending.length = 0` and `column.descending.length = m + 1`)! -/
theorem anyBandMiss_adaptiveBandReaders_eq
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
      NarrowTailOut u v) :
    Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
      (adaptiveBandReaders rh grh room column privateRates fresh stepSpecOf y aN) =
    (adaptiveNarrowReader rh grh room column fresh stepSpecOf
      (aN.1, aN.2.1.1.1) aN.2.2.1 aN.2.2.2).bind (fun out => .done (missed out.report)) :=
  anyBandMiss_slotZero_adaptiveNarrowOfStep column.descending.length
    (concreteAdaptiveBandStep rh grh room column fresh stepSpecOf
      (aN.1, aN.2.1.1.1) aN.2.2.1 aN.2.2.2)

/-- Automatic `hMissLatch` + exact Stage-4 coin remainder alignment:
whenever `adaptiveNarrowReader` reads `midN` to `some (res, midS)` and `anyBandMiss` on
`adaptiveBandReaders` reads `midN` to `some (false, remMiss)`, BOTH `missed res.report = false`
(`¬ LaterBandTargetLatchCm.missed res.report`) AND `remMiss = midS`! -/
theorem not_missed_of_anyBandMiss_false_adaptive
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
      NarrowTailOut u v)
    (midN midS remMiss : List Bool) (res : NarrowAfterWideOut)
    (hNar : (adaptiveNarrowReader rh grh room column fresh stepSpecOf
      (aN.1, aN.2.1.1.1) aN.2.2.1 aN.2.2.2).read midN = some (res, midS))
    (hFalse : (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
      (adaptiveBandReaders rh grh room column privateRates fresh stepSpecOf y aN)).read midN =
      some (false, remMiss)) :
    missed res.report = false ∧ remMiss = midS := by
  rw [anyBandMiss_adaptiveBandReaders_eq,
    Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hFalse
  obtain ⟨res', midS', hNar', hDone⟩ := hFalse
  rw [hNar] at hNar'
  obtain ⟨hResEq, hMidEq⟩ := Prod.mk.inj (Option.some.inj hNar')
  subst hResEq
  subst hMidEq
  simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hDone
  exact ⟨hDone.1, hDone.2.symm⟩

/-- Adaptive `narrowLeafReader` running `adaptiveNarrowReader` on `(a, extractRecordsFromWidePoolOut (u * v) mm, outs)`
and emitting `⟨narrowCertsOf out, out.report, measuredCountOf a mainRecs outs out⟩`! -/
def adaptiveNarrowLeafReader
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (measuredCountOf :
      WidePoolOut → List (Record (u * v)) → List (Outcome (u * v) Word) → NarrowAfterWideOut → ℕ)
    (narrowCertsOf : NarrowAfterWideOut → List Certificate :=
      fun out => (out.firstMulti ++ out.laterMulti).map Multi.certificate)
    (_y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (a mm : WidePoolOut)
    (_c : RelaxedDispatchCm.Mount (u * v))
    (outs : List (Outcome (u * v) Word)) : Reader CofinalWideFirstErasureCm.Leaf :=
  let mainRecs := extractRecordsFromWidePoolOut (u * v) mm
  (adaptiveNarrowReader rh grh room column fresh stepSpecOf a mainRecs outs).bind fun out =>
    .done ⟨narrowCertsOf out, out.report, measuredCountOf a mainRecs outs out⟩

/-- Unconditional `hLeafDepth`: `(adaptiveNarrowLeafReader ...).depth ≤ wideBudgetThird column fresh (u * v)`
for ALL `y, a, mm, c, outs`! -/
theorem adaptiveNarrowLeafReader_depth_le
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (measuredCountOf :
      WidePoolOut → List (Record (u * v)) → List (Outcome (u * v) Word) → NarrowAfterWideOut → ℕ)
    (narrowCertsOf : NarrowAfterWideOut → List Certificate)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (a mm : WidePoolOut) (c : RelaxedDispatchCm.Mount (u * v))
    (outs : List (Outcome (u * v) Word)) :
    (adaptiveNarrowLeafReader rh grh room column privateRates fresh stepSpecOf
      measuredCountOf narrowCertsOf y a mm c outs).depth ≤
      wideBudgetThird column fresh (u * v) := by
  unfold adaptiveNarrowLeafReader
  rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
  exact adaptiveNarrowReader_depth_le_wideBudgetThird rh grh room column fresh stepSpecOf
    a (extractRecordsFromWidePoolOut (u * v) mm) outs

/-- Exact evaluation of `adaptiveNarrowLeafReader` on `mm = embedRecordsInWidePoolOut a mainRecs`! -/
theorem adaptiveNarrowLeafReader_read_embed
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (fresh : ℕ)
    (stepSpecOf : AdaptiveBandSpecFn u v column)
    (measuredCountOf :
      WidePoolOut → List (Record (u * v)) → List (Outcome (u * v) Word) → NarrowAfterWideOut → ℕ)
    (narrowCertsOf : NarrowAfterWideOut → List Certificate)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (a : WidePoolOut) (mainRecs : List (Record (u * v)))
    (c : RelaxedDispatchCm.Mount (u * v))
    (outs : List (Outcome (u * v) Word))
    (midN midS : List Bool) (res : NarrowAfterWideOut)
    (hNar : (adaptiveNarrowReader rh grh room column fresh stepSpecOf a mainRecs outs).read midN =
      some (res, midS)) :
    (adaptiveNarrowLeafReader rh grh room column privateRates fresh stepSpecOf
      measuredCountOf narrowCertsOf y a (embedRecordsInWidePoolOut a mainRecs) c outs).read midN =
      some (⟨narrowCertsOf res, res.report, measuredCountOf a mainRecs outs res⟩, midS) := by
  unfold adaptiveNarrowLeafReader
  dsimp only
  rw [extractRecordsFromWidePoolOut_embed, Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  exact ⟨res, midS, hNar, rfl⟩

/-- Configuration bundle assembling `adaptivePhysReaders : PhysicalStage34Readers` with adaptive
multi-band Narrow readers! -/
structure AdaptivePhysReadersConfig
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (margin : ℚ) (k fresh : ℕ)
    (odd : Odd (u * v)) (hfit4 : 4 ≤ MMain (u * v))
    {built : T} (hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built) where
  loMain : ℕ
  hiMain : ℕ
  minRows : ℕ
  rowCount : ℕ
  decodeRec : T → Record (u * v)
  stepSpecOf : AdaptiveBandSpecFn u v column
  measuredCountOf :
    WidePoolOut → List (Record (u * v)) → List (Outcome (u * v) Word) → NarrowAfterWideOut → ℕ
  narrowCertsOf : NarrowAfterWideOut → List Certificate :=
    fun out => (out.firstMulti ++ out.laterMulti).map Multi.certificate
  ledgerExtract :
    Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
        (NarrowTailOut u v × NarrowAfterWideOut) →
      Option (Ledger (u * v))

/-- Complete `PhysicalStage34Readers` mounting `guardedMainCascadeReader`, `canonicalTrimmedMainOf`,
`guardedWideQueueReader`, `adaptiveBandReaders`, `adaptiveNarrowLeafReader`, and
`adaptiveSummaryReader`! -/
def adaptivePhysReaders
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {target : ℝ} {g : ℕ} {room : Room target g}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {k fresh : ℕ}
    {odd : Odd (u * v)} {hfit4 : 4 ≤ MMain (u * v)}
    {built : T} {hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built}
    (cfg : AdaptivePhysReadersConfig rh grh room column privateRates margin k fresh odd hfit4 hgood) :
    PhysicalStage34Readers (u := u) (v := v) column privateRates where
  rowCount := cfg.rowCount
  mainCascadeReader := guardedMainCascadeReader rh grh column privateRates k fresh odd hfit4 hgood
    cfg.loMain cfg.hiMain cfg.minRows cfg.decodeRec
  trimmedMainOf := canonicalTrimmedMainOf privateRates
  wideQueueReader := guardedWideQueueReader rh grh column margin fresh
  narrowBandReaders := adaptiveBandReaders rh grh room column privateRates fresh cfg.stepSpecOf
  narrowLeafReader := adaptiveNarrowLeafReader rh grh room column privateRates fresh
    cfg.stepSpecOf cfg.measuredCountOf cfg.narrowCertsOf
  NarrowSummary := NarrowAfterWideOut
  dfltNarrowSummary := dfltNarrowAfterWideOut
  narrowSummaryReader := adaptiveSummaryReader rh grh room column fresh cfg.stepSpecOf
  ledgerOfSummary := fun y t => (cfg.ledgerExtract y t).getD (emptyLedger (u * v))

theorem hTailNDepth_of_adaptivePhys
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {target : ℝ} {g : ℕ} {room : Room target g}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {k fresh : ℕ}
    {odd : Odd (u * v)} {hfit4 : 4 ≤ MMain (u * v)}
    {built : T} {hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built}
    (cfg : AdaptivePhysReadersConfig rh grh room column privateRates margin k fresh odd hfit4 hgood)
    (hSc : SetupScales rh grh column k (u * v))
    (hFit : tailAfterSetupCap column (u * v) ≤ sparseTailBudget column fresh (u * v)) :
    ∀ p, (concreteTailN column privateRates (adaptivePhysReaders cfg) p).depth ≤
      narrowTailBudget column fresh (u * v) := by
  intro p
  have hSetup := tailAfterSetup_depth_le hSc p
  have hSum := postSetup_caps_sum_le column fresh (u * v) hFit
  have hTailN : (concreteTailN column privateRates (adaptivePhysReaders cfg) p).depth ≤
      tailAfterSetupCap column (u * v) + mainCascadeCap column fresh (u * v) +
        wideQueueCap column fresh (u * v) := by
    unfold concreteTailN
    refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind
      (Wave3GConcreteOpeningWiringCm.tailAfterSetup column (u * v) p) _
      (mainCascadeCap column fresh (u * v) + wideQueueCap column fresh (u * v)) (fun sOut => by
        refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind
          ((adaptivePhysReaders cfg).mainCascadeReader p sOut) _
          (wideQueueCap column fresh (u * v)) (fun mainRecs => by
            rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
            exact guardDepth_depth_le _ _ _)).trans ?_
        have hM : ((adaptivePhysReaders cfg).mainCascadeReader p sOut).depth ≤
            mainCascadeCap column fresh (u * v) := guardDepth_depth_le _ _ _
        omega)).trans ?_
    omega
  have hEqBud : narrowTailBudget column fresh (u * v) = sparseTailBudget column fresh (u * v) := rfl
  omega

theorem hTailSDepth_of_adaptivePhys
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {target : ℝ} {g : ℕ} {room : Room target g}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {k fresh : ℕ}
    {odd : Odd (u * v)} {hfit4 : 4 ≤ MMain (u * v)}
    {built : T} {hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built}
    (cfg : AdaptivePhysReadersConfig rh grh room column privateRates margin k fresh odd hfit4 hgood)
    (hSc : SetupScales rh grh column k (u * v))
    (hFit : tailAfterSetupCap column (u * v) ≤ sparseTailBudget column fresh (u * v)) :
    ∀ p, (concreteTailS column privateRates (adaptivePhysReaders cfg) p).depth ≤
      sparseTailBudget column fresh (u * v) := by
  intro p
  have hSetup := tailAfterSetup_depth_le hSc p
  have hSum := postSetup_caps_sum_le column fresh (u * v) hFit
  have hTailN : (concreteTailN column privateRates (adaptivePhysReaders cfg) p).depth ≤
      tailAfterSetupCap column (u * v) + mainCascadeCap column fresh (u * v) +
        wideQueueCap column fresh (u * v) := by
    unfold concreteTailN
    refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind
      (Wave3GConcreteOpeningWiringCm.tailAfterSetup column (u * v) p) _
      (mainCascadeCap column fresh (u * v) + wideQueueCap column fresh (u * v)) (fun sOut => by
        refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind
          ((adaptivePhysReaders cfg).mainCascadeReader p sOut) _
          (wideQueueCap column fresh (u * v)) (fun mainRecs => by
            rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
            exact guardDepth_depth_le _ _ _)).trans ?_
        have hM : ((adaptivePhysReaders cfg).mainCascadeReader p sOut).depth ≤
            mainCascadeCap column fresh (u * v) := guardDepth_depth_le _ _ _
        omega)).trans ?_
    omega
  unfold concreteTailS
  refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind
    (concreteTailN column privateRates (adaptivePhysReaders cfg) p) _
    (narrowSummaryCap column fresh (u * v)) (fun nOut => by
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact guardDepth_depth_le _ _ _)).trans ?_
  omega

/-- Automatic `hNLen` discharge: when `(pfxOfTail ... (concreteTailN ...)).read (List.ofFn x.2.2) = some (aN, midN)`
under `SetupScales` and `16 * setupCoinsCap (auxCount column (u * v)) (u * v) ≤ fresh`,
`(anyBandMiss column.descending.length ((adaptivePhysReaders cfg).narrowBandReaders y aN)).depth ≤ midN.length`! -/
theorem hNLen_of_adaptivePhys
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {target : ℝ} {g : ℕ} {room : Room target g}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {k before fresh : ℕ}
    {odd : Odd (u * v)} {hfit4 : 4 ≤ MMain (u * v)}
    {built : T} {hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built}
    (cfg : AdaptivePhysReadersConfig rh grh room column privateRates margin k fresh odd hfit4 hgood)
    (hSc : SetupScales rh grh column k (u * v))
    (h16 : 16 * setupCoinsCap (auxCount column (u * v)) (u * v) ≤ fresh)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh))
    (hBefore : (pfxScreens rh grh (x.1, x.2.1)).depth ≤ before)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
      NarrowTailOut u v)
    (midN : List Bool)
    (hpfxN : (pfxOfTail rh grh (B column)
      (concreteTailN column privateRates (adaptivePhysReaders cfg)) (x.1, x.2.1)).read
      (List.ofFn x.2.2) = some (aN, midN)) :
    (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
      ((adaptivePhysReaders cfg).narrowBandReaders y aN)).depth ≤ midN.length := by
  have hCaps := Wave3GConcreteGoldenPhysReadersCm.setup_caps_fit_of_sixteen hSc h16
  obtain ⟨cUsed, hSplit, hUsedLe, _⟩ := reader_read_exact_prefix _ _ _ _ hpfxN
  have hTotalLen : (List.ofFn x.2.2).length = before + fresh := List.length_ofFn
  rw [hSplit, List.length_append] at hTotalLen
  have hPfxDepth : (pfxOfTail rh grh (B column)
      (concreteTailN column privateRates (adaptivePhysReaders cfg)) (x.1, x.2.1)).depth ≤
      before + ((rMainPool (u * v) (B column)).depth +
        (tailAfterSetupCap column (u * v) + mainCascadeCap column fresh (u * v) +
          wideQueueCap column fresh (u * v))) := by
    unfold pfxOfTail
    refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind (pfxScreens rh grh (x.1, x.2.1)) _
      ((rMainPool (u * v) (B column)).depth +
        (tailAfterSetupCap column (u * v) + mainCascadeCap column fresh (u * v) +
          wideQueueCap column fresh (u * v))) (fun s0 => ?_)).trans ?_
    · refine Wave3GConcretePhaseChronologyCm.reader_depth_bind (rMainPool (u * v) (B column)) _
        (tailAfterSetupCap column (u * v) + mainCascadeCap column fresh (u * v) +
          wideQueueCap column fresh (u * v)) (fun m0 => ?_)
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      have hSetup := tailAfterSetup_depth_le hSc (s0, m0)
      unfold concreteTailN
      refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind
        (Wave3GConcreteOpeningWiringCm.tailAfterSetup column (u * v) (s0, m0)) _
        (mainCascadeCap column fresh (u * v) + wideQueueCap column fresh (u * v)) (fun sOut => by
          refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind
            ((adaptivePhysReaders cfg).mainCascadeReader (s0, m0) sOut) _
            (wideQueueCap column fresh (u * v)) (fun mainRecs => by
              rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
              exact guardDepth_depth_le _ _ _)).trans ?_
          have hM : ((adaptivePhysReaders cfg).mainCascadeReader (s0, m0) sOut).depth ≤
              mainCascadeCap column fresh (u * v) := guardDepth_depth_le _ _ _
          omega)).trans ?_
      omega
    · omega
  have hAnyDepth : (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
      ((adaptivePhysReaders cfg).narrowBandReaders y aN)).depth ≤
      narrowSummaryCap column fresh (u * v) := by
    change (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
      (adaptiveBandReaders rh grh room column privateRates fresh cfg.stepSpecOf y aN)).depth ≤ _
    rw [anyBandMiss_adaptiveBandReaders_eq,
      Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
    exact adaptiveNarrowReader_depth_le_summaryCap rh grh room column fresh cfg.stepSpecOf
      (aN.1, aN.2.1.1.1) aN.2.2.1 aN.2.2.2
  have hSumCaps := hCaps.2.2.2
  unfold sparseTailBudget at hSumCaps
  have hUsedBound := hUsedLe.trans hPfxDepth
  omega

/-- Room-level eventual discharge of `bandAllow N x ≤ adaptiveBandDepthCap column s.toAdmitted.fresh (u * v)`,
`bandTkt N x ≤ 2 ^ (64 * N.size)`, `16 * setupCoinsCap ≤ s.toAdmitted.fresh`, and
`globalRecognitionCutoff rh grh` below every peeling band's lower/anchor/algebraic scale! -/
theorem adaptiveBandAllowance_and_cutoffs_eventual {X : ℕ → Type}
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
          ∀ x : X N, bandAllow N x ≤ adaptiveBandDepthCap column s.toAdmitted.fresh (u * v) := by
  let m1 : ℕ := column.descending.length + 1
  let scaledAllow : Cost X := fun N x => m1 * (bandAllow N x + 1)
  have hScaledRate : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) scaledAllow :=
    (Rate.c m1).left (hAllowRate.add ((Rate.c 1).widen hAllowRate.sign))
  filter_upwards [
    concreteBandAllowance_and_cutoffs_eventual rh grh room column privateRates z margin k
      zp mp mr genEq colEq auxEq privateSlack marginBase hclock
      scaledAllow bandTkt hScaledRate hTktRate hATktLe]
    with N ⟨hCutoffs, hTkt, hCapEv⟩
  refine ⟨hCutoffs, hTkt, ?_⟩
  intro u v _ _ odd pos hN s
  obtain ⟨h16, hScaledLe⟩ := hCapEv u v odd pos hN s
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  refine ⟨h16, fun x => ?_⟩
  have hScX := hScaledLe x
  dsimp only [scaledAllow] at hScX
  have hm1Pos : 0 < m1 := Nat.succ_pos _
  have hLe1 : m1 * (bandAllow N x + 1) ≤ narrowBandBudget column s.toAdmitted.fresh (u * v) :=
    hScX.trans (min_le_left _ _)
  have hLe2 : m1 * (bandAllow N x + 1) ≤
      narrowSummaryCap column s.toAdmitted.fresh (u * v) / m1 :=
    hScX.trans (min_le_right _ _)
  subst hN
  unfold adaptiveBandDepthCap
  refine le_min ?_ (le_min ?_ ?_)
  · rw [Nat.le_div_iff_mul_le hm1Pos, Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hLe1
  · have hSub : bandAllow (u * v) x ≤ m1 * (bandAllow (u * v) x + 1) := by
      have : 1 * bandAllow (u * v) x ≤ m1 * (bandAllow (u * v) x + 1) :=
        Nat.mul_le_mul hm1Pos (Nat.le_succ _)
      simpa using this
    exact hSub.trans hLe2
  · rw [Nat.le_div_iff_mul_le hm1Pos, Nat.mul_comm]
    have hSummaryLeWide :
        narrowSummaryCap column s.toAdmitted.fresh (u * v) ≤
          wideBudgetThird column s.toAdmitted.fresh (u * v) := by
      have hSummaryMul : m1 * (m1 * (bandAllow (u * v) x + 1)) ≤
          narrowSummaryCap column s.toAdmitted.fresh (u * v) :=
        (Nat.mul_le_mul_left m1 hLe2).trans (Nat.mul_div_le _ _)
      unfold narrowSummaryCap postSetupRemBudget sparseTailBudget wideBudgetThird at *
      omega
    have hSummaryMul : m1 * bandAllow (u * v) x ≤
        narrowSummaryCap column s.toAdmitted.fresh (u * v) := by
      have h1 : m1 * bandAllow (u * v) x ≤ m1 * (m1 * (bandAllow (u * v) x + 1)) :=
        Nat.mul_le_mul_left m1 (by
          have : 1 * bandAllow (u * v) x ≤ m1 * (bandAllow (u * v) x + 1) :=
            Nat.mul_le_mul hm1Pos (Nat.le_succ _)
          simpa using this)
      exact h1.trans ((Nat.mul_le_mul_left m1 hLe2).trans (Nat.mul_div_le _ _))
    exact hSummaryMul.trans hSummaryLeWide

/-! ### Section 5. Exact Step-for-Step Synchronization with `LaterBandChain` &
`Wave3GConcreteGoldenOddNarrowBandExecCm.buildConcreteTwoPassOddNarrow` -/

/-- Per-step coin-read agreement predicate between a `LaterBandChain` starting at band index `off`
(`off + js.length = m`) and an adaptive step reader family `stepReader`. -/
def LaterBandChainMatches
    {N base m : ℕ} {main : List (Record N)}
    {seed : Store CappedPrivateFirstBandCm.Port Cell}
    {c : Store AnchorBandBody.Tape Cell}
    {s : Store FreshSetupEntryCm.Tape Cell}
    {is : List ℕ} {firstKeys : List Cell}
    (stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut)
    {high : ℕ} {js : List Job}
    {pI fI pEI fEI : List NarrowOddCertificateSurveyCm.Item}
    {ks pv eK eP : List Cell} {b eB : Bool} {w : Stream}
    {bk : List Bool} {lt : ℕ} {lm : List Multi} {os : List BandReadOut}
    (off : ℕ) (hO : off + js.length = m) :
    LaterBandChain N main base seed c s is firstKeys high js pI fI ks pv b w
      pEI fEI eK eP eB bk lt lm os → Prop
  | .done _ _ _ _ _ _ => True
  | @LaterBandChain.step _ _ _ _ _ _ _ _ _ jsTail pI' fI' _ _ _ _ _ _ _ _ _ _ _ _ _
      head certsHead tail =>
    have hLt : off < m := by simp only [List.length_cons] at hO; omega
    (stepReader ⟨off, hLt⟩ pI' fI').read head.coins =
      some (⟨certsHead, head.report, head.first, head.newItems⟩, []) ∧
    LaterBandChainMatches stepReader (off + 1) (by simp only [List.length_cons] at hO; omega) tail

/-- Backward alignment: given a `LaterBandChain` across `jobs` starting at band index `offset`
(`offset + jobs.length = m`) whose per-band coin consumption matches `stepReader`,
`readAdaptiveBandsFrom stepReader offset pastItems frontItems` reads `cBack ++ midS` to
`some (laterOuts, midS)`! -/
theorem readAdaptiveBandsFrom_of_laterBandChain
    {N base high m : ℕ} {main : List (Record N)}
    {seed : Store CappedPrivateFirstBandCm.Port Cell}
    {c : Store AnchorBandBody.Tape Cell}
    {s : Store FreshSetupEntryCm.Tape Cell}
    {is : List ℕ} {firstKeys keys provenance endKeys endProgress : List Cell}
    {bad endBad : Bool} {jobs : List Job}
    {pastItems frontItems pastEndItems frontEndItems : List NarrowOddCertificateSurveyCm.Item}
    {w : Stream} {cBack : List Bool} {late : ℕ} {laterMulti : List Multi} {laterOuts : List BandReadOut}
    (stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut)
    (offset : ℕ) (hOff : offset + jobs.length = m)
    (chain : LaterBandChain N main base seed c s is firstKeys high jobs pastItems frontItems
      keys provenance bad w pastEndItems frontEndItems endKeys endProgress endBad
      cBack late laterMulti laterOuts)
    (hChainReads : LaterBandChainMatches stepReader offset hOff chain)
    (midS : List Bool) :
    (readAdaptiveBandsFrom stepReader offset pastItems frontItems).read (cBack ++ midS) =
      some (laterOuts, midS) := by
  induction chain generalizing offset with
  | done pI fI ks pv b w' =>
    have hGe : ¬ offset < m := by simp at hOff; omega
    rw [readAdaptiveBandsFrom, dite_eq_right hGe, List.nil_append]
    rfl
  | @step j js pI fI pEI fEI ks pv eK eP b eB w' back later rest restOuts head certsHead tail ih =>
    have hLt : offset < m := by simp only [List.length_cons] at hOff; omega
    obtain ⟨hHeadRead, hTailMatches⟩ := hChainReads
    rw [readAdaptiveBandsFrom, dite_eq_left hLt, List.append_assoc,
      Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨⟨certsHead, head.report, head.first, head.newItems⟩, back ++ midS, ?_, ?_⟩
    · simpa only [List.nil_append] using
        reader_read_append (stepReader ⟨offset, hLt⟩ pI fI) head.coins [] (back ++ midS) _ hHeadRead
    · rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      have hTailRead := ih (offset + 1) (by simp only [List.length_cons] at hOff; omega) hTailMatches
      exact ⟨restOuts, midS, hTailRead, rfl⟩

/-- Inductively contiguous descending job schedule `(firstJob :: restJobs)` from `high` down to `base`. -/
inductive ContiguousBandJobs (base : ℕ) : ℕ → List Job → Prop
  | nil : ContiguousBandJobs base base []
  | cons (j : Job) (js : List Job) :
      j.lower ≤ j.upper →
      ContiguousBandJobs base j.lower js →
      ContiguousBandJobs base j.upper (j :: js)

/-- Per-band concrete callback witness matching `buildSingleBandOddCallbackInputs` / `LaterBandStep`:
turns an exact single-band coin read `(stepReader idx pastItems frontItems).read coins = some (bOut, [])`
with `Draw.Covers w 0 coins` into `(NarrowOddHistoryCallbackCm.fixed true).Exec` and
`CofinalOddLiveRationalOrderCm.Band`! -/
structure SingleBandAdaptiveExec {N m : ℕ}
    (stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut)
    (main : List (Record N))
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) where
  step :
    ∀ (idx : Fin m) (bandJob : Job) (remJobs : List Job)
      (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
      (firstKeys keys provenance : List Cell) (bad : Bool)
      (w : Stream) (bOut : BandReadOut) (coins : List Bool),
      (stepReader idx pastItems frontItems).read coins = some (bOut, []) →
      Draw.Covers w 0 coins →
      ∃ (size demands : List Cell) (work : ℕ),
        CofinalOddLiveRationalOrderCm.Band main bandJob
          (NarrowOddCertificateSurveyCm.rows pastItems ++
            NarrowOddCertificateSurveyCm.rows frontItems)
          (NarrowOddCertificateSurveyCm.rows bOut.items) bOut.multis ∧
        (NarrowOddHistoryCallbackCm.fixed true).Exec
          (HistoryDemandEmitCm.surveyState
            (HistoryOpenedBandCm.state seed c s is bandJob remJobs
              (NarrowOddCertificateSurveyCm.rows pastItems)
              (NarrowOddCertificateSurveyCm.rows frontItems)
              firstKeys keys provenance bad) [] [])
          (HistoryDemandEmitCm.surveyState
            (HistoryBandRollCm.returned seed c s is bandJob remJobs
              (NarrowOddCertificateSurveyCm.rows pastItems)
              (NarrowOddCertificateSurveyCm.rows frontItems)
              (NarrowOddCertificateSurveyCm.rows bOut.items)
              firstKeys ((certificates bOut.multis).reverse ++ keys)
              provenance size demands (bad || missed bOut.bandReport)) [] [])
          coins work

/-- Helper folding `readAdaptiveBandsFrom` + `SingleBandAdaptiveExec` into a `LaterBandChain`
with exact `endBad = (bad || missed (laterOuts.flatMap BandReadOut.bandReport))` and
`mid = cBack ++ midS`! -/
private theorem buildLaterChain_of_adaptiveRead
    {N base high m : ℕ}
    {stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut}
    {main : List (Record N)}
    {seed : Store CappedPrivateFirstBandCm.Port Cell}
    {c : Store AnchorBandBody.Tape Cell}
    {s : Store FreshSetupEntryCm.Tape Cell}
    {is : List ℕ}
    (execStep : SingleBandAdaptiveExec stepReader main seed c s is)
    (firstKeys : List Cell)
    {jobs : List Job}
    (hJobs : ContiguousBandJobs base high jobs) :
    ∀ (offset : ℕ) (_hOff : offset + jobs.length = m)
      (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
      (keys provenance : List Cell) (bad : Bool)
      (w : Stream) (mid midS : List Bool) (outs : List BandReadOut),
      (readAdaptiveBandsFrom stepReader offset pastItems frontItems).read mid =
        some (outs, midS) →
      Draw.Covers w 0 mid →
      ∃ (pastEndItems frontEndItems : List NarrowOddCertificateSurveyCm.Item)
        (endKeys endProgress : List Cell) (cBack : List Bool) (late : ℕ)
        (laterMulti : List Multi),
        mid = cBack ++ midS ∧
        Nonempty (LaterBandChain N main base seed c s is firstKeys high jobs
          pastItems frontItems keys provenance bad w
          pastEndItems frontEndItems endKeys endProgress
          (bad || missed (outs.flatMap BandReadOut.bandReport))
          cBack late laterMulti outs) := by
  induction hJobs with
  | nil =>
    intro offset hOff pastItems frontItems keys provenance bad w mid midS outs hRead _
    have hGe : ¬ offset < m := by simp at hOff; omega
    rw [readAdaptiveBandsFrom, dite_eq_right hGe] at hRead
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hRead
    obtain ⟨rfl, rfl⟩ := hRead
    refine ⟨pastItems, frontItems, keys, provenance, [], 0, [], rfl, ?_⟩
    simpa only [List.flatMap_nil, missed, Bool.or_false] using
      ⟨LaterBandChain.done pastItems frontItems keys provenance bad w⟩
  | cons j js hDesc hRest ih =>
    intro offset hOff pastItems frontItems keys provenance bad w mid midS outs hRead hCov
    have hLt : offset < m := by simp only [List.length_cons] at hOff; omega
    rw [readAdaptiveBandsFrom, dite_eq_left hLt,
      Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRead
    obtain ⟨bHead, mid1, hHeadRead, hTailBind⟩ := hRead
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hTailBind
    obtain ⟨restOuts, mid2, hTailRead, hDone⟩ := hTailBind
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hDone
    obtain ⟨hOutsEq, hMid2Eq⟩ := hDone
    subst hOutsEq
    rw [hMid2Eq] at hTailRead
    obtain ⟨cHead, rfl, _, hHeadExact⟩ := reader_read_exact_prefix _ _ _ _ hHeadRead
    obtain ⟨hCovHead, hCovTail⟩ := covers_split_drop hCov
    obtain ⟨sizeH, demandsH, workH, hBandH, hScanH⟩ :=
      execStep.step ⟨offset, hLt⟩ j js pastItems frontItems firstKeys keys provenance bad
        w bHead cHead hHeadExact hCovHead
    let stepH : LaterBandStep N main seed c s is firstKeys j js
        (NarrowOddCertificateSurveyCm.rows pastItems)
        (NarrowOddCertificateSurveyCm.rows frontItems) keys provenance bad w := {
      descending := hDesc
      newItems := bHead.items
      first := bHead.multis
      size := sizeH
      demands := demandsH
      report := bHead.bandReport
      coins := cHead
      work := workH
      band := hBandH
      scan := hScanH
      fair := hCovHead
    }
    obtain ⟨pEI, fEI, eK, eP, cBackRest, lateRest, lmRest, rfl, ⟨tailChain⟩⟩ :=
      ih (offset + 1) (by simp only [List.length_cons] at hOff; omega)
        (pastItems ++ frontItems) bHead.items
        ((certificates bHead.multis).reverse ++ keys)
        ((BandProgressTapesCm.tagged sizeH demandsH).reverse ++ provenance)
        (bad || missed bHead.bandReport)
        (Fair.drop cHead.length w) mid1 midS restOuts hTailRead hCovTail
    have hBadAssoc :
        ((bad || missed bHead.bandReport) ||
          missed (restOuts.flatMap BandReadOut.bandReport)) =
        (bad || missed ((bHead :: restOuts).flatMap BandReadOut.bandReport)) := by
      simp only [List.flatMap_cons, LaterBandTargetLatchCm.missed_append, Bool.or_assoc]
    rw [hBadAssoc] at tailChain
    refine ⟨pEI, fEI, eK, eP, cHead ++ cBackRest,
      NarrowHistoryRollCm.fee j (NarrowOddCertificateSurveyCm.rows frontItems)
        (NarrowOddCertificateSurveyCm.rows bHead.items) sizeH demandsH workH + 2 + lateRest,
      bHead.multis ++ lmRest, (List.append_assoc _ _ _).symm, ?_⟩
    cases bHead with
    | mk certsB repB multisB itemsB =>
      exact ⟨LaterBandChain.step stepH certsB tailChain⟩

/-- Master forward bridge from `(adaptiveNarrowOfStep stepReader).read midN = some (out, midS)`
to `Wave3GConcreteGoldenOddNarrowBandExecCm.buildConcreteTwoPassOddNarrow`:
produces `d : TwoPassOddNarrowData N` matching the EXACT consumed coins `d.front ++ d.back`
(`midN = (d.front ++ d.back) ++ midS`), outputs `(firstMulti, laterMulti, pastEnd, frontEnd)`,
and failure latches `(d.firstBad || d.endBad) = missed out.report`! -/
theorem buildTwoPass_of_adaptiveNarrowRead
    {N base m : ℕ}
    {stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut}
    (mInst : Store Tape Cell)
    (seed : Store CappedPrivateFirstBandCm.Port Cell)
    (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (main : List (Record N))
    (firstJob : Job) (restJobs : List Job) (provenance : List Cell)
    (fair : Stream)
    (hDesc0 : firstJob.lower ≤ firstJob.upper)
    (hJobs : ContiguousBandJobs base firstJob.lower restJobs)
    (hLen : (firstJob :: restJobs).length = m)
    (execStep : SingleBandAdaptiveExec stepReader main seed c s is)
    (hStartOn : ∀ p,
      NarrowFirstResultHandoffCm.bank
        (HistoryDemandEmitCm.surveyState
          (HistoryOpenedBandCm.state seed c s is firstJob restJobs [] [] [] [] provenance false) [] []) [] p =
      mInst (historyPort p))
    (hOutBlankAll : ∀ (last : Store NarrowHistoryDensePortsCm.History Cell) (firstBad : Bool)
      (i : NarrowHistoryResultTransferCm.Item),
      resident (afterHistory mInst (NarrowFirstResultHandoffCm.bank last (latch firstBad))) (target i) = [])
    (midN midS : List Bool) (out : NarrowAfterWideOut)
    (hRead : (adaptiveNarrowOfStep stepReader).read midN = some (out, midS))
    (hCov : Draw.Covers fair 0 midN) :
    ∃ d : TwoPassOddNarrowData N,
      d.mInst = mInst ∧
      d.j = firstJob ∧
      d.js = restJobs ∧
      midN = (d.front ++ d.back) ++ midS ∧
      d.firstMulti = out.firstMulti ∧
      d.laterMulti = out.laterMulti ∧
      d.pastEnd = NarrowOddCertificateSurveyCm.rows out.pastItems ∧
      d.frontEnd = NarrowOddCertificateSurveyCm.rows out.frontItems ∧
      (d.firstBad || d.endBad) = missed out.report ∧
      (let r := buildOddNarrowReach d
       CofinalOddNarrowRunCm.block.Exec mInst
         (returned mInst (CofinalOddNarrowReachedClockCm.done r))
         (d.front ++ d.back) (CofinalOddNarrowReachedClockCm.work r) ∧
       Draw.Covers fair 0 (d.front ++ d.back) ∧
       CofinalOddTwoPassRationalReceiptCm.Finished main base firstJob.upper
         out.firstMulti out.laterMulti (CofinalOddNarrowReachedClockCm.done r)) := by
  have hPos : 0 < m := by simp only [List.length_cons] at hLen; omega
  unfold adaptiveNarrowOfStep at hRead
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRead
  obtain ⟨outs, midEnd, hBandsRead, hAsmDone⟩ := hRead
  simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hAsmDone
  obtain ⟨hOutEq, hMidEndEq⟩ := hAsmDone
  subst hOutEq
  rw [hMidEndEq] at hBandsRead
  rw [readAdaptiveBandsFrom, dite_eq_left hPos,
    Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hBandsRead
  obtain ⟨b0, midAfter0, hRead0, hRestBind⟩ := hBandsRead
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRestBind
  obtain ⟨laterOuts, midEnd', hLaterRead, hConsDone⟩ := hRestBind
  simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hConsDone
  obtain ⟨hOutsEq, hMidEnd'Eq⟩ := hConsDone
  subst hOutsEq
  rw [hMidEnd'Eq] at hLaterRead
  obtain ⟨cFront, rfl, _, hExact0⟩ := reader_read_exact_prefix _ _ _ _ hRead0
  obtain ⟨hCov0, hCovRest⟩ := covers_split_drop hCov
  obtain ⟨size0, demands0, early, hBand0, hScan0⟩ :=
    execStep.step ⟨0, hPos⟩ firstJob restJobs [] [] [] [] provenance false fair b0 cFront hExact0 hCov0
  have hBand0' : CofinalOddLiveRationalOrderCm.Band main firstJob []
      (NarrowOddCertificateSurveyCm.rows b0.items) b0.multis := hBand0
  have hScan0' : (NarrowOddHistoryCallbackCm.fixed true).Exec
      (HistoryDemandEmitCm.surveyState
        (HistoryOpenedBandCm.state seed c s is firstJob restJobs [] [] [] [] provenance false) [] [])
      (HistoryDemandEmitCm.surveyState
        (HistoryBandRollCm.returned seed c s is firstJob restJobs [] []
          (NarrowOddCertificateSurveyCm.rows b0.items)
          [] (certificates b0.multis).reverse provenance size0 demands0 (missed b0.bandReport)) [] [])
      cFront early := by
    simpa only [NarrowOddCertificateSurveyCm.rows, List.map_nil, List.append_nil, Bool.false_or]
      using hScan0
  obtain ⟨pastEndItems, frontEndItems, endKeys, endProgress, cBack, late, laterMulti, rfl, ⟨chain⟩⟩ :=
    buildLaterChain_of_adaptiveRead execStep (certificates b0.multis).reverse hJobs
      1 (by simp only [List.length_cons] at hLen; omega)
      [] b0.items [] ((BandProgressTapesCm.tagged size0 demands0).reverse ++ provenance) false
      (Fair.drop cFront.length fair) midAfter0 midS laterOuts
      (by simpa only [List.nil_append] using hLaterRead) hCovRest
  let firstBad := missed b0.bandReport
  let endBad := false || missed (laterOuts.flatMap BandReadOut.bandReport)
  let d : TwoPassOddNarrowData N := {
    mInst := mInst
    seed := seed
    c := c
    s := s
    is := is
    main := main
    base := base
    j := firstJob
    js := restJobs
    firstFront := NarrowOddCertificateSurveyCm.rows b0.items
    pastEnd := NarrowOddCertificateSurveyCm.rows pastEndItems
    frontEnd := NarrowOddCertificateSurveyCm.rows frontEndItems
    provenance := provenance
    size := size0
    demands := demands0
    endKeys := endKeys
    endProgress := endProgress
    firstBad := firstBad
    endBad := endBad
    fair := fair
    firstMulti := b0.multis
    laterMulti := laterMulti
    front := cFront
    back := cBack
    early := early
    late := late
    descending := hDesc0
    begin := hBand0'
    head := hScan0'
    aFair := hCov0
    tail := buildLaterChain chain
    hStartOn := hStartOn
    hOutBlank := fun i => hOutBlankAll _ _ i
  }
  obtain ⟨hExec, hCovNar, hFin⟩ :=
    Wave3GConcreteGoldenOddNarrowReachCm.twoPass_oddNarrow_exec_and_finished d
  obtain ⟨_, _, hAsm⟩ := laterBandChain_items_eq chain
  have hAsm0 := hAsm b0 rfl rfl
  have hBadEq : (d.firstBad || d.endBad) =
      missed (assembleNarrowAfterWide (b0 :: laterOuts)).report := by
    change (missed b0.bandReport || (false || missed (laterOuts.flatMap BandReadOut.bandReport))) =
      missed ((b0 :: laterOuts).flatMap BandReadOut.bandReport)
    simp only [Bool.false_or, List.flatMap_cons, LaterBandTargetLatchCm.missed_append]
  have hFirstMEq : d.firstMulti = (assembleNarrowAfterWide (b0 :: laterOuts)).firstMulti := rfl
  have hLaterMEq : d.laterMulti = (assembleNarrowAfterWide (b0 :: laterOuts)).laterMulti :=
    hAsm0.2.2.symm
  have hPastEq : d.pastEnd =
      NarrowOddCertificateSurveyCm.rows (assembleNarrowAfterWide (b0 :: laterOuts)).pastItems :=
    congrArg NarrowOddCertificateSurveyCm.rows hAsm0.1.symm
  have hFrontEq : d.frontEnd =
      NarrowOddCertificateSurveyCm.rows (assembleNarrowAfterWide (b0 :: laterOuts)).frontItems :=
    congrArg NarrowOddCertificateSurveyCm.rows hAsm0.2.1.symm
  refine ⟨d, rfl, rfl, rfl, (List.append_assoc _ _ _).symm,
    hFirstMEq, hLaterMEq, hPastEq, hFrontEq, hBadEq, ?_⟩
  refine ⟨hExec, hCovNar, ?_⟩
  simpa only [← hFirstMEq, ← hLaterMEq] using hFin

/-- Backward synchronization theorem: given Band 0 (`(stepReader ⟨0, hPos⟩ [] []).read cFront = some (b0, [])`)
and a `LaterBandChain` across `restJobs` (`1 + restJobs.length = m`) whose steps match `stepReader`,
`adaptiveNarrowOfStep stepReader` reads `(cFront ++ cBack) ++ midS` to
`some (assembleNarrowAfterWide (b0 :: laterOuts), midS)`! -/
theorem adaptiveNarrowOfStep_matches_twoPass
    {N base high m : ℕ} {main : List (Record N)}
    {seed : Store CappedPrivateFirstBandCm.Port Cell}
    {c : Store AnchorBandBody.Tape Cell}
    {s : Store FreshSetupEntryCm.Tape Cell}
    {is : List ℕ} {provenance endKeys endProgress : List Cell}
    {endBad : Bool} {restJobs : List Job}
    {pastEndItems frontEndItems : List NarrowOddCertificateSurveyCm.Item}
    {w : Stream} {cFront cBack : List Bool} {late : ℕ}
    {laterMulti : List Multi} {b0 : BandReadOut} {laterOuts : List BandReadOut}
    (stepReader : Fin m →
      List NarrowOddCertificateSurveyCm.Item →
      List NarrowOddCertificateSurveyCm.Item →
      Reader BandReadOut)
    (hLen : 1 + restJobs.length = m)
    (hPos : 0 < m := by omega)
    (hRead0 : (stepReader ⟨0, hPos⟩ [] []).read cFront = some (b0, []))
    (chain : LaterBandChain N main base seed c s is (certificates b0.multis).reverse
      high restJobs [] b0.items [] provenance false w
      pastEndItems frontEndItems endKeys endProgress endBad cBack late laterMulti laterOuts)
    (hChainReads : LaterBandChainMatches stepReader 1 hLen chain)
    (midS : List Bool) :
    (adaptiveNarrowOfStep stepReader).read ((cFront ++ cBack) ++ midS) =
      some (assembleNarrowAfterWide (b0 :: laterOuts), midS) := by
  unfold adaptiveNarrowOfStep
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨b0 :: laterOuts, midS, ?_, rfl⟩
  rw [readAdaptiveBandsFrom, dite_eq_left hPos, List.append_assoc,
    Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨b0, cBack ++ midS, ?_, ?_⟩
  · simpa only [List.nil_append] using
      reader_read_append (stepReader ⟨0, hPos⟩ [] []) cFront [] (cBack ++ midS) b0 hRead0
  · rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    have hLater := readAdaptiveBandsFrom_of_laterBandChain stepReader 1 hLen chain hChainReads midS
    exact ⟨laterOuts, midS, by simpa only [List.nil_append] using hLater, rfl⟩

end Wave3GConcreteGoldenAdaptiveNarrowCm

#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.reader_read_append
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.reader_read_exact_prefix
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.covers_split_drop
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.anyBandMiss_const_false
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.anyBandMiss_slotZero_succ
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveBandDepthCap_le_concreteBandDepthCap
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveBandDepthCap_mul_le_bandBudget
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveBandDepthCap_mul_le_summaryCap
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveBandDepthCap_mul_le_wideBudgetThird
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.readAdaptiveBandsFrom_depth_le
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveNarrowOfStep_depth_le
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.concreteAdaptiveBandStep_eq_on_clean
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveNarrowReader_depth_le_mul_adaptive
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveNarrowReader_depth_le_mul_concrete
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveNarrowReader_depth_le_bandBudget
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveNarrowReader_depth_le_summaryCap
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveNarrowReader_depth_le_wideBudgetThird
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.concreteAdaptiveBandStep_miss_mean_le
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.readAdaptiveBandsFrom_miss_mean_le
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveNarrowReader_miss_mean_le_mul_loss
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.m_mul_loss_times_2pow64_le_threshold
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.m_mul_loss_times_2pow64_le_threshold_eventual
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveSummaryReader_eq
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveBandReaders_depth_le
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveBandReaders_mean_le
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveBandReaders_mean_eventual
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.anyBandMiss_adaptiveBandReaders_eq
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.not_missed_of_anyBandMiss_false_adaptive
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveNarrowLeafReader_depth_le
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveNarrowLeafReader_read_embed
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.hTailNDepth_of_adaptivePhys
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.hTailSDepth_of_adaptivePhys
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.hNLen_of_adaptivePhys
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveBandAllowance_and_cutoffs_eventual
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.buildTwoPass_of_adaptiveNarrowRead
#print axioms Wave3GConcreteGoldenAdaptiveNarrowCm.adaptiveNarrowOfStep_matches_twoPass
