/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteAdmittedUnpackCm
public import Wave3GConcreteOpeningWiringCm
public import Wave3GConcreteGoldenStage2InstCm
public import Wave3GConcreteGoldenStage2ReadyCm
public import Wave3GConcreteGoldenStage3InstCm
public import Wave3GConcreteGoldenStage4InstCm
public import Wave3GConcreteGoldenOddNarrowReachCm
public import Wave3GConcreteGoldenStage3ExecPackCm_draft
public import Wave3GConcreteGoldenStage4ExecPackCm_draft
public import Wave3GConcreteGoldenExecInstCm_draft
public import Batteries.Tactic.OpenPrivate
import all Wave3GConcreteOpeningWiringCm
import all Wave3GConcreteGoldenExecInstCm_draft
import all PrivateThenSetupCm
import all GroupedAuxAfterMainCm
import all MainCofinalNoiseMountCm
import all NarrowOddHitSelectCm
import all RelaxedTerminalReaderCm

@[expose] public section

/-! Concrete Physical Stage 2–4 Coin Readers, Depth Caps, & `Stage34ExecInstBundle` Bridge
(`Wave3GConcreteGoldenPhysReadersCm`):

1. **Setup-Tail & Post-Setup Coin-Depth Caps**:
   - Proves `(tailAfterSetup column (u * v) p).depth ≤ tailAfterSetupCap column (u * v)` under
     `SetupScales`, and splits `sparseTailBudget column fresh (u * v) - tailAfterSetupCap`
     into explicit caps `(mainCascadeCap, wideQueueCap, narrowSummaryCap)` so
     `(concreteTailS column privateRates phys p).depth ≤ sparseTailBudget column fresh (u * v)`
     AND `(concreteTailN column privateRates phys p).depth ≤ narrowTailBudget column fresh (u * v)`
     AND `(concreteWideMidStep ...).depth ≤ wideBudgetThird column fresh (u * v)` hold for all `p`!
2. **Concrete `wideRawOf` & `concretePhysReaders : PhysicalStage34Readers`**:
   - `concreteWideRawOf`: canonical Wide sample witness matching `rWideProbe` (`exactBits (probeFuel N)`)
     on every `SetupOpened`.
   - `guardedMainCascadeReader`: runs `concreteMainJobOf`'s `job.reader` (`MainJoinedSignedDriverCm.readRows`)
     guarded by `guardDepth (mainCascadeCap ...) []`, independent of `y` via `concreteMainJobOf_y_irrel`.
   - `guardedWideQueueReader`: decodes `sOut.1.2 : Option FreshAuxReachedLawCm.Raw` via
     `wideKeepConcrete` / `wideMountConcrete` and runs `WideReachedQueueBookCm.reader` guarded by
     `guardDepth (wideQueueCap ...) []`.
   - `guardedNarrowSummaryReader`: runs `Wave3GConcreteGoldenOddNarrowReachCm.narrowAfterWide`
     guarded by `guardDepth (narrowSummaryCap ...) dfltNarrowAfterWideOut`.
   - `bandMissReaderOfBandReadOut` & `anyBandMiss_eq_narrowAfterWide`: proves that running
     `Wave3GAuxiliaryLossCm.anyBandMiss` on per-band miss projections consumes the exact same coins
     as `narrowAfterWide` and outputs `LaterBandTargetLatchCm.missed res.report`, giving `hMissLatch`
     (`anyBandMiss = some (false, remMiss) → ¬ LaterBandTargetLatchCm.missed res.report`) automatically!
   - `concreteLedgerOfSummary` & `buildStage4ConcreteLedger_irrel_ready`: proves
     `buildStage4ConcreteLedger` is `rfl`-invariant across `(columns, ready, hCost)`, enabling a
     clean deterministic `ledgerOfSummary` satisfying `Stage34ExecInstBundle.hRefEq`!
3. **Concrete Reader Evaluation & `ConcreteNarrowMultiCert` Bridges for `Stage34ExecInstBundle`**:
   - `hTailSDepth_of_phys`, `hTailNDepth_of_phys`, `hWideMidStepDepth_of_phys`.
   - `hMainRead_of_phys`, `hWideRead_of_phys`, `hNarRead_of_phys`, `hWideMidStep_read_of_phys`.
   - `concreteNarrowMultiCert_of_fields`, `concreteNarrowMultiCert_of_twoPass`,
     `narrow_report_no_miss_of_clean_and_no_gap`. -/
noncomputable section
namespace Wave3GConcreteGoldenPhysReadersCm

open Filter Real BitTape BitXCode BitYBackend BitTape.Packing
open TreeIO (tape width)
open FairStoppedSuffix FairStoppedSuffix.Reader
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open RationalBandSpecsCm (value)
open CofinalGeneratedRoomCm (Room)
open CofinalScheduleBudgetSplitCm (publicBudget)
open KalaiCompositeRow (Classes classEquiv canonical)
open Wave3GPrivateTenCenteredVisit (raw)
open CofinalIdealWinningFloorCm (Seeded)
open CappedPrivateDescendantDemandCm (Record frame)
open InitialMainSignedLedgerCm (ReachedRow)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open PrivateMixedDriverTailCm (Ledger)
open NativeMixedLedger (Family FieldSlot slotID)
open ReachedNarrowMultiRuleFramesCm (Multi)
open LaterBandTargetLatchCm (missed)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain nGrp MGrp nWide MWide auxCount probeFuel
   pfxScreens pfxOfTail pfxWidePool pfxAfterSetup
   rMainPool rMainProbe rGroupedPool rGroupedProbe rWidePool rWideProbe
   tailGroupedPool tailGroupedProbe tailWidePool tailWideProbe tailAfterSetup
   setupCoinsCap SetupScales SetupOpened wideAcceptedField)
open Wave3GConcreteGoldenStages23Cm (WidePoolOut)
open Wave3GConcreteGoldenStage2InstCm (concreteMainJobOf)
open Wave3GConcreteGoldenStage3InstCm
  (guardDepth guardDepth_depth_le guardDepth_eq
   guardBandReader guardBandReader_depth_le guardBandReader_eq
   reader_depth_bind_reachable
   wideTop wideColumns wideKeepConcrete wideMountConcrete
   wideBudgetThird narrowTailBudget narrowBandBudget)
open Wave3GConcreteGoldenStage4InstCm
  (emptyLedger sparseTailBudget concreteFamilyOfOpened)
open Wave3GConcreteGoldenOddNarrowReachCm
  (NarrowMultiCertFields narrowMultiCert_from_commit_and_reports
   BandReadOut NarrowAfterWideOut readBandsFrom assembleNarrowAfterWide
   narrowAfterWide narrowAfterWide_depth_le narrowAfterWide_read_coins
   missed_eq_false_iff narrowBand_no_miss_of_same_word_clean)
open Wave3GConcreteGoldenStage3ExecPackCm
  (PhysicalStage34Readers SetupTailOut NarrowTailOut
   concreteTailN concreteTailS concreteWideMidStep concreteWideMidStep_read
   pfxOfTail_concreteTailN_read pfxOfTail_concreteTailS_read)
open Wave3GConcreteGoldenExecInstCm
  (concreteCountCall ReadyPeelFits ConcreteMainOriginCert ConcreteWideItemsCert
   ConcreteNarrowMultiCert buildStage4ConcreteLedger)
open private rMainPool_depth_le rMainProbe_depth_le rGroupedPool_depth_le
  rGroupedProbe_depth_le rWidePool_depth_le rWideProbe_depth_le
  from Wave3GConcreteOpeningWiringCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 3000000

attribute [local irreducible]
  Wave3GExactAuxDegree.degree
  BitYBaseCalls.initBody
  GroupedAuxNumeralsCm.groups
  FixedCompactProbeBudgetCm.fuel
  AuxiliaryPrintedScales.height
  LatePrivateCutoffs.units

/-! ### Section 1. Setup-Tail & Post-Setup Coin-Depth Caps (`hTailSDepth` / `hTailNDepth`) -/

/-- Exact deterministic depth upper bound for `tailAfterSetup column N p` (all 5 setup sub-stages
after `rMainPool`: `rMainProbe`, `rGroupedPool`, `rGroupedProbe`, `rWidePool`, `rWideProbe`). -/
def tailAfterSetupCap (column : Parameters) (N : ℕ) : ℕ :=
  probeFuel N + 160 * N.size ^ 38 * (auxCount column N + 1) + probeFuel N +
    20 * N.size ^ 37 + probeFuel N

theorem setupCoinsCap_eq_add (column : Parameters) (N : ℕ) :
    setupCoinsCap (auxCount column N) N = 20 * N.size ^ 37 + tailAfterSetupCap column N := by
  unfold setupCoinsCap tailAfterSetupCap
  omega

/-- Uniform upper bound on `(tailAfterSetup column N p).depth` for EVERY `p`, discharged directly
from `SetupScales rh grh column k N`! -/
theorem tailAfterSetup_depth_le {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column : Parameters} {k N : ℕ} [NeZero N]
    (hSc : SetupScales rh grh column k N)
    (p : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) :
    (tailAfterSetup column N p).depth ≤ tailAfterSetupCap column N := by
  have hMainPr : (rMainProbe N p.2).depth ≤ probeFuel N :=
    rMainProbe_depth_le N p.2
  have hGrpPool : (rGroupedPool column N).depth ≤
      160 * N.size ^ 38 * (auxCount column N + 1) :=
    rGroupedPool_depth_le column N hSc.hpos hSc.h64 (by have := hSc.hdeg2Grp; omega) hSc.hradAux
  have hWidePool : (rWidePool (B column) N).depth ≤ 20 * N.size ^ 37 :=
    rWidePool_depth_le (B column) N hSc.hpos hSc.h64 (by have := hSc.hdeg2Wide; omega) hSc.hradAux
  have hTGrpProbe : (tailGroupedProbe column N p).depth ≤
      probeFuel N + 160 * N.size ^ 38 * (auxCount column N + 1) := by
    unfold tailGroupedProbe
    refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind (rMainProbe N p.2) _
      (160 * N.size ^ 38 * (auxCount column N + 1)) (fun wMain => by
        rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
        exact hGrpPool)).trans ?_
    omega
  have hTWidePool : (tailWidePool column N p).depth ≤
      probeFuel N + 160 * N.size ^ 38 * (auxCount column N + 1) + probeFuel N := by
    unfold tailWidePool
    refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind (tailGroupedProbe column N p) _
      (probeFuel N) (fun c4 => by
        rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
        exact rGroupedProbe_depth_le N c4.2)).trans ?_
    omega
  have hTWideProbe : (tailWideProbe column N p).depth ≤
      probeFuel N + 160 * N.size ^ 38 * (auxCount column N + 1) + probeFuel N +
        20 * N.size ^ 37 := by
    unfold tailWideProbe
    refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind (tailWidePool column N p) _
      (20 * N.size ^ 37) (fun c5 => by
        rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
        exact hWidePool)).trans ?_
    omega
  unfold tailAfterSetup tailAfterSetupCap
  refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind (tailWideProbe column N p) _
    (probeFuel N) (fun c6 => by
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact rWideProbe_depth_le (B column) N c6.2)).trans ?_
  omega

/-- Remaining Stage 2–3 coin budget inside `sparseTailBudget` after `tailAfterSetupCap`. -/
def postSetupRemBudget (column : Parameters) (fresh N : ℕ) [NeZero N] : ℕ :=
  sparseTailBudget column fresh N - tailAfterSetupCap column N

/-- Coin-depth cap for `mainCascadeReader`: fits BOTH `postSetupRemBudget / 3` AND
`wideBudgetThird - probeFuel N` (so `concreteWideMidStep` fits `wideBudgetThird`!). -/
def mainCascadeCap (column : Parameters) (fresh N : ℕ) [NeZero N] : ℕ :=
  min (postSetupRemBudget column fresh N / 3)
    (wideBudgetThird column fresh N - probeFuel N)

/-- Coin-depth cap for `wideQueueReader`: fits BOTH `postSetupRemBudget / 3` AND
`wideBudgetThird`. -/
def wideQueueCap (column : Parameters) (fresh N : ℕ) [NeZero N] : ℕ :=
  min (postSetupRemBudget column fresh N / 3) (wideBudgetThird column fresh N)

/-- Coin-depth cap for `narrowSummaryReader`: `postSetupRemBudget / 3`. -/
def narrowSummaryCap (column : Parameters) (fresh N : ℕ) [NeZero N] : ℕ :=
  postSetupRemBudget column fresh N / 3

/-- Whenever `tailAfterSetupCap ≤ sparseTailBudget`, the sum of setup-tail + Main + Wide + Narrow
caps fits inside `sparseTailBudget` (and `narrowTailBudget`, which is definitionally equal). -/
theorem postSetup_caps_sum_le (column : Parameters) (fresh N : ℕ) [NeZero N]
    (hFit : tailAfterSetupCap column N ≤ sparseTailBudget column fresh N) :
    tailAfterSetupCap column N + mainCascadeCap column fresh N +
      wideQueueCap column fresh N + narrowSummaryCap column fresh N ≤
      sparseTailBudget column fresh N := by
  have h1 : mainCascadeCap column fresh N ≤ postSetupRemBudget column fresh N / 3 :=
    min_le_left _ _
  have h2 : wideQueueCap column fresh N ≤ postSetupRemBudget column fresh N / 3 :=
    min_le_left _ _
  have h3 : narrowSummaryCap column fresh N = postSetupRemBudget column fresh N / 3 := rfl
  unfold postSetupRemBudget at h1 h2 h3
  omega

/-- Whenever `16 * setupCoinsCap (auxCount column N) N ≤ fresh` and `SetupScales` holds, all four
setup-vs-budget inequalities hold simultaneously (`tailAfterSetupCap ≤ sparseTailBudget`,
`probeFuel N ≤ wideBudgetThird`, `probeFuel N + mainCascadeCap ≤ wideBudgetThird`, and the
combined Stage 1–3 sum `≤ sparseTailBudget`)! -/
theorem setup_caps_fit_of_sixteen {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column : Parameters} {k fresh N : ℕ} [NeZero N]
    (hSc : SetupScales rh grh column k N)
    (h16 : 16 * setupCoinsCap (auxCount column N) N ≤ fresh) :
    tailAfterSetupCap column N ≤ sparseTailBudget column fresh N ∧
    probeFuel N ≤ wideBudgetThird column fresh N ∧
    probeFuel N + mainCascadeCap column fresh N ≤ wideBudgetThird column fresh N ∧
    tailAfterSetupCap column N + mainCascadeCap column fresh N +
      wideQueueCap column fresh N + narrowSummaryCap column fresh N ≤
      sparseTailBudget column fresh N := by
  have hMainPool : (rMainPool N (B column)).depth ≤ 20 * N.size ^ 37 :=
    rMainPool_depth_le N (B column) hSc.hpos hSc.h64 (by have := hSc.hdeg2Main; omega) hSc.hradMain
  have hCapEq := setupCoinsCap_eq_add column N
  have hTailLe : tailAfterSetupCap column N ≤ sparseTailBudget column fresh N := by
    unfold sparseTailBudget
    omega
  have hProbeLeCap : probeFuel N ≤ setupCoinsCap (auxCount column N) N := by
    unfold setupCoinsCap; omega
  have hProbeLeThird : probeFuel N ≤ wideBudgetThird column fresh N := by
    unfold wideBudgetThird; omega
  have hMidLe : probeFuel N + mainCascadeCap column fresh N ≤ wideBudgetThird column fresh N := by
    have hM : mainCascadeCap column fresh N ≤ wideBudgetThird column fresh N - probeFuel N :=
      min_le_right _ _
    omega
  exact ⟨hTailLe, hProbeLeThird, hMidLe, postSetup_caps_sum_le column fresh N hTailLe⟩

/-! ### Section 2. Concrete `wideRawOf`, `concreteMainCascadeReader`, `concreteWideQueueReader`,
`concreteNarrowSummaryReader`, and `concretePhysReaders` -/

/-- Canonical `wideRawOf : WidePoolOut → Option FreshAuxReachedLawCm.Raw` returning an accepted
Wide raw sample whenever one exists (so `rWideProbe` is ALWAYS `exactBits (probeFuel N)` on any
`SetupOpened`, matching `setupOut.wide.hWideExact`!). -/
def concreteWideRawOf (N : ℕ) [NeZero N] (column : Parameters) :
    WidePoolOut → Option FreshAuxReachedLawCm.Raw :=
  fun _ =>
    if h : ∃ raw : FreshAuxReachedLawCm.Raw,
        (wideAcceptedField N (nWide (B column) N) (some raw)).isSome = true
    then some (Classical.choose h)
    else none

/-- Whenever any accepted Wide field sample exists, `rWideProbe` on `concreteWideRawOf N column a`
is definitionally `(exactBits (probeFuel N)).bind (fun word => .done (some word))`. -/
theorem rWideProbe_concreteWideRawOf (N : ℕ) [NeZero N] (column : Parameters)
    (a : WidePoolOut)
    (hEx : ∃ raw : FreshAuxReachedLawCm.Raw,
      (wideAcceptedField N (nWide (B column) N) (some raw)).isSome = true) :
    rWideProbe (B column) N (concreteWideRawOf N column a) =
      (Wave3GAuxOneSlotAndProbeCm.exactBits (probeFuel N)).bind fun word => .done (some word) := by
  unfold concreteWideRawOf rWideProbe
  rw [dite_eq_left hEx]
  have hSome := Classical.choose_spec hEx
  cases hW : wideAcceptedField N (nWide (B column) N) (some (Classical.choose hEx)) with
  | none => simp [hW] at hSome
  | some leaf => rfl

/-- On any `SetupOpened`, `rWideProbe (B column) (u * v) (concreteWideRawOf (u * v) column a)` reads
`setupOut.wide.afterWidePool` to `(some setupOut.wide.wordWide, setupOut.wide.afterWideProbe)`! -/
theorem rWideProbe_concreteWideRawOf_read_of_setupOpened
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : CofinalPrivateHistoryPlanCm.History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (a : WidePoolOut) :
    (rWideProbe (B column) (u * v) (concreteWideRawOf (u * v) column a)).read
      setupOut.wide.afterWidePool =
      some (some setupOut.wide.wordWide, setupOut.wide.afterWideProbe) := by
  have hEx : ∃ raw : FreshAuxReachedLawCm.Raw,
      (wideAcceptedField (u * v) (nWide (B column) (u * v)) (some raw)).isSome = true := by
    refine ⟨((setupOut.wide.QWide, setupOut.wide.rWide), setupOut.wide.xsWide), ?_⟩
    simp [setupOut.wide.hWideAccepted]
  rw [rWideProbe_concreteWideRawOf (u * v) column a hEx,
    Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  exact ⟨setupOut.wide.wordWide, setupOut.wide.afterWideProbe, setupOut.wide.hWideExact, rfl⟩

/-- `concreteMainJobOf` is independent of its `y` argument by `rfl`! -/
theorem concreteMainJobOf_y_irrel
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (k : ℕ)
    (odd : Odd (u * v)) (hfit4 : 4 ≤ MMain (u * v))
    {built : T} (hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built)
    (lo hi : ℕ)
    (y₁ y₂ : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (a : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × SetupTailOut) :
    concreteMainJobOf rh grh column privateRates k odd hfit4 hgood lo hi y₁ a =
      concreteMainJobOf rh grh column privateRates k odd hfit4 hgood lo hi y₂ a :=
  by rfl

/-- Canonical `Record (u * v)` decoder inverting `frame lo hi` via `Function.invFun`. -/
def canonicalDecodeRec {N : ℕ} (lo hi : ℕ) : T → Record N :=
  @Function.invFun (Record N) T ⟨(0, .failed)⟩ (frame lo hi)

/-- Unguarded concrete Stage-2 Main cascade reader depending ONLY on `(p, sOut)`. -/
def rawMainCascadeReader
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (k : ℕ)
    (odd : Odd (u * v)) (hfit4 : 4 ≤ MMain (u * v))
    {built : T} (hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built)
    (loMain hiMain minRows : ℕ)
    (decodeRec : T → Record (u * v))
    (p : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (sOut : SetupTailOut) : Reader (List (Record (u * v))) :=
  match concreteMainJobOf rh grh column privateRates k odd hfit4 hgood loMain hiMain
      (1, fun _ => 1) (p, sOut) with
  | none => .done []
  | some job =>
      job.reader.bind fun receipts =>
        let numbered := receipts.map decodeRec
        let picked := ((numbered.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take
          (2 * minRows)
        .done (picked.map Prod.fst)

/-- Depth-guarded concrete Stage-2 Main cascade reader capped at `mainCascadeCap`. -/
def guardedMainCascadeReader
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (k fresh : ℕ)
    (odd : Odd (u * v)) (hfit4 : 4 ≤ MMain (u * v))
    {built : T} (hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built)
    (loMain hiMain minRows : ℕ)
    (decodeRec : T → Record (u * v))
    (p : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (sOut : SetupTailOut) : Reader (List (Record (u * v))) :=
  guardDepth (mainCascadeCap column fresh (u * v)) []
    (rawMainCascadeReader rh grh column privateRates k odd hfit4 hgood
      loMain hiMain minRows decodeRec p sOut)

/-- Unguarded concrete Stage-3 Wide direct queue reader reading `sOut.1.2` (`outWide`) via
`wideKeepConcrete` / `wideMountConcrete`. -/
def rawWideQueueReader
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (margin : ℚ)
    (_p : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (sOut : SetupTailOut) (mainRecs : List (Record (u * v))) :
    Reader (List (Outcome (u * v) Word)) :=
  match sOut.1.2 with
  | none => .done []
  | some ((Q, r), xs) =>
      if wideKeepConcrete column (u * v) Q r xs then
        WideReachedQueueBookCm.reader
          (wideMountConcrete rh grh column margin (u * v) Q r xs)
          (WideMainDemandCm.primes (wideTop (u * v))
            (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs)
      else .done []

/-- Depth-guarded concrete Stage-3 Wide direct queue reader capped at `wideQueueCap`. -/
def guardedWideQueueReader
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (margin : ℚ) (fresh : ℕ)
    (p : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (sOut : SetupTailOut) (mainRecs : List (Record (u * v))) :
    Reader (List (Outcome (u * v) Word)) :=
  guardDepth (wideQueueCap column fresh (u * v)) []
    (rawWideQueueReader rh grh column margin p sOut mainRecs)

/-- Default fallback value for `NarrowAfterWideOut`. -/
def dfltNarrowAfterWideOut : NarrowAfterWideOut :=
  ⟨[], [], [], [], [], []⟩

/-- Depth-guarded concrete Stage-3 Two-Pass Odd-Narrow summary reader (`narrowAfterWide` capped
at `narrowSummaryCap`). -/
def guardedNarrowSummaryReader
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (fresh : ℕ)
    (bandReaders :
      CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
        NarrowTailOut u v → Fin column.descending.length → Reader BandReadOut)
    (p : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (nOut : NarrowTailOut u v) : Reader NarrowAfterWideOut :=
  guardDepth (narrowSummaryCap column fresh (u * v)) dfltNarrowAfterWideOut
    (narrowAfterWide (bandReaders p nOut))

/-- Per-band boolean miss projection of a `BandReadOut` reader: runs `r` and returns
`LaterBandTargetLatchCm.missed out.bandReport`. -/
def bandMissReaderOfBandReadOut (r : Reader BandReadOut) : Reader Bool :=
  r.bind fun out => .done (missed out.bandReport)

theorem bandMissReaderOfBandReadOut_depth (r : Reader BandReadOut) :
    (bandMissReaderOfBandReadOut r).depth = r.depth :=
  Wave3GConcretePhaseChronologyCm.reader_depth_bind_done r (fun out => missed out.bandReport)

/-- Helper: `readBandsFrom` shifted by `j` agrees with `anyBandMiss` on `m - j` bands! -/
private theorem readBandsFrom_and_anyBandMiss :
    ∀ (d : ℕ) {m j : ℕ} (hEq : m - j = d)
      (br : Fin m → Reader BandReadOut)
      (bits rem : List Bool) (outs : List BandReadOut),
      (readBandsFrom br j).read bits = some (outs, rem) →
      (Wave3GAuxiliaryLossCm.anyBandMiss d
        (fun i : Fin d => bandMissReaderOfBandReadOut (br ⟨j + i.val, by omega⟩))).read bits =
        some (missed (outs.flatMap BandReadOut.bandReport), rem)
  | 0, m, j, hEq, br, bits, rem, outs, hRead => by
    have hGe : ¬ j < m := by omega
    rw [readBandsFrom, dite_eq_right hGe] at hRead
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hRead
    obtain ⟨rfl, rfl⟩ := hRead
    rfl
  | d + 1, m, j, hEq, br, bits, rem, outs, hRead => by
    have hLt : j < m := by omega
    rw [readBandsFrom, dite_eq_left hLt] at hRead
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRead
    obtain ⟨out0, mid1, h0, hRest⟩ := hRead
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRest
    obtain ⟨restOuts, mid2, hTail, hDone⟩ := hRest
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hDone
    obtain ⟨rfl, rfl⟩ := hDone
    have hIH := readBandsFrom_and_anyBandMiss d (m := m) (j := j + 1) (by omega)
      br mid1 mid2 restOuts hTail
    unfold Wave3GAuxiliaryLossCm.anyBandMiss
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨missed out0.bandReport, mid1, ?_, ?_⟩
    · unfold bandMissReaderOfBandReadOut
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      exact ⟨out0, mid1, by simpa using h0, rfl⟩
    · rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      have hFunEq : (fun i : Fin d => bandMissReaderOfBandReadOut (br ⟨j + i.succ.val, by omega⟩)) =
          (fun i : Fin d => bandMissReaderOfBandReadOut (br ⟨j + 1 + i.val, by omega⟩)) := by
        funext i; congr 2; ext; dsimp; omega
      rw [hFunEq]
      refine ⟨missed (restOuts.flatMap BandReadOut.bandReport), mid2, hIH, ?_⟩
      simp only [Reader.read, List.flatMap_cons, LaterBandTargetLatchCm.missed_append]

/-- Exact coin-and-latch synchronization between `narrowAfterWide` and
`Wave3GAuxiliaryLossCm.anyBandMiss` on `bandMissReaderOfBandReadOut`:
if `narrowAfterWide br` reads `midN` returning `(res, midS)`, then `anyBandMiss` reads the EXACT
same coins `midN` returning `(LaterBandTargetLatchCm.missed res.report, midS)`! -/
theorem anyBandMiss_eq_narrowAfterWide {m : ℕ}
    (br : Fin m → Reader BandReadOut)
    (midN midS : List Bool) (res : NarrowAfterWideOut)
    (hNar : (narrowAfterWide br).read midN = some (res, midS)) :
    (Wave3GAuxiliaryLossCm.anyBandMiss m (fun i => bandMissReaderOfBandReadOut (br i))).read midN =
      some (missed res.report, midS) := by
  unfold narrowAfterWide at hNar
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hNar
  obtain ⟨outs, mid', hOuts, hDone⟩ := hNar
  simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hDone
  obtain ⟨rfl, rfl⟩ := hDone
  have hMain := readBandsFrom_and_anyBandMiss m (m := m) (j := 0) (Nat.sub_zero m)
    br midN mid' outs hOuts
  have hFun : (fun i : Fin m => bandMissReaderOfBandReadOut (br ⟨0 + i.val, by omega⟩)) =
      (fun i : Fin m => bandMissReaderOfBandReadOut (br i)) := by
    funext i; congr 2; ext; simp
  rw [hFun] at hMain
  have hRepEq : (assembleNarrowAfterWide outs).report = outs.flatMap BandReadOut.bandReport := by
    cases outs <;> rfl
  rwa [hRepEq]

/-- Automatic `hMissLatch` corollary: whenever `narrowAfterWide br` reads `(res, midS)` on `midN`
and `anyBandMiss` returns `false` on `midN`, `¬ LaterBandTargetLatchCm.missed res.report` holds! -/
theorem not_missed_of_anyBandMiss_false {m : ℕ}
    (br : Fin m → Reader BandReadOut)
    (midN midS remMiss : List Bool) (res : NarrowAfterWideOut)
    (hNar : (narrowAfterWide br).read midN = some (res, midS))
    (hFalse : (Wave3GAuxiliaryLossCm.anyBandMiss m
      (fun i => bandMissReaderOfBandReadOut (br i))).read midN = some (false, remMiss)) :
    ¬ missed res.report := by
  have hSync := anyBandMiss_eq_narrowAfterWide br midN midS res hNar
  rw [hSync] at hFalse
  simp only [Option.some.injEq, Prod.mk.injEq] at hFalse
  simp [hFalse.1]

/-- Canonical `trimmedMainOf` extracting the Stage-2 trimmed Main demand list `mainRecs`
embedded into `mm.2.2` by `concreteWideMidStep` (`embedRecordsInWidePoolOut a mainRecs`)! -/
def canonicalTrimmedMainOf {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (privateRates : Parameters)
    (_y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (_a mm : WidePoolOut) : List (Record (u * v)) :=
  Wave3GConcreteGoldenStage3ExecPackCm.extractRecordsFromWidePoolOut (u * v) mm

theorem canonicalTrimmedMainOf_embed {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (privateRates : Parameters)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (a : WidePoolOut) (rs : List (Record (u * v))) :
    canonicalTrimmedMainOf privateRates y a
      (Wave3GConcreteGoldenStage3ExecPackCm.embedRecordsInWidePoolOut a rs) = rs :=
  Wave3GConcreteGoldenStage3ExecPackCm.extractRecordsFromWidePoolOut_embed a rs

/-- Configuration bundle assembling `concretePhysReaders : PhysicalStage34Readers`. -/
structure PhysReadersConfig
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (margin : ℚ) (k fresh : ℕ)
    (odd : Odd (u * v)) (hfit4 : 4 ≤ MMain (u * v))
    {built : T} (hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built) where
  loMain : ℕ
  hiMain : ℕ
  minRows : ℕ
  rowCount : ℕ
  decodeRec : T → Record (u * v)
  trimmedMainOf :
    Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → WidePoolOut → List (Record (u * v)) :=
    canonicalTrimmedMainOf privateRates
  bandReaders :
    CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
      NarrowTailOut u v → Fin column.descending.length → Reader BandReadOut
  narrowLeafReader :
    Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → WidePoolOut → RelaxedDispatchCm.Mount (u * v) →
      List (Outcome (u * v) Word) → Reader CofinalWideFirstErasureCm.Leaf
  ledgerExtract :
    Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
        (NarrowTailOut u v × NarrowAfterWideOut) →
      Option (Ledger (u * v))

/-- Concrete `PhysicalStage34Readers` built from `PhysReadersConfig` using depth-guarded
`guardedMainCascadeReader`, `guardedWideQueueReader`, `guardedNarrowSummaryReader`,
canonical `bandMissReaderOfBandReadOut`, and `ledgerExtract.getD (emptyLedger (u * v))`! -/
def concretePhysReaders
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {k fresh : ℕ}
    {odd : Odd (u * v)} {hfit4 : 4 ≤ MMain (u * v)}
    {built : T} {hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built}
    (cfg : PhysReadersConfig rh grh column privateRates margin k fresh odd hfit4 hgood) :
    PhysicalStage34Readers (u := u) (v := v) column privateRates where
  rowCount := cfg.rowCount
  mainCascadeReader := guardedMainCascadeReader rh grh column privateRates k fresh odd hfit4 hgood
    cfg.loMain cfg.hiMain cfg.minRows cfg.decodeRec
  trimmedMainOf := cfg.trimmedMainOf
  wideQueueReader := guardedWideQueueReader rh grh column margin fresh
  narrowBandReaders := fun _ a i => bandMissReaderOfBandReadOut (cfg.bandReaders a.1 a.2 i)
  narrowLeafReader := cfg.narrowLeafReader
  NarrowSummary := NarrowAfterWideOut
  dfltNarrowSummary := dfltNarrowAfterWideOut
  narrowSummaryReader := guardedNarrowSummaryReader column fresh cfg.bandReaders
  ledgerOfSummary := fun y t => (cfg.ledgerExtract y t).getD (emptyLedger (u * v))

/-! ### Section 3. Depth, Evaluation, and Ledger-Invariance Theorems for `Stage34ExecInstBundle` -/

/-- Uniform `concreteTailN` depth bound (`≤ narrowTailBudget column fresh (u * v)` for all `p`). -/
theorem hTailNDepth_of_phys
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {k fresh : ℕ}
    {odd : Odd (u * v)} {hfit4 : 4 ≤ MMain (u * v)}
    {built : T} {hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built}
    (cfg : PhysReadersConfig rh grh column privateRates margin k fresh odd hfit4 hgood)
    (hSc : SetupScales rh grh column k (u * v))
    (hFit : tailAfterSetupCap column (u * v) ≤ sparseTailBudget column fresh (u * v)) :
    ∀ p, (concreteTailN column privateRates (concretePhysReaders cfg) p).depth ≤
      narrowTailBudget column fresh (u * v) := by
  intro p
  have hSetup := tailAfterSetup_depth_le hSc p
  have hSum := postSetup_caps_sum_le column fresh (u * v) hFit
  have hTailN : (concreteTailN column privateRates (concretePhysReaders cfg) p).depth ≤
      tailAfterSetupCap column (u * v) + mainCascadeCap column fresh (u * v) +
        wideQueueCap column fresh (u * v) := by
    unfold concreteTailN
    refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind (tailAfterSetup column (u * v) p) _
      (mainCascadeCap column fresh (u * v) + wideQueueCap column fresh (u * v)) (fun sOut => by
        refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind
          ((concretePhysReaders cfg).mainCascadeReader p sOut) _
          (wideQueueCap column fresh (u * v)) (fun mainRecs => by
            rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
            exact guardDepth_depth_le _ _ _)).trans ?_
        have hM : ((concretePhysReaders cfg).mainCascadeReader p sOut).depth ≤
            mainCascadeCap column fresh (u * v) := guardDepth_depth_le _ _ _
        omega)).trans ?_
    omega
  have hEqBud : narrowTailBudget column fresh (u * v) = sparseTailBudget column fresh (u * v) := rfl
  omega

/-- Discharges `Stage34ExecInstBundle.hTailSDepth` for EVERY `p` directly from `SetupScales`
and `tailAfterSetupCap ≤ sparseTailBudget`! -/
theorem hTailSDepth_of_phys
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {k fresh : ℕ}
    {odd : Odd (u * v)} {hfit4 : 4 ≤ MMain (u * v)}
    {built : T} {hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built}
    (cfg : PhysReadersConfig rh grh column privateRates margin k fresh odd hfit4 hgood)
    (hSc : SetupScales rh grh column k (u * v))
    (hFit : tailAfterSetupCap column (u * v) ≤ sparseTailBudget column fresh (u * v)) :
    ∀ p, (concreteTailS column privateRates (concretePhysReaders cfg) p).depth ≤
      sparseTailBudget column fresh (u * v) := by
  intro p
  have hSetup := tailAfterSetup_depth_le hSc p
  have hSum := postSetup_caps_sum_le column fresh (u * v) hFit
  have hTailN : (concreteTailN column privateRates (concretePhysReaders cfg) p).depth ≤
      tailAfterSetupCap column (u * v) + mainCascadeCap column fresh (u * v) +
        wideQueueCap column fresh (u * v) := by
    unfold concreteTailN
    refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind (tailAfterSetup column (u * v) p) _
      (mainCascadeCap column fresh (u * v) + wideQueueCap column fresh (u * v)) (fun sOut => by
        refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind
          ((concretePhysReaders cfg).mainCascadeReader p sOut) _
          (wideQueueCap column fresh (u * v)) (fun mainRecs => by
            rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
            exact guardDepth_depth_le _ _ _)).trans ?_
        have hM : ((concretePhysReaders cfg).mainCascadeReader p sOut).depth ≤
            mainCascadeCap column fresh (u * v) := guardDepth_depth_le _ _ _
        omega)).trans ?_
    omega
  unfold concreteTailS
  refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind
    (concreteTailN column privateRates (concretePhysReaders cfg) p) _
    (narrowSummaryCap column fresh (u * v)) (fun nOut => by
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact guardDepth_depth_le _ _ _)).trans ?_
  omega

/-- Uniform `concreteWideMidStep` depth bound (`≤ wideBudgetThird column fresh (u * v)` for all
`y, a`) whenever `probeFuel (u * v) ≤ wideBudgetThird column fresh (u * v)`! -/
theorem hWideMidStepDepth_of_phys
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {k fresh : ℕ}
    {odd : Odd (u * v)} {hfit4 : 4 ≤ MMain (u * v)}
    {built : T} {hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built}
    (cfg : PhysReadersConfig rh grh column privateRates margin k fresh odd hfit4 hgood)
    (wideRawOf : WidePoolOut → Option FreshAuxReachedLawCm.Raw)
    (hProbeLe : probeFuel (u * v) ≤ wideBudgetThird column fresh (u * v))
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (a : WidePoolOut) :
    (concreteWideMidStep column privateRates (concretePhysReaders cfg) wideRawOf y a).depth ≤
      wideBudgetThird column fresh (u * v) := by
  unfold concreteWideMidStep
  have hPr := rWideProbe_depth_le (B column) (u * v) (wideRawOf a)
  have hM : mainCascadeCap column fresh (u * v) ≤
      wideBudgetThird column fresh (u * v) - probeFuel (u * v) :=
    min_le_right _ _
  refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind
    (rWideProbe (B column) (u * v) (wideRawOf a)) _
    (mainCascadeCap column fresh (u * v)) (fun wWide => by
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact guardDepth_depth_le _ _ _)).trans ?_
  omega

/-- Discharges `Stage34ExecInstBundle.hMainRead` for `concretePhysReaders cfg`: evaluates
`mainCascadeReader` on `afterWideProbe` to the exact Stage-2 trimmed Main demand list! -/
theorem hMainRead_of_phys
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {k fresh : ℕ}
    {odd : Odd (u * v)} {hfit4 : 4 ≤ MMain (u * v)}
    {built : T} {hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built}
    (cfg : PhysReadersConfig rh grh column privateRates margin k fresh odd hfit4 hgood)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (pOut : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (sOut : SetupTailOut)
    (job : Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k)
    (afterWideProbe afterMain : List Bool) (receipts : List T) (numbered : List (Record (u * v)))
    (hJob : concreteMainJobOf rh grh column privateRates k odd hfit4 hgood
      cfg.loMain cfg.hiMain y (pOut, sOut) = some job)
    (hDepth : job.reader.depth ≤ mainCascadeCap column fresh (u * v))
    (hRead : job.reader.read afterWideProbe = some (receipts, afterMain))
    (hDecode : receipts.map cfg.decodeRec = numbered) :
    ((concretePhysReaders cfg).mainCascadeReader pOut sOut).read afterWideProbe =
      some ((((numbered.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take
        (2 * cfg.minRows)).map Prod.fst, afterMain) := by
  have hJob1 : concreteMainJobOf rh grh column privateRates k odd hfit4 hgood
      cfg.loMain cfg.hiMain (1, fun _ => 1) (pOut, sOut) = some job := by
    rwa [concreteMainJobOf_y_irrel rh grh column privateRates k odd hfit4 hgood
      cfg.loMain cfg.hiMain (1, fun _ => 1) y (pOut, sOut)]
  change (guardedMainCascadeReader rh grh column privateRates k fresh odd hfit4 hgood
    cfg.loMain cfg.hiMain cfg.minRows cfg.decodeRec pOut sOut).read afterWideProbe = _
  unfold guardedMainCascadeReader
  have hRawDepth : (rawMainCascadeReader rh grh column privateRates k odd hfit4 hgood
      cfg.loMain cfg.hiMain cfg.minRows cfg.decodeRec pOut sOut).depth ≤
      mainCascadeCap column fresh (u * v) := by
    unfold rawMainCascadeReader
    rw [hJob1]
    have hBind := Wave3GConcretePhaseChronologyCm.reader_depth_bind_done job.reader
      (fun receipts =>
        ((((receipts.map cfg.decodeRec).zip
          (MainOutcomeBitsCm.flags (receipts.map cfg.decodeRec))).filter Prod.snd).take
          (2 * cfg.minRows)).map Prod.fst)
    exact hBind.le.trans hDepth
  rw [guardDepth_eq hRawDepth]
  unfold rawMainCascadeReader
  rw [hJob1, Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨receipts, afterMain, hRead, ?_⟩
  simp only [Reader.read, hDecode]

/-- Discharges `Stage34ExecInstBundle.hWideRead` for `concretePhysReaders cfg`: evaluates
`wideQueueReader` on `afterMain` using `sOut.1.2 = some ((QWide, rWide), xsWide)`! -/
theorem hWideRead_of_phys
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {k fresh : ℕ}
    {odd : Odd (u * v)} {hfit4 : 4 ≤ MMain (u * v)}
    {built : T} {hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built}
    (cfg : PhysReadersConfig rh grh column privateRates margin k fresh odd hfit4 hgood)
    (pOut : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (sOut : SetupTailOut)
    (QWide rWide : ℕ) (xsWide : List (Option ℤ))
    (mainRecs : List (Record (u * v)))
    (afterMain midN : List Bool) (wideOuts : List (Outcome (u * v) Word))
    (hWideField : sOut.1.2 = some ((QWide, rWide), xsWide))
    (hKeep : wideKeepConcrete column (u * v) QWide rWide xsWide)
    (hDepth : (WideReachedQueueBookCm.reader
      (wideMountConcrete rh grh column margin (u * v) QWide rWide xsWide)
      (WideMainDemandCm.primes (wideTop (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs)).depth ≤
      wideQueueCap column fresh (u * v))
    (hRead : (WideReachedQueueBookCm.reader
      (wideMountConcrete rh grh column margin (u * v) QWide rWide xsWide)
      (WideMainDemandCm.primes (wideTop (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs)).read afterMain =
      some (wideOuts, midN)) :
    ((concretePhysReaders cfg).wideQueueReader pOut sOut mainRecs).read afterMain =
      some (wideOuts, midN) := by
  change (guardedWideQueueReader rh grh column margin fresh pOut sOut mainRecs).read afterMain = _
  unfold guardedWideQueueReader
  have hRawEq : rawWideQueueReader rh grh column margin pOut sOut mainRecs =
      WideReachedQueueBookCm.reader
        (wideMountConcrete rh grh column margin (u * v) QWide rWide xsWide)
        (WideMainDemandCm.primes (wideTop (u * v))
          (FifthOwnRationalPopulation.rationalCutoff (u * v)) mainRecs) := by
    unfold rawWideQueueReader
    rw [hWideField]
    simp only [hKeep, ite_true]
  rw [hRawEq, guardDepth_eq hDepth]
  exact hRead

/-- Discharges `Stage34ExecInstBundle.hNarRead` for `concretePhysReaders cfg`: evaluates
`narrowSummaryReader` on `midN` to `(narSum, midS)` via `narrowAfterWide`! -/
theorem hNarRead_of_phys
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {k fresh : ℕ}
    {odd : Odd (u * v)} {hfit4 : 4 ≤ MMain (u * v)}
    {built : T} {hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built}
    (cfg : PhysReadersConfig rh grh column privateRates margin k fresh odd hfit4 hgood)
    (pOut : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (nOut : NarrowTailOut u v)
    (bandCap : ℕ)
    (hBandCap : ∀ i, (cfg.bandReaders pOut nOut i).depth ≤ bandCap)
    (hFit : column.descending.length * bandCap ≤ narrowSummaryCap column fresh (u * v))
    (midN midS : List Bool) (narSum : NarrowAfterWideOut)
    (hRead : (narrowAfterWide (cfg.bandReaders pOut nOut)).read midN = some (narSum, midS)) :
    ((concretePhysReaders cfg).narrowSummaryReader pOut nOut).read midN = some (narSum, midS) := by
  change (guardedNarrowSummaryReader column fresh cfg.bandReaders pOut nOut).read midN = _
  unfold guardedNarrowSummaryReader
  have hD : (narrowAfterWide (cfg.bandReaders pOut nOut)).depth ≤
      narrowSummaryCap column fresh (u * v) :=
    (narrowAfterWide_depth_le (cfg.bandReaders pOut nOut) bandCap hBandCap).trans hFit
  rw [guardDepth_eq hD]
  exact hRead

/-- Deterministic `concreteWideMidStep` read lemma for `concretePhysReaders cfg` on `SetupOpened`
with `concreteWideRawOf column`: chains `rWideProbe` (`setupOut.wide.hWideExact`) and
`mainCascadeReader` (`hMainRead_of_phys`) from `setupOut.wide.afterWidePool` to `afterMain`! -/
theorem hWideMidStep_read_of_phys
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {k before fresh : ℕ}
    {odd : Odd (u * v)} {hfit4 : 4 ≤ MMain (u * v)}
    {built : T} {hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built}
    {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh)}
    {hA : CofinalPrivateHistoryPlanCm.History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (cfg : PhysReadersConfig rh grh column privateRates margin k fresh odd hfit4 hgood)
    (a : WidePoolOut)
    (job : Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k)
    (afterMain : List Bool) (receipts : List T) (numbered : List (Record (u * v)))
    (hJob : concreteMainJobOf rh grh column privateRates k odd hfit4 hgood
      cfg.loMain cfg.hiMain (x.1, x.2.1)
      (a.1, ((a.2, concreteWideRawOf (u * v) column a), some setupOut.wide.wordWide)) = some job)
    (hDepth : job.reader.depth ≤ mainCascadeCap column fresh (u * v))
    (hRead : job.reader.read setupOut.wide.afterWideProbe = some (receipts, afterMain))
    (hDecode : receipts.map cfg.decodeRec = numbered) :
    (concreteWideMidStep column privateRates (concretePhysReaders cfg)
      (concreteWideRawOf (u * v) column) (x.1, x.2.1) a).read setupOut.wide.afterWidePool =
      some (Wave3GConcreteGoldenStage3ExecPackCm.embedRecordsInWidePoolOut a
        ((((numbered.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take
          (2 * cfg.minRows)).map Prod.fst), afterMain) := by
  exact concreteWideMidStep_read column privateRates (concretePhysReaders cfg)
    (concreteWideRawOf (u * v) column) (x.1, x.2.1) a
    setupOut.wide.afterWidePool setupOut.wide.afterWideProbe afterMain
    (some setupOut.wide.wordWide) _
    (rWideProbe_concreteWideRawOf_read_of_setupOpened setupOut a)
    (hMainRead_of_phys cfg (x.1, x.2.1) a.1
      ((a.2, concreteWideRawOf (u * v) column a), some setupOut.wide.wordWide)
      job setupOut.wide.afterWideProbe afterMain receipts numbered hJob hDepth hRead hDecode)

/-- `buildStage4ConcreteLedger` is definitionally invariant (`rfl`) across `(columns, ready, hCost)`
(as well as `big`, `mainCert`, `wideCert`, `narrowCert`)! -/
theorem buildStage4ConcreteLedger_irrel_ready
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : CofinalPrivateHistoryPlanCm.History} {afterA : List Bool}
    (big₁ big₂ : 1 < u * v)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (body : T) (columns₁ columns₂ countCall : ℕ)
    (ready₁ : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns₁)
    (ready₂ : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body columns₂)
    (hCost₁ : concreteCountCall setupOut.groupedPool.aTailGrp.length columns₁ ≤ countCall)
    (hCost₂ : concreteCountCall setupOut.groupedPool.aTailGrp.length columns₂ ≤ countCall)
    (erasure : Store WideQualifiedMaskCm.Port Cell)
    (wideItems : List (WideReachedQueueArchiveCm.Item (u * v)))
    (ms : List Multi)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (aux ctx : T) (lo hi rowCount peelLimit : ℕ)
    (report : List Bool)
    (original : List (ReachedRow (u * v)))
    (mask : List Bool)
    (hLatch : erasure WidePeelFromErasureCm.latchSource =
      LaterBandTargetLatchCm.latch (missed report))
    (hShape : original.length = mask.length)
    (hActualMask : erasure WideQualifiedMaskCm.maskPort = bits mask)
    (hPeelFits : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, r.sparse 0 = some row →
        ReadyPeelFits peelLimit
          (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
            ReachedNarrowMultiRuleFramesCm.rules rowCount ms) row)
    (mainCert : ConcreteMainOriginCert setupOut rowCount original mask)
    (wideCert : ConcreteWideItemsCert setupOut rowCount wideItems)
    (narrowCert : ConcreteNarrowMultiCert setupOut rowCount ms pastItems frontItems) :
    buildStage4ConcreteLedger big₁ setupOut body columns₁ countCall ready₁ hCost₁
      erasure wideItems ms pastItems frontItems aux ctx lo hi rowCount peelLimit
      report original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert =
    buildStage4ConcreteLedger big₂ setupOut body columns₂ countCall ready₂ hCost₂
      erasure wideItems ms pastItems frontItems aux ctx lo hi rowCount peelLimit
      report original mask hLatch hShape hActualMask hPeelFits mainCert wideCert narrowCert :=
  by rfl

/-- Direct `Stage34ExecInstBundle.hRefEq` discharge: if `cfg.ledgerExtract` extracts `some l`
agreeing with `buildStage4ConcreteLedger` at any single witness `(big₀, columns₀, ready₀, hCost₀)`,
then `(concretePhysReaders cfg).ledgerOfSummary` equals `buildStage4ConcreteLedger` for ALL
`(big, columns, ready)`! -/
theorem hRefEq_of_phys
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column privateRates : Parameters} {margin : ℚ} {k before fresh : ℕ}
    {odd : Odd (u * v)} {hfit4 : 4 ≤ MMain (u * v)}
    {built : T} {hgood : BitYBaseCalls.Coefficients (u * v) (nMain (u * v)) built}
    {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh)}
    {hA : CofinalPrivateHistoryPlanCm.History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (cfg : PhysReadersConfig rh grh column privateRates margin k fresh odd hfit4 hgood)
    (pOut : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (sOut : SetupTailOut) (mainRecs : List (Record (u * v)))
    (wideOuts : List (Outcome (u * v) Word)) (narSum : NarrowAfterWideOut)
    (body : T) (cols0 countCall : ℕ)
    (ready0 : BitYFlag.Ready (concreteFamilyOfOpened setupOut) body cols0)
    (hCountCall : concreteCountCall setupOut.groupedPool.aTailGrp.length cols0 ≤ countCall)
    (erasure : Store WideQualifiedMaskCm.Port Cell)
    (wideItems : List (WideReachedQueueArchiveCm.Item (u * v)))
    (ms : List Multi)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (aux ctx : T) (lo hi rowCount peelLimit : ℕ)
    (report : List Bool) (original : List (ReachedRow (u * v))) (mask : List Bool)
    (hLatch : erasure WidePeelFromErasureCm.latchSource =
      LaterBandTargetLatchCm.latch (missed report))
    (hShape : original.length = mask.length)
    (hActualMask : erasure WideQualifiedMaskCm.maskPort = bits mask)
    (hPeelFits : ∀ r ∈ DescendantExpandedSparseCm.selected original mask,
      ∀ row, r.sparse 0 = some row →
        ReadyPeelFits peelLimit
          (WideCompletionGateCm.eligible report (WideReachedQueueArchiveCm.rules wideItems) ++
            ReachedNarrowMultiRuleFramesCm.rules rowCount ms) row)
    (mainCert : ConcreteMainOriginCert setupOut rowCount original mask)
    (wideCert : ConcreteWideItemsCert setupOut rowCount wideItems)
    (narrowCert : ConcreteNarrowMultiCert setupOut rowCount ms pastItems frontItems)
    (hExtract : ∀ (big : 1 < u * v),
      cfg.ledgerExtract (x.1, x.2.1) (pOut, ((sOut, mainRecs, wideOuts), narSum)) =
        some (buildStage4ConcreteLedger big setupOut body cols0 countCall ready0
          hCountCall erasure wideItems ms pastItems frontItems aux ctx
          lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
          mainCert wideCert narrowCert)) :
    ∀ (big : 1 < u * v),
      (concretePhysReaders cfg).ledgerOfSummary (x.1, x.2.1)
        (pOut, ((sOut, mainRecs, wideOuts), narSum)) =
      buildStage4ConcreteLedger big setupOut body cols0 countCall ready0
        hCountCall erasure wideItems ms pastItems frontItems aux ctx
        lo hi rowCount peelLimit report original mask hLatch hShape hActualMask hPeelFits
        mainCert wideCert narrowCert := by
  intro big
  change (cfg.ledgerExtract (x.1, x.2.1) (pOut, ((sOut, mainRecs, wideOuts), narSum))).getD
    (emptyLedger (u * v)) = _
  rw [hExtract big]
  rfl

/-! ### Section 4. `ConcreteNarrowMultiCert` Bridge & Clean-Shell No-Miss Guarantee -/

/-- Direct 1-to-1 conversion from `Wave3GConcreteGoldenOddNarrowReachCm.NarrowMultiCertFields`
to `Wave3GConcreteGoldenExecInstCm.ConcreteNarrowMultiCert`! -/
theorem concreteNarrowMultiCert_of_fields
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : CofinalPrivateHistoryPlanCm.History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (rowCount : ℕ)
    (ms : List Multi)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (hFields : NarrowMultiCertFields (concreteFamilyOfOpened setupOut)
      (MixedResidentFamilyCm.compact setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp)
      rowCount ms pastItems frontItems) :
    ConcreteNarrowMultiCert setupOut rowCount ms pastItems frontItems where
  archivesEq := hFields.archivesEq
  belowWide := hFields.belowWide
  itemCert := hFields.itemCert
  ruleCert := hFields.ruleCert

/-- End-to-end `ConcreteNarrowMultiCert` builder directly from Stage 3's two-pass Odd-Narrow
chronology (`Finished.chronology`) and per-rule `ReachedNarrowCRTGroupedReportsCm.ReportAt`
witnesses via `narrowMultiCert_from_commit_and_reports`! -/
theorem concreteNarrowMultiCert_of_twoPass
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    {column : Parameters} {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    {x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)}
    {hA : CofinalPrivateHistoryPlanCm.History} {afterA : List Bool}
    (setupOut : SetupOpened rh grh column x hA afterA)
    (rowCount : ℕ)
    (firstMulti laterMulti : List Multi)
    (pastItems frontItems : List NarrowOddCertificateSurveyCm.Item)
    (hChron : (NarrowOddCertificateSurveyCm.rows pastItems ++
        NarrowOddCertificateSurveyCm.rows frontItems).map PairedBandOrdinalCm.archiveAt =
      CofinalOddTwoPassRationalReceiptCm.views (firstMulti ++ laterMulti))
    (hBelowWide : rowCount + (pastItems ++ frontItems).length ≤
      WideAuxJobInputCm.origin rowCount (u * v))
    (hItems : ∀ it ∈ pastItems ++ frontItems,
      2 ≤ it.job.archive.field ∧
      it.job.archive.field < setupOut.groupedPool.aTailGrp.length + 3 ∧
      CorrectedArchiveBookMountCm.savedBook it.job =
        NarrowOddHistoryCallbackCm.shiftedBook
          (MixedResidentFamilyCm.compact setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp) ∧
      NativeReturnedBox.Box (LateUniformProbeFamily.width (u * v)) it.job.archive.point ∧
      ∀ (j : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2)),
        it.job.archive.field = slotID j →
        MainReturnedNormFactors.ValidNorm ((concreteFamilyOfOpened setupOut).proposal j).form
          (CofinalNarrowIdealCoverCm.fullAtom it.job))
    (hReports : ∀ mRule ∈ firstMulti ++ laterMulti,
      ∃ (jSrc : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2))
        (RSrc : BitYSource.Rank.Request (u * v)),
        mRule.source.field = slotID jSrc ∧
        mRule.source.bulk = false ∧
        mRule.source.parent.Prime ∧
        ¬ mRule.source.parent ∣ u * v ∧
        ReachedNarrowCRTGroupedReportsCm.ReportAt RSrc false mRule.source ∧
        RSrc.s.Q = ((concreteFamilyOfOpened setupOut).proposal jSrc).Q ∧
        RSrc.s.r = ((concreteFamilyOfOpened setupOut).proposal jSrc).r ∧
        RSrc.params.y ≤ FifthOwnRationalPopulation.rationalCutoff (u * v) ∧
        (∀ a ∈ mRule.bulk,
          ∃ (jBlk : FieldSlot (setupOut.groupedPool.aTailGrp.length + 2))
            (RBlk : BitYSource.Rank.Request (u * v)),
            a.field = slotID jBlk ∧
            a.bulk = true ∧
            ReachedNarrowCRTGroupedReportsCm.ReportAt RBlk true a ∧
            RBlk.s.Q = ((concreteFamilyOfOpened setupOut).proposal jBlk).Q ∧
            RBlk.s.r = ((concreteFamilyOfOpened setupOut).proposal jBlk).r ∧
            RBlk.params.y ≤ FifthOwnRationalPopulation.rationalCutoff (u * v))) :
    ConcreteNarrowMultiCert setupOut rowCount (firstMulti ++ laterMulti) pastItems frontItems :=
  concreteNarrowMultiCert_of_fields setupOut rowCount (firstMulti ++ laterMulti) pastItems frontItems
    (narrowMultiCert_from_commit_and_reports (concreteFamilyOfOpened setupOut)
      (MixedResidentFamilyCm.compact setupOut.groupedProbe.PGrp setupOut.groupedProbe.bookGrp)
      rowCount firstMulti laterMulti pastItems frontItems hChron hBelowWide hItems hReports)

/-- Clean-shell + zero-report-gap no-miss theorem: when every descending band `i` is clean
(e.g. from `¬ rawBadGroupedCleanShell`) and has no report gap (from `anyBandMiss = false`),
the concatenated Narrow report has `LaterBandTargetLatchCm.missed report = false`! -/
theorem narrow_report_no_miss_of_clean_and_no_gap {m : ℕ}
    (bandClean bandReportGap : Fin m → Prop)
    (bandReport : Fin m → List Bool)
    (hAllClean : ∀ i : Fin m, bandClean i)
    (hNoGap : ∀ i : Fin m, ¬ bandReportGap i)
    (hHit : ∀ i : Fin m, bandClean i → ¬ bandReportGap i → ∀ b ∈ bandReport i, b = true) :
    missed ((List.finRange m).flatMap bandReport) = false := by
  rw [missed_eq_false_iff]
  intro b hb
  obtain ⟨i, _, hbi⟩ := List.mem_flatMap.mp hb
  exact hHit i (hAllClean i) (hNoGap i) b hbi

end Wave3GConcreteGoldenPhysReadersCm

#print axioms Wave3GConcreteGoldenPhysReadersCm.setupCoinsCap_eq_add
#print axioms Wave3GConcreteGoldenPhysReadersCm.tailAfterSetup_depth_le
#print axioms Wave3GConcreteGoldenPhysReadersCm.postSetup_caps_sum_le
#print axioms Wave3GConcreteGoldenPhysReadersCm.setup_caps_fit_of_sixteen
#print axioms Wave3GConcreteGoldenPhysReadersCm.rWideProbe_concreteWideRawOf
#print axioms Wave3GConcreteGoldenPhysReadersCm.rWideProbe_concreteWideRawOf_read_of_setupOpened
#print axioms Wave3GConcreteGoldenPhysReadersCm.concreteMainJobOf_y_irrel
#print axioms Wave3GConcreteGoldenPhysReadersCm.bandMissReaderOfBandReadOut_depth
#print axioms Wave3GConcreteGoldenPhysReadersCm.anyBandMiss_eq_narrowAfterWide
#print axioms Wave3GConcreteGoldenPhysReadersCm.not_missed_of_anyBandMiss_false
#print axioms Wave3GConcreteGoldenPhysReadersCm.hTailSDepth_of_phys
#print axioms Wave3GConcreteGoldenPhysReadersCm.hTailNDepth_of_phys
#print axioms Wave3GConcreteGoldenPhysReadersCm.hWideMidStepDepth_of_phys
#print axioms Wave3GConcreteGoldenPhysReadersCm.hMainRead_of_phys
#print axioms Wave3GConcreteGoldenPhysReadersCm.hWideRead_of_phys
#print axioms Wave3GConcreteGoldenPhysReadersCm.hNarRead_of_phys
#print axioms Wave3GConcreteGoldenPhysReadersCm.canonicalTrimmedMainOf_embed
#print axioms Wave3GConcreteGoldenPhysReadersCm.hWideMidStep_read_of_phys
#print axioms Wave3GConcreteGoldenPhysReadersCm.buildStage4ConcreteLedger_irrel_ready
#print axioms Wave3GConcreteGoldenPhysReadersCm.hRefEq_of_phys
#print axioms Wave3GConcreteGoldenPhysReadersCm.concreteNarrowMultiCert_of_fields
#print axioms Wave3GConcreteGoldenPhysReadersCm.concreteNarrowMultiCert_of_twoPass
#print axioms Wave3GConcreteGoldenPhysReadersCm.narrow_report_no_miss_of_clean_and_no_gap
