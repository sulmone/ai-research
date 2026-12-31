/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteStages23ExecCm
public import Wave3GConcreteOpeningWiringCm
public import Wave3GConcreteMainSetupBoundsCm
public import Wave3GConcreteCascadeWiringCm
public import Wave3GConcreteCascadePhaseClosedCm
public import Wave3GConcreteCascadeCleanBridgeCm
public import Wave3GConcreteAuxAndSparseWiringCm
public import Wave3GConcreteWideCommutedStageCm
public import Wave3GConcretePhase3AuxCm
public import Wave3GNarrowBandDebitCm
public import Wave3GAuxiliaryLossCm
public import Wave3GConcretePrivMaxRateCm
public import Wave3GConcretePublicClockFitsCm
public import Wave3GConcreteAdmittedUnpackCm
public import Wave3GOversampleCleanAdmissionCm
public import CofinalMainOversampleChargeCm
public import CofinalMainPaidRootCm
public import CofinalReachedMainSourceCm
public import CofinalWideFirstFieldLawCm
public import CofinalWideBilledRunCm
public import CofinalOddTwoPassRationalReceiptCm
public import Batteries.Tactic.OpenPrivate
import all Wave3GConcreteOpeningWiringCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm

public section

/-! Golden Witness Part 2: Concrete `.cascade` and `.auxiliary` phase predicates
(`goldenCascadeBad`, `goldenAuxBad`), their room-level eventual bounds, and
concrete Stage 2–3 execution with early-factor exclusion, public-budget rate
bounds, non-short quota bound, and CRT fibre replay up to `mScan2`. -/
noncomputable section
namespace Wave3GConcreteGoldenStages23Cm

open Filter Real BitTape BitXCode BitYBackend BitTape.Packing
open BitTape.Private.Entry (Setting)
open TreeIO (tape width)
open FairStoppedSuffix FairStoppedSuffix.Reader
open ExpandedRadixRecoveryCm (overlay)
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
open ProbePlanNumbersCm (Query saved)
open RetimedMainCallbackCm (Plan)
open CappedPrivateDescendantSlotCm (Row)
open InitialMainSignedLedgerCm (ReachedRow)
open CappedPrivateDescendantDemandCm (Record frame)
open MainHybridRunCm (Ready Paid desk fuel)
open CofinalMainSignedMountCm (capPort savedPlanPort)
open CofinalWinningDriverCm (Tape receipt canContinue)
open CofinalWinningMixedDriverCm (scan found)
open CofinalWinningPostNarrowCm (wideRun)
open CofinalPostNarrowRulesCm (mirrorMain)
open CofinalWideFirstHistoryCm (install)
open CofinalOversampleProductionObservedCm (checked source privateOut)
open CofinalPublicWinningTailCm (Full)
open PrivateMixedDriverTailCm (Ledger Exit chosen)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain nGrp MGrp auxCount auxGroups nWide MWide probeFuel
   pfxScreens rMainPool rMainProbe rGroupedPool rGroupedProbe rWidePool rWideProbe
   pfxOfTail pfxWidePool pfxAfterSetup setupCoinsCap SetupScales SetupOpened
   reader_read_take_fst)
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest mainRest)
open private rMainPool_depth_le rGroupedPool_depth_le rWidePool_depth_le
  rMainProbe_depth_le rGroupedProbe_depth_le rWideProbe_depth_le
  from Wave3GConcreteOpeningWiringCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 160000

local instance : DecidableEq Tape := Classical.decEq _

attribute [local irreducible]
  Wave3GExactAuxDegree.degree
  BitYBaseCalls.initBody
  GroupedAuxNumeralsCm.groups
  FixedCompactProbeBudgetCm.fuel
  AuxiliaryPrintedScales.height
  LatePrivateCutoffs.units

/-! ### Section 0. Shared units monotonicity, prefix depths & `admitA` conditioning -/

/-- `LatePrivateCutoffs.units` is monotone in its rational exponent. -/
theorem units_mono {c₁ c₂ : ℚ} (h : c₁ ≤ c₂) (N : ℕ) :
    LatePrivateCutoffs.units c₁ N ≤ LatePrivateCutoffs.units c₂ N := by
  unfold LatePrivateCutoffs.units
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.ceil_mono
  have ht : (0 : ℚ) ≤ (FifthWindowCase.timeBits N : ℚ) := Nat.cast_nonneg _
  have hmul : c₁ * (FifthWindowCase.timeBits N : ℚ) ≤ c₂ * (FifthWindowCase.timeBits N : ℚ) :=
    mul_le_mul_of_nonneg_right h ht
  exact div_le_div_of_nonneg_right hmul (by norm_num : (0 : ℚ) ≤ 83 / 100)

/-- Depth bound for `pfxWidePool` under `SetupScales`. -/
theorem pfxWidePool_depth_le
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) {rawLen k before : ℕ}
    (hSc : SetupScales rh grh column k (u * v))
    (y : Classes u v × (Fin rawLen → Classes u v))
    (hScreens : (pfxScreens rh grh y).depth ≤ before) :
    (pfxWidePool rh grh column y).depth ≤
      before + (20 * (u * v).size ^ 37 + probeFuel (u * v) +
        160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1) + probeFuel (u * v)) := by
  have hdMainPool : (rMainPool (u * v) (B column)).depth ≤ 20 * (u * v).size ^ 37 :=
    rMainPool_depth_le (u * v) (B column) hSc.hpos hSc.h64
      (by have := hSc.hdeg2Main; omega) hSc.hradMain
  have hdGrpPool : (rGroupedPool column (u * v)).depth ≤
      160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1) :=
    rGroupedPool_depth_le column (u * v) hSc.hpos hSc.h64
      (by have := hSc.hdeg2Grp; omega) hSc.hradAux
  have hTail : ∀ p, (Wave3GConcreteOpeningWiringCm.tailWidePool column (u * v) p).depth ≤
      probeFuel (u * v) + 160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1) +
        probeFuel (u * v) := by
    intro p
    unfold Wave3GConcreteOpeningWiringCm.tailWidePool
      Wave3GConcreteOpeningWiringCm.tailGroupedProbe
    refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind _ _ (probeFuel (u * v)) ?_).trans ?_
    · intro c4
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact rGroupedProbe_depth_le (u * v) c4.2
    · have h1 := Wave3GConcretePhaseChronologyCm.reader_depth_bind (rMainProbe (u * v) p.2)
        (fun wMain => (rGroupedPool column (u * v)).bind fun gs => .done (wMain, gs))
        (160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1)) (fun wMain => by
          rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
          exact hdGrpPool)
      have hmp := rMainProbe_depth_le (u * v) p.2
      omega
  unfold pfxWidePool pfxOfTail
  have h2 : ∀ res, ((rMainPool (u * v) (B column)).bind fun outMain =>
      (Wave3GConcreteOpeningWiringCm.tailWidePool column (u * v) (res, outMain)).bind
        fun c => .done ((res, outMain), c)).depth ≤
      20 * (u * v).size ^ 37 + probeFuel (u * v) +
        160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1) + probeFuel (u * v) := by
    intro res
    have hb := Wave3GConcretePhaseChronologyCm.reader_depth_bind (rMainPool (u * v) (B column))
      (fun outMain =>
        (Wave3GConcreteOpeningWiringCm.tailWidePool column (u * v) (res, outMain)).bind
          fun c => .done ((res, outMain), c))
      (probeFuel (u * v) + 160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1) +
        probeFuel (u * v))
      (fun outMain => by
        rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
        exact hTail (res, outMain))
    omega
  have h3 := Wave3GConcretePhaseChronologyCm.reader_depth_bind (pfxScreens rh grh y)
    (fun res => (rMainPool (u * v) (B column)).bind fun outMain =>
      (Wave3GConcreteOpeningWiringCm.tailWidePool column (u * v) (res, outMain)).bind
        fun c => .done ((res, outMain), c))
    _ h2
  omega

/-- Depth bound for `pfxAfterSetup` under `SetupScales`. -/
theorem pfxAfterSetup_depth_le
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) {rawLen k before : ℕ}
    (hSc : SetupScales rh grh column k (u * v))
    (y : Classes u v × (Fin rawLen → Classes u v))
    (hScreens : (pfxScreens rh grh y).depth ≤ before) :
    (pfxAfterSetup rh grh column y).depth ≤
      before + setupCoinsCap (auxCount column (u * v)) (u * v) := by
  have hdMainPool : (rMainPool (u * v) (B column)).depth ≤ 20 * (u * v).size ^ 37 :=
    rMainPool_depth_le (u * v) (B column) hSc.hpos hSc.h64
      (by have := hSc.hdeg2Main; omega) hSc.hradMain
  have hdGrpPool : (rGroupedPool column (u * v)).depth ≤
      160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1) :=
    rGroupedPool_depth_le column (u * v) hSc.hpos hSc.h64
      (by have := hSc.hdeg2Grp; omega) hSc.hradAux
  have hdWidePool : (rWidePool (B column) (u * v)).depth ≤ 20 * (u * v).size ^ 37 :=
    rWidePool_depth_le (B column) (u * v) hSc.hpos hSc.h64
      (by have := hSc.hdeg2Wide; omega) hSc.hradAux
  have hTail : ∀ p, (Wave3GConcreteOpeningWiringCm.tailAfterSetup column (u * v) p).depth ≤
      probeFuel (u * v) + 160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1) +
        probeFuel (u * v) + 20 * (u * v).size ^ 37 + probeFuel (u * v) := by
    intro p
    unfold Wave3GConcreteOpeningWiringCm.tailAfterSetup
      Wave3GConcreteOpeningWiringCm.tailWideProbe
      Wave3GConcreteOpeningWiringCm.tailWidePool
      Wave3GConcreteOpeningWiringCm.tailGroupedProbe
    have h1 := Wave3GConcretePhaseChronologyCm.reader_depth_bind (rMainProbe (u * v) p.2)
      (fun wMain => (rGroupedPool column (u * v)).bind fun gs => .done (wMain, gs))
      (160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1)) (fun wMain => by
        rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
        exact hdGrpPool)
    have h2 := Wave3GConcretePhaseChronologyCm.reader_depth_bind
      ((rMainProbe (u * v) p.2).bind fun wMain => (rGroupedPool column (u * v)).bind fun gs => .done (wMain, gs))
      (fun c4 => (rGroupedProbe (u * v) c4.2).bind fun wGrp => .done (c4, wGrp))
      (probeFuel (u * v)) (fun c4 => by
        rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
        exact rGroupedProbe_depth_le (u * v) c4.2)
    have h3 := Wave3GConcretePhaseChronologyCm.reader_depth_bind
      (((rMainProbe (u * v) p.2).bind fun wMain => (rGroupedPool column (u * v)).bind fun gs => .done (wMain, gs)).bind
        fun c4 => (rGroupedProbe (u * v) c4.2).bind fun wGrp => .done (c4, wGrp))
      (fun c5 => (rWidePool (B column) (u * v)).bind fun outWide => .done (c5, outWide))
      (20 * (u * v).size ^ 37) (fun c5 => by
        rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
        exact hdWidePool)
    have h4 := Wave3GConcretePhaseChronologyCm.reader_depth_bind
      ((((rMainProbe (u * v) p.2).bind fun wMain => (rGroupedPool column (u * v)).bind fun gs => .done (wMain, gs)).bind
        fun c4 => (rGroupedProbe (u * v) c4.2).bind fun wGrp => .done (c4, wGrp)).bind
        fun c5 => (rWidePool (B column) (u * v)).bind fun outWide => .done (c5, outWide))
      (fun c6 => (rWideProbe (B column) (u * v) c6.2).bind fun wWide => .done (c6, wWide))
      (probeFuel (u * v)) (fun c6 => by
        rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
        exact rWideProbe_depth_le (B column) (u * v) c6.2)
    have hmp := rMainProbe_depth_le (u * v) p.2
    omega
  unfold pfxAfterSetup pfxOfTail
  have h2 : ∀ res, ((rMainPool (u * v) (B column)).bind fun outMain =>
      (Wave3GConcreteOpeningWiringCm.tailAfterSetup column (u * v) (res, outMain)).bind
        fun c => .done ((res, outMain), c)).depth ≤
      setupCoinsCap (auxCount column (u * v)) (u * v) := by
    intro res
    have hb := Wave3GConcretePhaseChronologyCm.reader_depth_bind (rMainPool (u * v) (B column))
      (fun outMain =>
        (Wave3GConcreteOpeningWiringCm.tailAfterSetup column (u * v) (res, outMain)).bind
          fun c => .done ((res, outMain), c))
      (probeFuel (u * v) + 160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1) +
        probeFuel (u * v) + 20 * (u * v).size ^ 37 + probeFuel (u * v))
      (fun outMain => by
        rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
        exact hTail (res, outMain))
    unfold setupCoinsCap
    omega
  have h3 := Wave3GConcretePhaseChronologyCm.reader_depth_bind (pfxScreens rh grh y)
    (fun res => (rMainPool (u * v) (B column)).bind fun outMain =>
      (Wave3GConcreteOpeningWiringCm.tailAfterSetup column (u * v) (res, outMain)).bind
        fun c => .done ((res, outMain), c))
    _ h2
  omega

/-- Concrete exclusion mask matching `Wave3GOversampleCleanAdmissionCm.cleanMask` on a
single `PhysicalRootedLaw.Tape` sample. -/
@[expose] def cleanExcl {N : ℕ} [NeZero N] (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) (k : ℕ) (odd : Odd N) (fieldFit : 4 ≤ MMain N)
    (Bcol : ℚ) {built : T} (good : BitYBaseCalls.Coefficients N (nMain N) built) :
    PhysicalRootedLaw.Tape → Wave3GPrivateTenMask.Mask N :=
  let cg := Link1AcceptedClosure.production_character_grh grh
  let seed := CofinalMainChildSampleAgreementCm.nativeSeed N (nMain N) odd fieldFit
  let decode := CofinalMainTotalSampleSettingCm.recover (k := k) rh cg good .nil .nil
  CofinalMainUnionMaskPriceCm.together (CofinalMainSourceCountMasksCm.address Bcol)
    (CofinalMainUnionMaskPriceCm.together (CofinalMainSourceCountMasksCm.countTail Bcol seed.base)
      (CofinalMainActualSelectedMaskCm.erase Bcol (nMain N)
        Wave3GOversampleCleanAdmissionCm.threshold decode))

/-- Map an optional Main raw sample to its exclusion mask. -/
@[expose] def maskOfRaw {N : ℕ} (excl : PhysicalRootedLaw.Tape → Wave3GPrivateTenMask.Mask N) :
    Option CofinalRetimedFieldLawCm.Raw → Wave3GPrivateTenMask.Mask N
  | some sample => excl ⟨sample.1, sample.2⟩
  | none => fun _ _ => False

/-- Conditioning predicate on the output of any `pfxOfTail` reader that recovers `admit x`. -/
@[expose] def admitOnTail {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (Bpriv ζpriv : ℚ) (excl : PhysicalRootedLaw.Tape → Wave3GPrivateTenMask.Mask (u * v))
    {C : Type} (y : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v))
    (a : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × C) : Prop :=
  CofinalPrivateOversampleAdmissionCm.hit Bpriv ζpriv (maskOfRaw excl a.1.2) (Fin.cons y.1 y.2)

/-- `admitOnTail` on `pfxOfTail` implies `CofinalPrivateOversampleAdmissionCm.admitted` whenever
`mask = CofinalMainPoolAdmissionCm.onWord ... excl`. -/
theorem admitOnTail_cover
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (Bcol Bpriv ζpriv : ℚ) (before fresh : ℕ)
    (excl : PhysicalRootedLaw.Tape → Wave3GPrivateTenMask.Mask (u * v))
    (mask : List Bool → Wave3GPrivateTenMask.Mask (u * v))
    (hmask : mask = CofinalMainPoolAdmissionCm.onWord (N := u * v) (n := nMain (u * v))
      (fields := 1) Bcol excl)
    (hfieldFits : (rMainPool (u * v) Bcol).depth ≤ fresh)
    {C : Type}
    (tailPfx : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw → Reader C)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh))
    (h : readEvent (pfxOfTail rh grh Bcol tailPfx (x.1, x.2.1))
      (admitOnTail Bpriv ζpriv excl (x.1, x.2.1)) (List.ofFn x.2.2)) :
    CofinalPrivateOversampleAdmissionCm.admitted rh
      (Link1AcceptedClosure.production_character_grh grh) Bpriv ζpriv before fresh mask x := by
  obtain ⟨a, mid, hread, hadmA⟩ := h
  unfold pfxOfTail at hread
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hread
  obtain ⟨res, afterA, hs, hrest1⟩ := hread
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hrest1
  obtain ⟨outMain, afterMainPool, hm, hrest2⟩ := hrest1
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hrest2
  obtain ⟨c, mid', _, hdone⟩ := hrest2
  simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hdone
  obtain ⟨rfl, rfl⟩ := hdone
  obtain ⟨rem', htake⟩ := reader_read_take_fst (rMainPool (u * v) Bcol) afterA fresh
    outMain afterMainPool hfieldFits hm
  have htake' : (CofinalMainPoolAdmissionCm.field (u * v) (nMain (u * v)) 1 Bcol).read
      (afterA.take fresh) = some (outMain, rem') := htake
  have hmeq : mask (afterA.take fresh) = maskOfRaw excl outMain := by
    rw [hmask, CofinalMainPoolAdmissionCm.onWord, htake']
    cases outMain <;> rfl
  refine ⟨res, afterA, hs, ?_⟩
  rw [hmeq]
  exact hadmA

/-! ### Section 1. Concrete `.cascade` Phase Predicate (`goldenCascadeBad`), Bound & Unpack -/

/-- Output type of `pfxAfterSetup`. -/
abbrev SetupOut : Type :=
  (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
    ((((Option (List Bool) ×
      List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) ×
        Option (List Bool)) × Option FreshAuxReachedLawCm.Raw) × Option (List Bool))

/-- Guarded `EligibleJob` extractor on `SetupOut`: passes through `rawJobOf` whenever the
resulting job satisfies `EligiblePaidUnbounded` and fits within `capDepth` coins. -/
@[expose] def guardedMainJobOf {u v rawLen k : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (capDepth : ℕ)
    (rawJobOf : Classes u v × (Fin rawLen → Classes u v) → SetupOut →
      Option (Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k))
    (y : Classes u v × (Fin rawLen → Classes u v)) (a : SetupOut) :
    Option (Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k) :=
  match rawJobOf y a with
  | none => none
  | some job =>
      if Wave3GConcreteCascadePhaseClosedCm.EligiblePaidUnbounded job ∧
         job.reader.depth ≤ capDepth then
        some job
      else
        none

/-- Concrete `.cascade` phase predicate mounted on `pfxAfterSetup` with the guarded
Main `EligibleJob` extractor. -/
@[expose] def goldenCascadeBad
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (Bpriv ζpriv : ℚ) (k before fresh : ℕ)
    (rawJobOf : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v) → SetupOut →
      Option (Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k))
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)) : Prop :=
  Wave3GConcreteCascadeWiringCm.cascadeBad rh
    (Link1AcceptedClosure.production_character_grh grh)
    (pfxAfterSetup rh grh column)
    (guardedMainJobOf (fresh - setupCoinsCap (auxCount column (u * v)) (u * v)) rawJobOf)
    x

/-- Room-level eventual `.cascade` phase bound for `goldenCascadeBad` on every `ConcreteSetup`. -/
theorem goldenCascadeBad_room_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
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
            ∀ (rawJobOf : Classes u v ×
                (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
                SetupOut → Option (Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k)),
              let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
                (B privateRates) (ζ privateRates)
                s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
              prob (fun x => admit x ∧
                  goldenCascadeBad rh grh column (B privateRates) (ζ privateRates) k
                    s.toAdmitted.before s.toAdmitted.fresh rawJobOf x) ≤
                Wave3GConstantBatch.phasePrice .cascade * prob admit := by
  have haux : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxEq, room.countValue]
    linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  filter_upwards [
    Wave3GConcreteCascadeWiringCm.cascadeBad_room_eventual rh grh room column privateRates
      z margin k zp zSmall colEq privateSlack marginBase hclock,
    Wave3GConcreteOpeningWiringCm.setup_scales_eventual rh grh room column privateRates
      z k zp colEq privateSlack marginBase hclock haux]
    with N hCasc hSc
  intro valid odd rough u v hu hv hN oddN pos s cg rawJobOf admit
  subst hN
  have : NeZero (u * v) := ⟨pos.ne'⟩
  have hmissDepth : ∀ (I : KalaiClassLaw.Reduced (u * v))
      (draws : Fin (raw (u * v) (B privateRates) (ζ privateRates)) →
        KalaiClassLaw.Reduced (u * v)),
      (CofinalPrivateScreenDebitCm.missing rh cg I draws).depth ≤ s.toAdmitted.before := by
    intro I draws
    rw [s.before_eq]
    exact (CofinalProductionWordDepthCm.prefixes rh cg I draws).2
  have hcapFresh : setupCoinsCap (auxCount column (u * v)) (u * v) ≤ s.toAdmitted.fresh := by
    have h1 := hSc.hbudgetFits
    have h2 : CofinalScheduleBudgetSplitCm.publicBudget k (u * v) ≤ s.toAdmitted.fresh := by
      rw [s.fresh_eq]
      exact le_max_left _ _
    exact h1.trans h2
  have hpfxDepth : ∀ y,
      ((pfxAfterSetup rh grh column y).bind fun a =>
        (Wave3GConcreteCascadePhaseClosedCm.eligibleJobFailed
          (guardedMainJobOf (s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v))
            rawJobOf y a)).bind fun b => .done (b = true)).depth ≤
        s.toAdmitted.before + s.toAdmitted.fresh := by
    intro y
    have hScr : (pfxScreens rh grh y).depth ≤ s.toAdmitted.before := by
      rw [s.before_eq]
      exact (CofinalProductionWordDepthCm.prefixes rh cg
        (classEquiv.symm y.1) (fun i => classEquiv.symm (y.2 i))).1
    have hp := pfxAfterSetup_depth_le rh grh column hSc y hScr
    have hstep : ∀ a,
        ((Wave3GConcreteCascadePhaseClosedCm.eligibleJobFailed
          (guardedMainJobOf (s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v))
            rawJobOf y a)).bind fun b => .done (b = true)).depth ≤
          s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v) := by
      intro a
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      unfold guardedMainJobOf
      cases rawJobOf y a with
      | none => simp [Wave3GConcreteCascadePhaseClosedCm.eligibleJobFailed, Reader.depth]
      | some job =>
        by_cases hg : Wave3GConcreteCascadePhaseClosedCm.EligiblePaidUnbounded job ∧
            job.reader.depth ≤ s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v)
        · dsimp only
          simp only [hg, and_self, ite_true]
          unfold Wave3GConcreteCascadePhaseClosedCm.eligibleJobFailed
          rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
          exact hg.2
        · dsimp only
          simp only [hg, ite_false]
          simp [Wave3GConcreteCascadePhaseClosedCm.eligibleJobFailed, Reader.depth]
    have hb := Wave3GConcretePhaseChronologyCm.reader_depth_bind
      (pfxAfterSetup rh grh column y) _ _ hstep
    omega
  have hpaid : ∀ y a j,
      guardedMainJobOf (s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v))
        rawJobOf y a = some j →
      Wave3GConcreteCascadePhaseClosedCm.EligiblePaidUnbounded j := by
    intro y a j hj
    unfold guardedMainJobOf at hj
    cases hraw : rawJobOf y a with
    | none => rw [hraw] at hj; cases hj
    | some job =>
      rw [hraw] at hj
      dsimp only at hj
      by_cases hg : Wave3GConcreteCascadePhaseClosedCm.EligiblePaidUnbounded job ∧
          job.reader.depth ≤ s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v)
      · simp only [hg, and_self, ite_true] at hj
        cases Option.some.inj hj
        exact hg.1
      · simp only [hg, ite_false] at hj; cases hj
  exact hCasc valid odd rough u v rfl oddN pos s (pfxAfterSetup rh grh column)
    (guardedMainJobOf (s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v)) rawJobOf)
    hmissDepth hpfxDepth hpaid

/-- Deterministic unpacking of `admit x ∧ ¬ goldenCascadeBad`: recovers full screen-row
preservation (`hA.rows.take ceiling = hA.rows`), zero charged failure on eligible Main
rows, `64 * units (B privateRates) ≤ (flags numbered).count true`,
`64 * units (B column) ≤ (flags numbered).count true`, and exact trimmed length `2 * minRows`. -/
theorem not_goldenCascadeBad_unpack
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (odd : Odd (u * v)) (pos : 0 < u * v)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (rawJobOf : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      SetupOut → Option (Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k))
    (x : Seeded (Classes u v)
      (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool)
    (hadmit : CofinalPrivateOversampleAdmissionCm.admitted rh
      (Link1AcceptedClosure.production_character_grh grh)
      (B privateRates) (ζ privateRates) s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask x)
    (hcomp : (CofinalIdealPrivatePrefixCm.screens rh
      (Link1AcceptedClosure.production_character_grh grh)
      (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))
      CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (.complete hA, afterA))
    (hnot : letI : NeZero (u * v) := ⟨pos.ne'⟩
      ¬ goldenCascadeBad rh grh column (B privateRates) (ζ privateRates) k
        s.toAdmitted.before s.toAdmitted.fresh rawJobOf x)
    (setupOut : SetupOpened rh grh column x hA afterA)
    (job : Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k)
    (hRaw : rawJobOf (x.1, x.2.1)
      ((.complete hA, some (CofinalMainPoolLawCm.raw setupOut.main.leafMain)),
        ((((some setupOut.main.wordMain, setupOut.groupedPool.gs),
          some setupOut.groupedProbe.wordGrp),
          some ((setupOut.wide.QWide, setupOut.wide.rWide), setupOut.wide.xsWide)),
          some setupOut.wide.wordWide)) = some job)
    (hPaid : Wave3GConcreteCascadePhaseClosedCm.EligiblePaidUnbounded job)
    (hDepth : job.reader.depth ≤
      s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v))
    (hElig : job.eligible = fun row =>
      CofinalPrivateOversampleEligibleCm.representedRow
        (s.toAdmitted.mask (afterA.take s.toAdmitted.fresh)) row.retained)
    (hRowsEq : job.rows.map (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows)
    (receipts : List T) (rest : List Bool)
    (hRead : job.reader.read setupOut.wide.afterWideProbe = some (receipts, rest))
    (numbered : List (Record (u * v))) (ss : List (ReachedRow (u * v)))
    (hLenRec : numbered.length = job.rows.length)
    (hLenSS : ss.length = numbered.length)
    (hRecEq : receipts = numbered.map (frame job.lo job.hi))
    (hNoFactor : MainFactorPickCm.first numbered = none)
    (minRows : ℕ)
    (hMinLe : 2 * minRows ≤ 64 * LatePrivateCutoffs.units (B privateRates) (u * v)) :
    hA.rows.take (CofinalPrivateFullQuotaOversampleCm.ceiling (u * v)
        (B privateRates) (ζ privateRates)) = hA.rows ∧
    CofinalMainCappedPrefixDebitCm.charged job.eligible job.rows receipts = 0 ∧
    64 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤
      (MainOutcomeBitsCm.flags numbered).count true ∧
    64 * LatePrivateCutoffs.units (B column) (u * v) ≤
      (MainOutcomeBitsCm.flags numbered).count true ∧
    (((ss.zip (MainOutcomeBitsCm.flags numbered)).filter Prod.snd).take (2 * minRows)).length =
      2 * minRows := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  have : NeZero (u * v) := ⟨pos.ne'⟩
  -- Unpack `hadmit` to get `bounded` and `enoughRows` on `afterA.take fresh`
  obtain ⟨res', afterA', hscr', hhit⟩ := hadmit
  have hsame : (CofinalIdealPrivatePrefixCm.Result.complete hA, afterA) = (res', afterA') :=
    Option.some.inj (hcomp.symm.trans hscr')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsame
  have hupper : CofinalPrivateFullQuotaOversampleCm.predicted
      (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) ≤
      CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) (B privateRates) (ζ privateRates) := by
    rw [CofinalPrivateFullQuotaOversampleCm.charged_count]
    exact hhit.2
  have hcount64 : 64 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤
      CofinalPrivateScreenCaptureCm.count (s.toAdmitted.mask (afterA.take s.toAdmitted.fresh))
        (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) := by
    have he := hhit.1.2.1
    change Wave3GPrivateTenRows64.target (u * v) (B privateRates) ≤
      MainPrivateQuotaRun.count (fun T => classEquiv.symm (x.1 * T ^ 2) ∈
        Wave3GPrivateTenMask.represented (s.toAdmitted.mask (afterA.take s.toAdmitted.fresh)))
        x.2.1 at he
    simpa only [Wave3GPrivateTenRows64.target, CofinalPrivateScreenCaptureCm.count,
      NumericPrivateVisitNormCm.norm, MainPrivateQuotaRun.count, Equiv.apply_symm_apply] using he
  have hmissDepth : (CofinalPrivateScreenDebitCm.missing rh cg
      (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))).depth ≤
      s.toAdmitted.before + s.toAdmitted.fresh := by
    have h1 := (CofinalProductionWordDepthCm.prefixes rh cg
      (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))).2
    rw [← s.before_eq] at h1
    omega
  have hGuarded : guardedMainJobOf
      (s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v)) rawJobOf
      (x.1, x.2.1)
      ((.complete hA, some (CofinalMainPoolLawCm.raw setupOut.main.leafMain)),
        ((((some setupOut.main.wordMain, setupOut.groupedPool.gs),
          some setupOut.groupedProbe.wordGrp),
          some ((setupOut.wide.QWide, setupOut.wide.rWide), setupOut.wide.xsWide)),
          some setupOut.wide.wordWide)) = some job := by
    unfold guardedMainJobOf
    rw [hRaw]
    dsimp only
    simp only [hPaid, hDepth, and_self, ite_true]
  obtain ⟨⟨htake, htally⟩, hcharged⟩ :=
    Wave3GConcreteCascadeWiringCm.cascadeBad_deterministic_unpack
      rh cg pos s.toAdmitted.mask (pfxAfterSetup rh grh column)
      (guardedMainJobOf (s.toAdmitted.fresh - setupCoinsCap (auxCount column (u * v)) (u * v)) rawJobOf)
      x hnot hmissDepth hA afterA hcomp hupper _ setupOut.wide.afterWideProbe
      setupOut.hpfxAfterSetup job hGuarded receipts rest hRead
  have hMask := s.toAdmitted.mask (afterA.take s.toAdmitted.fresh)
  have hTallyRows : CofinalPrivateOversampleEligibleCm.tally
      (s.toAdmitted.mask (afterA.take s.toAdmitted.fresh)) (job.rows.map Row.retained) =
      CofinalPrivateOversampleEligibleCm.tally
        (s.toAdmitted.mask (afterA.take s.toAdmitted.fresh)) hA.rows := by
    rw [← hRowsEq, CofinalMainOversampleChargeCm.tally_augmented]
  have hSucc : CofinalPrivateOversampleEligibleCm.tally
      (s.toAdmitted.mask (afterA.take s.toAdmitted.fresh)) (job.rows.map Row.retained) ≤
      (MainOutcomeBitsCm.flags numbered).count true := by
    apply CofinalMainOversampleChargeCm.successful
      (s.toAdmitted.mask (afterA.take s.toAdmitted.fresh)) job.lo job.hi job.rows numbered hLenRec
    · rwa [← hElig, ← hRecEq]
    · exact hNoFactor
  have hFlagPriv : 64 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤
      (MainOutcomeBitsCm.flags numbered).count true := by
    rw [hTallyRows] at hSucc
    exact hcount64.trans (htally.trans hSucc)
  have hBcolLe : B column ≤ B privateRates := by
    have hR : (B column : ℝ) ≤ (B privateRates : ℝ) := le_of_lt marginBase
    exact Rat.cast_le.mp hR
  have hFlagCol : 64 * LatePrivateCutoffs.units (B column) (u * v) ≤
      (MainOutcomeBitsCm.flags numbered).count true :=
    (Nat.mul_le_mul_left 64 (units_mono hBcolLe (u * v))).trans hFlagPriv
  have hPickedLen := Wave3GConcreteCascadeCleanBridgeCm.picked_length_eq ss numbered (2 * minRows)
    hLenSS (hMinLe.trans hFlagPriv)
  exact ⟨htake, hcharged, hFlagPriv, hFlagCol, hPickedLen⟩

/-! ### Section 2. Concrete `.auxiliary` Phase Predicate (`goldenAuxBad`) & Room-Level Bound -/

/-- Output type of `pfxWidePool` (right before the Wide field draw `rWidePool`). -/
abbrev WidePoolOut : Type :=
  (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
    ((Option (List Bool) ×
      List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) ×
      Option (List Bool))

/-- Concrete Wide field reader mounted on `rWidePool` (`FreshAuxReachedLawCm.reader`). -/
@[expose] def goldenWidePool (Bcol : ℚ) (N : ℕ) [NeZero N]
    (keepWide : ℕ → ℕ → List (Option ℤ) → Prop)
    (mountWide : ℕ → ℕ → List (Option ℤ) → RelaxedDispatchCm.Mount N) :
    Reader (Option (RelaxedDispatchCm.Mount N)) :=
  CofinalWideFirstFieldLawCm.fields N (MWide Bcol N) (nWide Bcol N) keepWide mountWide

/-- Guarded Wide-good predicate ensuring `Wave3GAuxiliaryLossCm.wide_stage_loss` holds
pointwise for every `good` mid-state `m`. -/
@[expose] def wideGoodGuarded {N : ℕ} [NeZero N] (Bcol : ℚ) (large : 64 ≤ N.size)
    (env : 0 < FifthIncoming.envSize (MWide Bcol N))
    (keepWide : ℕ → ℕ → List (Option ℤ) → Prop)
    (mountWide : ℕ → ℕ → List (Option ℤ) → RelaxedDispatchCm.Mount N)
    (main : List (Record N)) (lower top columns : ℕ) : Prop :=
  0 < columns ∧
  main.length ≤ 64 * columns ∧
  48 * columns ≤ (MainOutcomeBitsCm.flags main).count true ∧
  Survey.largest (CappedPrivateDescendantDemandCm.requests lower
    (FifthOwnRationalPopulation.rationalCutoff N) main) ≤
    ⌊(IntegerInputScales.D N) ^ (IntegerInputScales.B N / 2 ^ 25)⌋₊ ∧
  (∀ a ∈ (WideReachedOriginalTapeCm.law N (nWide Bcol N) (MWide Bcol N) large env).support,
    ∀ c, WideReachedOriginalTapeCm.reached keepWide mountWide a = some c →
      WideReachedTreeDebitCm.Resident c) ∧
  (∀ a ∈ (WideReachedOriginalTapeCm.law N (nWide Bcol N) (MWide Bcol N) large env).support,
    ∀ c, WideReachedOriginalTapeCm.reached keepWide mountWide a = some c →
    ∀ p ∈ WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N) main,
      ReachedAuxiliarySource.inPrimeInterval c.field.S.base c.field.S.first.parent p = true) ∧
  (∀ p ∈ WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N) main,
    (WideReachedOriginalTapeCm.law N (nWide Bcol N) (MWide Bcol N) large env).mean
      (WideReachedErasureRawMixCm.bad
        (WideReachedOriginalTapeCm.reached keepWide mountWide) p) ≤
      (IntegerInputScales.D N) ^ (-IntegerInputScales.B N / 2 ^ 24))

/-- Concrete commuted Wide short-erasure fault predicate (`commutedWideBad`) mounted on
`pfxWidePool` and `goldenWidePool`. -/
@[expose] def goldenWideShort
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (Bpriv ζpriv : ℚ) (before fresh : ℕ)
    (excl : PhysicalRootedLaw.Tape → Wave3GPrivateTenMask.Mask (u * v))
    (keepWide : ℕ → ℕ → List (Option ℤ) → Prop)
    (mountWide : ℕ → ℕ → List (Option ℤ) → RelaxedDispatchCm.Mount (u * v))
    (midStep : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v) →
      WidePoolOut → Reader WidePoolOut)
    (good : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v) →
      WidePoolOut → WidePoolOut → Prop)
    (mainOf : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v) →
      WidePoolOut → WidePoolOut → List (Record (u * v)))
    (occurrence ordinal lower top columns : ℕ)
    (nextLeaf : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v) →
      WidePoolOut → WidePoolOut → RelaxedDispatchCm.Mount (u * v) →
      List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word) →
      Reader CofinalWideFirstErasureCm.Leaf)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)) : Prop :=
  Wave3GConcreteWideCommutedStageCm.commutedWideBad
    (pfxWidePool rh grh column)
    (goldenWidePool (B column) (u * v) keepWide mountWide)
    midStep good mainOf occurrence ordinal lower top columns nextLeaf
    (admitOnTail Bpriv ζpriv excl) x

/-- Concrete multi-band Narrow miss fault predicate on `m` descending Narrow bands after
a post-`rMainPool` prefix `pfxOfTail rh grh (B column) tailN`. -/
@[expose] def goldenNarrowMiss
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (Bpriv ζpriv : ℚ) (before fresh m : ℕ)
    (excl : PhysicalRootedLaw.Tape → Wave3GPrivateTenMask.Mask (u * v))
    {CN : Type}
    (tailN : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw → Reader CN)
    (rsN : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v) →
      (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN →
      Fin m → Reader Bool)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)) : Prop :=
  readEvent
    ((pfxOfTail rh grh (B column) tailN (x.1, x.2.1)).bind fun a =>
      (Wave3GAuxiliaryLossCm.anyBandMiss m (rsN (x.1, x.2.1) a)).bind fun b =>
        .done (admitOnTail Bpriv ζpriv excl (x.1, x.2.1) a ∧ b = true))
    (fun p => p) (List.ofFn x.2.2)

/-- Concrete `.auxiliary` phase predicate combining `goldenWideShort` and `goldenNarrowMiss`. -/
@[expose] def goldenAuxBad
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (Bpriv ζpriv : ℚ) (before fresh m : ℕ)
    (excl : PhysicalRootedLaw.Tape → Wave3GPrivateTenMask.Mask (u * v))
    (keepWide : ℕ → ℕ → List (Option ℤ) → Prop)
    (mountWide : ℕ → ℕ → List (Option ℤ) → RelaxedDispatchCm.Mount (u * v))
    (midStep : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v) →
      WidePoolOut → Reader WidePoolOut)
    (good : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v) →
      WidePoolOut → WidePoolOut → Prop)
    (mainOf : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v) →
      WidePoolOut → WidePoolOut → List (Record (u * v)))
    (occurrence ordinal lower top columns : ℕ)
    (nextLeaf : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v) →
      WidePoolOut → WidePoolOut → RelaxedDispatchCm.Mount (u * v) →
      List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word) →
      Reader CofinalWideFirstErasureCm.Leaf)
    {CN : Type}
    (tailN : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw → Reader CN)
    (rsN : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v) →
      (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN →
      Fin m → Reader Bool)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)) : Prop :=
  Wave3GConcreteAuxAndSparseWiringCm.auxFaultOf
    (goldenWideShort rh grh column Bpriv ζpriv before fresh excl keepWide mountWide
      midStep good mainOf occurrence ordinal lower top columns nextLeaf)
    (goldenNarrowMiss rh grh column Bpriv ζpriv before fresh m excl tailN rsN)
    x

/-- Room-level eventual `.auxiliary` phase bound for `goldenAuxBad` on every `ConcreteSetup`. -/
theorem goldenAuxBad_room_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ))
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
            ∀ (hEnvWide : 0 < FifthIncoming.envSize (MWide (B column) (u * v)))
              (keepWide : ℕ → ℕ → List (Option ℤ) → Prop)
              (mountWide : ℕ → ℕ → List (Option ℤ) → RelaxedDispatchCm.Mount (u * v))
              (midStep : Classes u v ×
                (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
                WidePoolOut → Reader WidePoolOut)
              (mainOf : Classes u v ×
                (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
                WidePoolOut → WidePoolOut → List (Record (u * v)))
              (occurrence ordinal lower top columns : ℕ)
              (nextLeaf : Classes u v ×
                (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
                WidePoolOut → WidePoolOut → RelaxedDispatchCm.Mount (u * v) →
                List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word) →
                Reader CofinalWideFirstErasureCm.Leaf)
              (_hWideDepth : ∀ y,
                ((pfxWidePool rh grh column y).bind fun a =>
                  (Wave3GConcreteWideCommutedStageCm.commutedWideStep
                    (goldenWidePool (B column) (u * v) keepWide mountWide)
                    (midStep y a)
                    (fun mm => wideGoodGuarded (B column) s.h64 hEnvWide keepWide mountWide
                      (mainOf y a mm) lower top columns)
                    (mainOf y a) occurrence ordinal lower top columns (nextLeaf y a)).bind
                    fun b => .done (admitOnTail (B privateRates) (ζ privateRates) excl y a ∧ b = true)).depth ≤
                  s.toAdmitted.before + s.toAdmitted.fresh)
              {m : ℕ} (_hm : m ≤ 24) {CN : Type}
              (tailN : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw → Reader CN)
              (rsN : Classes u v ×
                (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
                (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN →
                Fin m → Reader Bool)
              (_hNBefore : ∀ (y : Classes u v ×
                  (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)),
                (pfxOfTail rh grh (B column) tailN y).depth ≤
                s.toAdmitted.before + s.toAdmitted.fresh)
              (_hNCombined : ∀ (y : Classes u v ×
                  (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)),
                ((pfxOfTail rh grh (B column) tailN y).bind fun a =>
                  (Wave3GAuxiliaryLossCm.anyBandMiss m (rsN y a)).bind fun b =>
                    .done (admitOnTail (B privateRates) (ζ privateRates) excl y a ∧ b = true)).depth ≤
                  s.toAdmitted.before + s.toAdmitted.fresh)
              (_hNBound : ∀ y a, admitOnTail (B privateRates) (ζ privateRates) excl y a →
                ∀ i : Fin m, (rsN y a i).mean (fun b => indicator (b = true)) ≤ (1 / 480 : ℝ)),
              let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
                (B privateRates) (ζ privateRates)
                s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
              prob (fun x => admit x ∧
                  goldenAuxBad rh grh column (B privateRates) (ζ privateRates)
                    s.toAdmitted.before s.toAdmitted.fresh m excl keepWide mountWide midStep
                    (fun y a mm => wideGoodGuarded (B column) s.h64 hEnvWide keepWide mountWide
                      (mainOf y a mm) lower top columns)
                    mainOf occurrence ordinal lower top columns nextLeaf tailN rsN x) ≤
                Wave3GConstantBatch.phasePrice .auxiliary * prob admit := by
  have haux : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxEq, room.countValue]
    linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  filter_upwards [
    Wave3GAuxiliaryLossCm.wide_erasure_allowance,
    IntegerInputScales.geometry,
    Wave3GConcreteOpeningWiringCm.setup_scales_eventual rh grh room column privateRates
      z k zp colEq privateSlack marginBase hclock haux]
    with N hAllow hGeo hSc
  intro valid odd rough u v hu hv hN oddN pos s cg excl hEnvWide keepWide mountWide
    midStep mainOf occurrence ordinal lower top columns nextLeaf hWideDepth
    m hm CN tailN rsN hNBefore hNCombined hNBound admit
  subst hN
  have : NeZero (u * v) := ⟨pos.ne'⟩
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
  have hWideBefore : ∀ (y : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v)),
      (pfxWidePool rh grh column y).depth ≤
        s.toAdmitted.before + s.toAdmitted.fresh := by
    intro y
    have hScr : (pfxScreens rh grh y).depth ≤ s.toAdmitted.before := by
      rw [s.before_eq]
      exact (CofinalProductionWordDepthCm.prefixes rh cg
        (classEquiv.symm y.1) (fun i => classEquiv.symm (y.2 i))).1
    have hp := pfxWidePool_depth_le rh grh column hSc y hScr
    unfold setupCoinsCap at hcapFresh
    omega
  have hDnn : 0 ≤ (IntegerInputScales.D (u * v)) ^ (-IntegerInputScales.B (u * v) / 2 ^ 24) :=
    Real.rpow_nonneg (by linarith [hGeo.1]) _
  have hWideBound : prob (fun x => admit x ∧
      goldenWideShort rh grh column (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh excl keepWide mountWide midStep
        (fun y a mm => wideGoodGuarded (B column) s.h64 hEnvWide keepWide mountWide
          (mainOf y a mm) lower top columns)
        mainOf occurrence ordinal lower top columns nextLeaf x) ≤
      (1 / 20 : ℝ) * prob admit := by
    refine Wave3GConcreteWideCommutedStageCm.commuted_wide_seeded_bound
      (pfxWidePool rh grh column)
      (goldenWidePool (B column) (u * v) keepWide mountWide)
      midStep
      (fun y a mm => wideGoodGuarded (B column) s.h64 hEnvWide keepWide mountWide
        (mainOf y a mm) lower top columns)
      mainOf occurrence ordinal lower top columns nextLeaf
      (admitOnTail (B privateRates) (ζ privateRates) excl) admit
      hWideBefore hWideDepth
      (fun x hx => admitOnTail_cover rh grh (B column) (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh excl s.toAdmitted.mask hmask hfieldFits _ x hx)
      ?_
    intro y a _
    refine Wave3GConcreteWideCommutedStageCm.commutedWideStep_mean_le _ _ _ _ _ _ _ _ _ _ ?_
    intro mm hg
    obtain ⟨hcols, hinv, hsucc, hfits, hres, hlive, hbad⟩ := hg
    exact Wave3GAuxiliaryLossCm.wide_stage_loss s.h64 hEnvWide
      (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh)
      keepWide mountWide (mainOf y a mm) occurrence ordinal lower top columns
      ⌊(IntegerInputScales.D (u * v)) ^ (IntegerInputScales.B (u * v) / 2 ^ 25)⌋₊ (nextLeaf y a mm) hres hcols hinv hsucc hfits hlive hbad
      (hAllow le_rfl) hDnn
  have hNarrowBound : prob (fun x => admit x ∧
      goldenNarrowMiss rh grh column (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh m excl tailN rsN x) ≤
      (1 / 20 : ℝ) * prob admit :=
    Wave3GNarrowBandDebitCm.multi_band_narrow_20_seeded hm
      (pfxOfTail rh grh (B column) tailN) rsN
      (admitOnTail (B privateRates) (ζ privateRates) excl) admit
      (goldenNarrowMiss rh grh column (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh m excl tailN rsN)
      hNBefore hNCombined
      (fun x hx => admitOnTail_cover rh grh (B column) (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh excl s.toAdmitted.mask hmask hfieldFits tailN x hx)
      (fun _ _ h => h) hNBound
  exact Wave3GConcreteAuxAndSparseWiringCm.auxiliary_phase_bound _ _ admit hWideBound hNarrowBound

/-! ### Section 3. Stage 2 + Stage 3 Execution, Early-Factor Exclusion, Rates, Quota & Fibre Replay -/

/-- Complete executed Stage 2 + Stage 3 witness up to `mScan2` (entering Stage 4),
with all early-factor branches ruled out (`MainFactorPickCm.first = none`,
`scan1 found = false`, `scan2 found = false`). -/
structure Stage23Executed {N : ℕ}
    (start : Store Compact.Stack Cell)
    (outPrelude : Store CofinalGroupedAndWideCm.Tape Cell) where
  outMain : Store CofinalMainSignedSchedulerCm.Tape Cell
  mRec : Store Tape Cell
  mPrep : Store Tape Cell
  mWide : Store Tape Cell
  mScan1 : Store Tape Cell
  mMir : Store Tape Cell
  mInst : Store Tape Cell
  mNar : Store Tape Cell
  mScan2 : Store Tape Cell
  lo : ℕ
  hi : ℕ
  M : ℕ
  rows : List (Record N)
  cMain : List Bool
  cWide : List Bool
  narrow : CofinalOddNarrowReachedClockCm.Reach
  wMain : ℕ
  wRec : ℕ
  wPrep : ℕ
  wWide : ℕ
  wScan1 : ℕ
  wMir : ℕ
  wInst : ℕ
  wScan2 : ℕ
  hMain : mainRest.Exec (overlay link (mainStart start) outPrelude) outMain cMain wMain
  hCont : canContinue (peek (overlay CofinalWinningDriverCm.main (searchStart start) outMain)) = true
  hRec : (receipt.subcall CofinalMainReceiptMountCm.block).Exec
    (overlay CofinalWinningDriverCm.main (searchStart start) outMain) mRec wRec
  fits : MainFactorPickCm.Fits lo hi M rows
  read : mRec CofinalWideFirstMainFactorMountCm.historyAt =
    (batch (HistoryDemandSurveyCm.mainFrame lo hi) rows).reverse
  noMainFactor : MainFactorPickCm.first rows = Option.none
  hPrep : (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
    mRec mPrep [] wPrep
  hWide : wideRun.Exec mPrep mWide cWide wWide
  hScan1 : scan.Exec mWide mScan1 wScan1
  scan1NotFound : found (peek mScan1) = false
  hMir : mirrorMain.Exec mScan1 mMir wMir
  hInst : install.Exec mMir mInst wInst
  narrowInput : narrow.input = mInst
  narrowDone : CofinalOddNarrowRunCm.returned mInst
    (CofinalOddNarrowReachedClockCm.done narrow) = mNar
  hScan2 : scan.Exec mNar mScan2 wScan2
  scan2NotFound : found (peek mScan2) = false

/-- Rule out an early Main proper factor (`MainFactorPickCm.first rows = some d`) on an
admitted `nativeFault` run whenever the Stage-2 early-factor bill fits `publicBudget`. -/
theorem stage2_no_early_main_factor
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : Seeded (Classes u v)
      (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh
      ∃ p, CofinalOversampleProductionObservedCm.failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA tail : List Bool)
    (hcomp : let cg := Link1AcceptedClosure.production_character_grh grh
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))
        CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (.complete hA, afterA))
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {mRec : Store Tape Cell}
    {cFirst cGrouped cPrelude cMain : List Bool}
    {wFirst wGrouped wPrelude wMain wRec : ℕ}
    (hcut : afterA = (cFirst ++ cGrouped ++ cPrelude ++ cMain) ++ tail)
    (hFirst : firstRest.Exec
      (overlay privateLink (firstStart (source privateRates k pos))
        (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
      outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec (overlay front (groupedStart (source privateRates k pos)) outFirst)
      outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec (overlay oldLink (preludeStart (source privateRates k pos)) outGrouped)
      outPrelude cPrelude wPrelude)
    (hMain : mainRest.Exec (overlay link (mainStart (source privateRates k pos)) outPrelude)
      outMain cMain wMain)
    (hCont : canContinue (peek (overlay CofinalWinningDriverCm.main
      (searchStart (source privateRates k pos)) outMain)) = true)
    (hRec : (receipt.subcall CofinalMainReceiptMountCm.block).Exec
      (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain) mRec wRec)
    (j f clock : List Cell) (lo hi M : ℕ) (rows : List (Record (u * v)))
    (fits : MainFactorPickCm.Fits lo hi M rows)
    (read : mRec CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) rows).reverse)
    (input : CofinalWideFirstMainFactorMountCm.compactProjection mRec =
      Compact.setup (Compact.bin (u * v)) j f clock [] [])
    (hBillFits : ∀ d : MainFactorPickCm.Proper (u * v),
      Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
        (Wave3GConcreteRunsFromLandingCm.privMaxLen
          (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
        (wFirst + wGrouped + wPrelude + wMain +
          ((wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 +
              (ScheduledPrivateDivisorReturnCm.price (u * v) j f clock .nil d.val + 2))) + 1 +
              ((1 + 2) + 1 + ((tape (MainFactorPickCm.saved (some d))).length + 2)))) + 2)) ≤
        CofinalScheduleBudgetSplitCm.publicBudget k (u * v)) :
    MainFactorPickCm.first rows = Option.none := by
  cases hhit : MainFactorPickCm.first rows with
  | none => rfl
  | some d =>
    obtain ⟨state, sw, hsw, hPub, hRuns⟩ :=
      Wave3GConcreteStages23ExecCm.stage2_main_factor_early_runs
        (source privateRates k pos)
        (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA)
        (Wave3GConcretePrivateSourceCm.source_x_eq privateRates k pos)
        hFirst hGrouped hPrelude hMain hCont hRec j f clock lo hi M rows fits read input hhit
    exact (Wave3GConcreteEarlyShortcutCm.contradict_of_factor_runs odd pos s x hfault hA afterA
      (cFirst ++ cGrouped ++ cPrelude ++ cMain) tail state sw d.val hcomp hcut
      (hsw.trans (hBillFits d)) hPub hRuns).elim

/-- Rule out `scan1` finding a proper factor (`found (peek mScan1) = true`) on an
admitted `nativeFault` run whenever the Stage-3 `scan1` bill fits `publicBudget`. -/
theorem stage3_no_early_scan1_factor
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : Seeded (Classes u v)
      (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh
      ∃ p, CofinalOversampleProductionObservedCm.failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA tail : List Bool)
    (hcomp : let cg := Link1AcceptedClosure.production_character_grh grh
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))
        CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (.complete hA, afterA))
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {mRec mPrep mWide mScan1 : Store Tape Cell}
    {cFirst cGrouped cPrelude cMain cWide : List Bool}
    {wFirst wGrouped wPrelude wMain wRec wPrep wWide wScan1 : ℕ}
    (hcut : afterA = (cFirst ++ cGrouped ++ cPrelude ++ cMain ++ ([] ++ cWide)) ++ tail)
    (hFirst : firstRest.Exec
      (overlay privateLink (firstStart (source privateRates k pos))
        (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
      outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec (overlay front (groupedStart (source privateRates k pos)) outFirst)
      outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec (overlay oldLink (preludeStart (source privateRates k pos)) outGrouped)
      outPrelude cPrelude wPrelude)
    (hMain : mainRest.Exec (overlay link (mainStart (source privateRates k pos)) outPrelude)
      outMain cMain wMain)
    (hCont : canContinue (peek (overlay CofinalWinningDriverCm.main
      (searchStart (source privateRates k pos)) outMain)) = true)
    (hRec : (receipt.subcall CofinalMainReceiptMountCm.block).Exec
      (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain) mRec wRec)
    (lo hi M : ℕ) (rows : List (Record (u * v)))
    (fits : MainFactorPickCm.Fits lo hi M rows)
    (read : mRec CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) rows).reverse)
    (absent : MainFactorPickCm.first rows = Option.none)
    (hPrep : (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
      mRec mPrep [] wPrep)
    (hWide : wideRun.Exec mPrep mWide cWide wWide)
    (hScan1 : scan.Exec mWide mScan1 wScan1)
    (hFactorPub : found (peek mScan1) = true →
      ∃ d, BitXHeap.Safe (u * v) d ∧ ∀ i, mScan1 (.inl i) = Compact.output (u * v) (some d) i)
    (hBillFits :
      Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
        (Wave3GConcreteRunsFromLandingCm.privMaxLen
          (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
        (wFirst + wGrouped + wPrelude + wMain +
          ((wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 + 3)) + 1 +
              (((wPrep + 1 + ((wWide + 1 + wScan1) + 1 + (1 + 2))) + 2) + 1 +
                ((tape T.nil).length + 2)))) + 2)) ≤
        CofinalScheduleBudgetSplitCm.publicBudget k (u * v)) :
    found (peek mScan1) = false := by
  cases hFound : found (peek mScan1) with
  | false => rfl
  | true =>
    obtain ⟨d, hSafe, hPub⟩ := hFactorPub hFound
    obtain ⟨state, sw, hsw, hStPub, hRuns⟩ :=
      Wave3GConcreteStages23ExecCm.stage3_scan1_factor_early_runs
        (source privateRates k pos)
        (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA)
        (Wave3GConcretePrivateSourceCm.source_x_eq privateRates k pos)
        hSafe hFirst hGrouped hPrelude hMain hCont hRec lo hi M rows fits read absent
        hPrep hWide hScan1 hFound hPub
    exact (Wave3GConcreteEarlyShortcutCm.contradict_of_factor_runs odd pos s x hfault hA afterA
      (cFirst ++ cGrouped ++ cPrelude ++ cMain ++ ([] ++ cWide)) tail state sw d hcomp hcut
      (hsw.trans hBillFits) hStPub hRuns).elim

/-- Rule out `scan2` finding a proper factor (`found (peek mScan2) = true`) on an
admitted `nativeFault` run whenever the Stage-3 `scan2` bill fits `publicBudget`. -/
theorem stage3_no_early_scan2_factor
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : Seeded (Classes u v)
      (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh
      ∃ p, CofinalOversampleProductionObservedCm.failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA tail : List Bool)
    (hcomp : let cg := Link1AcceptedClosure.production_character_grh grh
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))
        CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (.complete hA, afterA))
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {mRec mPrep mWide mScan1 mNar mScan2 : Store Tape Cell}
    {cFirst cGrouped cPrelude cMain cWide cNar : List Bool}
    {wFirst wGrouped wPrelude wMain wRec wPrep wWide wScan1 wNar wScan2 : ℕ}
    (hcut : afterA = (cFirst ++ cGrouped ++ cPrelude ++ cMain ++ ([] ++ (cWide ++ cNar))) ++ tail)
    (hFirst : firstRest.Exec
      (overlay privateLink (firstStart (source privateRates k pos))
        (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
      outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec (overlay front (groupedStart (source privateRates k pos)) outFirst)
      outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec (overlay oldLink (preludeStart (source privateRates k pos)) outGrouped)
      outPrelude cPrelude wPrelude)
    (hMain : mainRest.Exec (overlay link (mainStart (source privateRates k pos)) outPrelude)
      outMain cMain wMain)
    (hCont : canContinue (peek (overlay CofinalWinningDriverCm.main
      (searchStart (source privateRates k pos)) outMain)) = true)
    (hRec : (receipt.subcall CofinalMainReceiptMountCm.block).Exec
      (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain) mRec wRec)
    (lo hi M : ℕ) (rows : List (Record (u * v)))
    (fits : MainFactorPickCm.Fits lo hi M rows)
    (read : mRec CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) rows).reverse)
    (absent : MainFactorPickCm.first rows = Option.none)
    (hPrep : (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
      mRec mPrep [] wPrep)
    (hWide : wideRun.Exec mPrep mWide cWide wWide)
    (hScan1 : scan.Exec mWide mScan1 wScan1)
    (hFound1 : found (peek mScan1) = false)
    (hNar : (CofinalWideFirstMixedCm.installDemand.draw.seq CofinalOddNarrowRunCm.block).Exec
      mScan1 mNar cNar wNar)
    (hScan2 : scan.Exec mNar mScan2 wScan2)
    (hFactorPub : found (peek mScan2) = true →
      ∃ d, BitXHeap.Safe (u * v) d ∧ ∀ i, mScan2 (.inl i) = Compact.output (u * v) (some d) i)
    (hBillFits :
      Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
        (Wave3GConcreteRunsFromLandingCm.privMaxLen
          (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
        (wFirst + wGrouped + wPrelude + wMain +
          ((wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 + 3)) + 1 +
              (((wPrep + 1 + ((wWide + 1 + wScan1) + 1 +
                ((wNar + 1 + (wScan2 + 1 + (1 + 2))) + 2))) + 2) + 1 +
                ((tape T.nil).length + 2)))) + 2)) ≤
        CofinalScheduleBudgetSplitCm.publicBudget k (u * v)) :
    found (peek mScan2) = false := by
  cases hFound2 : found (peek mScan2) with
  | false => rfl
  | true =>
    obtain ⟨d, hSafe, hPub⟩ := hFactorPub hFound2
    obtain ⟨state, sw, hsw, hStPub, hRuns⟩ :=
      Wave3GConcreteStages23ExecCm.stage3_scan2_factor_early_runs
        (source privateRates k pos)
        (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA)
        (Wave3GConcretePrivateSourceCm.source_x_eq privateRates k pos)
        hSafe hFirst hGrouped hPrelude hMain hCont hRec lo hi M rows fits read absent
        hPrep hWide hScan1 hFound1 hNar hScan2 hFound2 hPub
    exact (Wave3GConcreteEarlyShortcutCm.contradict_of_factor_runs odd pos s x hfault hA afterA
      (cFirst ++ cGrouped ++ cPrelude ++ cMain ++ ([] ++ (cWide ++ cNar))) tail state sw d
      hcomp hcut (hsw.trans hBillFits) hStPub hRuns).elim

/-- Combined room-level rate bound: when Stages 1–3 costs are bounded at
`2 * (B column : ℝ) + (margin : ℝ) / 2` (for Wide/Main/trim/prep) and strictly below
`2 * (B privateRates : ℝ)` (for Odd-Narrow + install + scans), the combined work rate
lies strictly below `CofinalScheduledWinsCm.coefficient k` and `landingBill` eventually
fits `CofinalScheduleBudgetSplitCm.publicBudget k N`. -/
theorem golden_stages23_rates_fit_publicBudget
    {X : ℕ → Type} {target : ℝ} {g : ℕ}
    (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve)
    (genEq : ScheduledNativeClockCm.gen k = g)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k)
    {wStage1 wStage2 wWide wScan1 wNarrowInst wScan2 : Cost X}
    (r1 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) wStage1)
    (r2 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) wStage2)
    (rWide : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) wWide)
    (rScan1 : Rate (2 * (B column : ℝ) + (margin : ℝ) / 2) wScan1)
    (rNarrow : Rate (2 * (B privateRates : ℝ)) wNarrowInst)
    (rScan2 : Rate (2 * (B privateRates : ℝ)) wScan2) :
    let bMax := max (2 * (B column : ℝ) + (margin : ℝ) / 2) (2 * (B privateRates : ℝ))
    bMax < CofinalScheduledWinsCm.coefficient k ∧
    Rate bMax (fun N x =>
      wStage1 N x + wStage2 N x + wWide N x + wScan1 N x + wNarrowInst N x + wScan2 N x) ∧
    (∀ᶠ N : ℕ in atTop, ∀ x : X N,
      Wave3GConcreteRunsFromLandingCm.landingBill N
        (Wave3GConcretePrivMaxRateCm.sourceEnvelope k N)
        (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin k N)
        (wStage1 N x + wStage2 N x + wWide N x + wScan1 N x + wNarrowInst N x + wScan2 N x) ≤
        CofinalScheduleBudgetSplitCm.publicBudget k N) := by
  intro bMax
  obtain ⟨hPrivLt, _, hColHalfLt, _⟩ :=
    Wave3GConcretePublicClockFitsCm.room_rate_strict_bounds room column privateRates z margin k
      zp mp mr genEq colEq hclock
  obtain ⟨hlow, _, _, _, hzp⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp
      colEq privateSlack marginBase
  have hbMaxLt : bMax < CofinalScheduledWinsCm.coefficient k := max_lt hColHalfLt hPrivLt
  have h1 : Rate bMax wStage1 := r1.widen (le_max_left _ _)
  have h2 : Rate bMax wStage2 := r2.widen (le_max_left _ _)
  have hW : Rate bMax wWide := rWide.widen (le_max_left _ _)
  have hS1 : Rate bMax wScan1 := rScan1.widen (le_max_left _ _)
  have hN : Rate bMax wNarrowInst := rNarrow.widen (le_max_right _ _)
  have hS2 : Rate bMax wScan2 := rScan2.widen (le_max_right _ _)
  have hSum : Rate bMax (fun N x =>
      wStage1 N x + wStage2 N x + wWide N x + wScan1 N x + wNarrowInst N x + wScan2 N x) :=
    ((((h1.add h2).add hW).add hS1).add hN).add hS2
  have hBasePriv : (19 / 20 : ℝ) ≤ (B privateRates : ℝ) := by
    have hlt : (B column : ℝ) < (B privateRates : ℝ) := marginBase
    linarith
  have hzSmall' : (ζ privateRates : ℝ) ≤ 1 / 4000 := by
    change (value privateRates.slack : ℝ) ≤ 1 / 4000
    rw [privateSlack]; exact zSmall
  have hFits := Wave3GConcretePrivMaxRateCm.eventual_landingBill_fits_publicBudget
    column privateRates margin k _ hSum hbMaxLt hBasePriv hzp hzSmall' hPrivLt
  exact ⟨hbMaxLt, hSum, hFits⟩

/-- Non-short tag, `32 * units (B privateRates) (u * v) ≤ l.count`, and
`¬ LaterBandTargetLatchCm.missed report` from `¬ goldenAuxBad` + `CofinalWideFirstMeasuredBranchCm.native`. -/
theorem golden_stage3_quota_and_no_miss
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v kFam : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (before fresh m : ℕ)
    (excl : PhysicalRootedLaw.Tape → Wave3GPrivateTenMask.Mask (u * v))
    (keepWide : ℕ → ℕ → List (Option ℤ) → Prop)
    (mountWide : ℕ → ℕ → List (Option ℤ) → RelaxedDispatchCm.Mount (u * v))
    (midStep : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → Reader WidePoolOut)
    (good : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → WidePoolOut → Prop)
    (mainOf : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → WidePoolOut → List (Record (u * v)))
    (occurrence ordinal lower top : ℕ)
    (nextLeaf : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → WidePoolOut → RelaxedDispatchCm.Mount (u * v) →
      List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word) →
      Reader CofinalWideFirstErasureCm.Leaf)
    {CN : Type}
    (tailN : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw → Reader CN)
    (rsN : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN →
      Fin m → Reader Bool)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh))
    (hnot : ¬ goldenAuxBad rh grh column (B privateRates) (ζ privateRates) before fresh m excl
      keepWide mountWide midStep good mainOf occurrence ordinal lower top
      (LatePrivateCutoffs.units (B privateRates) (u * v)) nextLeaf tailN rsN x)
    (a : WidePoolOut) (mid1 : List Bool)
    (hpfx : (pfxWidePool rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) = some (a, mid1))
    (hadmitA : admitOnTail (B privateRates) (ζ privateRates) excl (x.1, x.2.1) a)
    (c : RelaxedDispatchCm.Mount (u * v)) (mid2 : List Bool)
    (hwide : (goldenWidePool (B column) (u * v) keepWide mountWide).read mid1 = some (some c, mid2))
    (mm : WidePoolOut) (mid3 : List Bool)
    (hmid : (midStep (x.1, x.2.1) a).read mid2 = some (mm, mid3))
    (hgood : good (x.1, x.2.1) a mm)
    (outs : List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word))
    (mid4 : List Bool)
    (hqueue : (WideReachedQueueBookCm.reader c
      (WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff (u * v))
        (mainOf (x.1, x.2.1) a mm))).read mid3 = some (outs, mid4))
    (F : NativeMixedLedger.Family (u * v) kFam) (f : T)
    (l : Ledger (u * v)) (caps : PrivateMixedRationalTailCm.Caps) (budget q : ℕ)
    (positive : 0 < q) (seed : ZMod (u * v))
    (slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F f))
    (fair : Stream) (cursor : ℕ)
    (narrowCerts : List PrivateCompletionMaskCm.Certificate)
    (report : List Bool) (rem : List Bool)
    (hnext : (nextLeaf (x.1, x.2.1) a mm c outs).read mid4 =
      some (⟨narrowCerts, report, l.count⟩, rem))
    (aN : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN)
    (midN : List Bool)
    (hpfxN : (pfxOfTail rh grh (B column) tailN (x.1, x.2.1)).read (List.ofFn x.2.2) =
      some (aN, midN))
    (hadmitN : admitOnTail (B privateRates) (ζ privateRates) excl (x.1, x.2.1) aN)
    (hNLen : (Wave3GAuxiliaryLossCm.anyBandMiss m (rsN (x.1, x.2.1) aN)).depth ≤ midN.length)
    (hMissLatch : ∀ remMiss,
      (Wave3GAuxiliaryLossCm.anyBandMiss m (rsN (x.1, x.2.1) aN)).read midN =
        some (false, remMiss) → ¬ LaterBandTargetLatchCm.missed report)
    (out : Store PrivateMixedDriverTailCm.Tape Cell)
    (tag : out PrivateMixedDriverTailCm.tagAt =
      [(chosen l caps budget q positive seed slots fair cursor).tag])
    (price : q ≤ 32 * LatePrivateCutoffs.units (B privateRates) (u * v))
    (complete : ∀ p ∈ (CappedPrivateDescendantDemandCm.requests lower
        (FifthOwnRationalPopulation.rationalCutoff (u * v)) (mainOf (x.1, x.2.1) a mm)).flatten,
      p ≤ top → PrivateCompletionMaskCm.covered narrowCerts p = true)
    (noFactor : ¬ WideReachedQueueBookCm.foundFactor outs)
    {beforeMask model : Store WideQualifiedMaskCm.Port Cell} {liveWork modelWork : ℕ}
    (erased : WideErasureUseCm.block.Exec beforeMask l.resident.erasure liveWork)
    (measured : WideErasureUseCm.block.Exec beforeMask model modelWork)
    (mask : model WideQualifiedMaskCm.maskPort = BitTape.bits
      (SuccessfulDescendantMaskCm.mask (mainOf (x.1, x.2.1) a mm)
        (WideCompletionGateCm.qualified report
          (CofinalWideFirstErasureCm.wideCerts
            (WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff (u * v))
              (mainOf (x.1, x.2.1) a mm))
            occurrence ordinal outs)
          narrowCerts)
        lower (FifthOwnRationalPopulation.rationalCutoff (u * v)))) :
    out PrivateMixedDriverTailCm.tagAt ≠ [Exit.short.tag] ∧
    32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ l.count ∧
    ¬ LaterBandTargetLatchCm.missed report := by
  -- Step 1: prove `anyBandMiss` returned `false` from `¬ goldenNarrowMiss`
  obtain ⟨bMiss, remMiss, hReadMiss⟩ :=
    Wave3GConcreteSetupPhaseClosedCm.reader_read_some_of_depth_le
      (Wave3GAuxiliaryLossCm.anyBandMiss m (rsN (x.1, x.2.1) aN)) midN hNLen
  have hbFalse : bMiss = false := by
    cases bMiss with
    | false => rfl
    | true =>
      exfalso
      apply hnot
      refine Or.inr ?_
      refine ⟨admitOnTail (B privateRates) (ζ privateRates) excl (x.1, x.2.1) aN ∧ true = true,
        remMiss, ?_, ⟨hadmitN, rfl⟩⟩
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      refine ⟨aN, midN, hpfxN, ?_⟩
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      exact ⟨true, remMiss, hReadMiss, rfl⟩
  subst hbFalse
  have hClear : ¬ LaterBandTargetLatchCm.missed report := hMissLatch remMiss hReadMiss
  -- Step 2: unpack `¬ goldenWideShort` to `¬ CofinalWideFirstErasureCm.admittedFailure`
  have hnotWide : ¬ goldenWideShort rh grh column (B privateRates) (ζ privateRates) before fresh excl
      keepWide mountWide midStep good mainOf occurrence ordinal lower top
      (LatePrivateCutoffs.units (B privateRates) (u * v)) nextLeaf x :=
    fun hw => hnot (Or.inl hw)
  have hNoFail := Wave3GConcreteWideCommutedStageCm.not_commutedWideBad_unpack
    (pfxWidePool rh grh column) (goldenWidePool (B column) (u * v) keepWide mountWide)
    midStep good mainOf occurrence ordinal lower top
    (LatePrivateCutoffs.units (B privateRates) (u * v)) nextLeaf
    (admitOnTail (B privateRates) (ζ privateRates) excl) x hnotWide
    a mid1 hpfx hadmitA c mid2 hwide mm mid3 hmid hgood outs mid4 hqueue
    ⟨narrowCerts, report, l.count⟩ rem hnext
  have hNotShort : out PrivateMixedDriverTailCm.tagAt ≠ [Exit.short.tag] := by
    intro hShort
    exact hNoFail (CofinalWideFirstMeasuredBranchCm.native F f l caps budget q positive seed
      slots fair cursor (mainOf (x.1, x.2.1) a mm)
      (WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff (u * v))
        (mainOf (x.1, x.2.1) a mm))
      occurrence ordinal lower top (FifthOwnRationalPopulation.rationalCutoff (u * v))
      (32 * LatePrivateCutoffs.units (B privateRates) (u * v))
      outs narrowCerts report out tag hShort price hClear complete noFactor erased measured mask)
  have hCount : 32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ l.count := by
    by_contra hlt
    have hlt' : l.count < 32 * LatePrivateCutoffs.units (B privateRates) (u * v) :=
      Nat.lt_of_not_ge hlt
    have hMaskEq := (CofinalWideFirstMeasuredBranchCm.same_measure l erased measured).1.trans mask
    exact hNoFail (CofinalWideFirstErasureLawCm.reached_leaf l (mainOf (x.1, x.2.1) a mm)
      (WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff (u * v))
        (mainOf (x.1, x.2.1) a mm))
      occurrence ordinal lower top (FifthOwnRationalPopulation.rationalCutoff (u * v))
      (32 * LatePrivateCutoffs.units (B privateRates) (u * v))
      outs narrowCerts report hClear complete hMaskEq hlt' noFactor)
  exact ⟨hNotShort, hCount, hClear⟩

/-- Compose `CofinalWideBilledRunCm.reached` directly with `stage3_wideRun_exec`, lifting
the sharp-billed Wide run to `CofinalWinningPostNarrowCm.wideRun.Exec` on the driver tape
with exact work `CofinalWideSharpPrefixRateCm.price` and fair-stream coverage. -/
theorem golden_stage3_wideRun_from_billed
    (r : WideAuxNumericScheduleCm.Rates) (q : Query)
    (x : WideReachedContextCodecCm.Input) (u : T)
    (wide : Store WideDirectContextWireCm.Wide Cell)
    (geometry : wide WideDirectContextWireCm.geometryAt =
      tape (WideDirectContextBlockCm.payload x u))
    (archive : wide WideDirectContextWireCm.rowsAt =
      tape (WideReachedResidentRowCm.entry x.row))
    (ready : WideDirectCoefficientCm.Ready (WideDirectContextBlockCm.mounted r x)
      (CofinalWideResidentGeometryCm.physical r ⟨x, rfl⟩))
    (paid : ∀ R, (WideDirectContextBlockCm.mounted r x).field.Active R →
      WideDirectDescentCm.reportUnit (WideDirectContextBlockCm.mounted r x)
        (CofinalWideResidentGeometryCm.physical r ⟨x, rfl⟩) *
        LateInternalGatePrices.genus R.child ≤
      CofinalWideResidentGeometryCm.reports r (⟨x, rfl⟩ : CofinalWideResidentGeometryCm.Reached x.row.N))
    (sourceWide : Store WideMainDemandCm.Base Cell) (main : List (Record x.row.N))
    (mask : Store WideQualifiedMaskCm.Port Cell) (lo hi firstLo firstHi K : ℕ)
    (stock : hi ≤ FifthOwnRationalPopulation.rationalCutoff x.row.N)
    (sourceMain : sourceWide CappedPrivateDescendantBatchCm.descendantPort =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main).reverse)
    (ctx : width (BandLowerDependenciesCm.bounds lo hi) ≤ K)
    (count : main.length.size ≤ K)
    (fitMain : ∀ a ∈ main,
      width (HistoryDemandSurveyCm.mainFrame firstLo firstHi a) ≤ K ∧
      Survey.wr (HistoryDemandSurveyCm.mainKeys lo hi a) ≤ K ∧
      HistoryDemandSurveyCm.mainFee lo hi a ≤ K)
    (fair : Stream)
    (b : WideReachedQueueBookCm.Book (WideDirectContextBlockCm.mounted r x)
      (WideMainDemandCm.primes lo hi main))
    (cover : Draw.Covers fair 0 (MainInternalFreshTape.toList _ b))
    (mPrep mWide : Store Tape Cell)
    (hStart : ∀ i,
      (WideEnumeratedReachedPrefixCm.bank
        (WideEnumeratedContextWireCm.start wide x (WideEnumeratedContextWireCm.saved q r))
        (WideEnumeratedReachedPrefixCm.vacant
          (WideReachedMainErasureCm.bank
            (WideReachedMainErasureCm.queueStart (WideDirectContextBlockCm.mounted r x)
              sourceWide lo hi x.row.occurrence x.row.ordinal)
            (WideReachedMainErasureCm.exportStart []) mask))) i =
      mPrep (CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))))
    (hEnd : ∀ i,
      (WideEnumeratedReachedPrefixCm.bank
        (WideEnumeratedContextWireCm.done r wide x (WideEnumeratedContextWireCm.saved q r))
        (WideReachedMainErasureCm.bank
          (WideReachedMainErasureCm.queueEnd (WideDirectContextBlockCm.mounted r x)
            sourceWide lo hi x.row.occurrence x.row.ordinal main
            (WideReachedQueueArchiveCm.items x.row.occurrence x.row.ordinal
              (WideMainDemandCm.primes lo hi main)
              (WideReachedQueueBookCm.outcome (WideDirectContextBlockCm.mounted r x)
                (WideMainDemandCm.primes lo hi main) b)))
          (WideReachedMainErasureCm.exportEnd
            (WideReachedQueueArchiveCm.items x.row.occurrence x.row.ordinal
              (WideMainDemandCm.primes lo hi main)
              (WideReachedQueueBookCm.outcome (WideDirectContextBlockCm.mounted r x)
                (WideMainDemandCm.primes lo hi main) b)))
          mask)) i =
      mWide (CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))))
    (hOther : ∀ p,
      (∀ i, p ≠ CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))) →
      mPrep p = mWide p) :
    ∃ used left,
      MainInternalFreshTape.toList _ b = used ++ left ∧
      Draw.Covers fair 0 used ∧
      wideRun.Exec mPrep mWide used
        (CofinalWideSharpPrefixRateCm.price r q ⟨x, rfl⟩ u lo hi firstLo firstHi K main) := by
  obtain ⟨used, left, hSplit, hCov, hExec, _, _, _⟩ :=
    CofinalWideBilledRunCm.reached r q x u wide geometry archive ready paid
      sourceWide main mask lo hi firstLo firstHi K stock sourceMain ctx count fitMain
      fair b cover
  exact ⟨used, left, hSplit, hCov,
    Wave3GConcreteStages23ExecCm.stage3_wideRun_exec hExec hStart hEnd hOther⟩

/-- Fibre-replayed Stage 2–3 agreement up to `mScan2` entering Stage 4: for every fibre
member `t : Fibre start (endpointClasses start draws)`, delivers identical post-screen
suffix `afterA`, identical Main reader, `Common reference ledger`, identical unread coin
cursor (`Draw.Covers fair cursor (sparseCoins ...)`), and trimmed CRT alignment. -/
theorem golden_stages23_fibre_replay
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
    (lo hi : ℕ) (c : Plan (u * v)) (s : Setting k (u * v))
    (xsA : List (Row (u * v)))
    (hCapA : xsA.map (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap)
    (reference : Ledger (u * v)) (commonFair : Stream) (commonCursor : ℕ)
    (flags : List Bool)
    (t : Fibre start (endpointClasses start draws))
    (ledger : Ledger (u * v))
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
      ∀ (xsT : List (Row (u * v))),
        xsT.map (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap →
        List.Forall₂ ReachedNarrowCRTMainTranscriptCm.PublicRow xsA xsT ∧
        MainJoinedSignedDriverCm.readRows c s lo hi 0 xsA =
          MainJoinedSignedDriverCm.readRows c s lo hi 0 xsT) ∧
    ReachedNarrowCRTPublicCm.Common reference ledger ∧
    Draw.Covers fair cursor
      (DescendantExpandedSparseCm.sparseCoins reference.records reference.count
        commonFair commonCursor) ∧
    Nonempty (ReachedNarrowCRTSelectionCm.Aligned start t
      (ReachedNarrowCRTCappedAlignmentCm.sharedAddress base cap flags) ledger) ∧
    ∀ r ∈ ledger.origins, ∃ i ∈ (Finset.univ : Finset (Fin rawLen)),
      i.val = ReachedNarrowCRTCappedAlignmentCm.sharedAddress base cap flags r.index := by
  have hMain := Wave3GConcreteStages23ExecCm.stage23_fibre_main_reader_agree
    rh cg start draws a afterA hA hreadA hunit hnoEarlySlot cap lo hi c s xsA hCapA t
  obtain ⟨hCom, hCov, hAl, hPres⟩ :=
    Wave3GConcreteStages23ExecCm.stage23_fibre_common_and_cursor
      t reference ledger mainField mainRows mask rules probes
      commonFair fair commonCursor cursor suffix src flags sameFlags hsub
  exact ⟨hMain, hCom, hCov, hAl, hPres⟩

/-- End-to-end builder for `Stage23Executed` on an admitted `nativeFault` run: combines
Stage 2 execution + Main early-factor exclusion (`stage2_no_early_main_factor`) +
Stage 3 Wide + `scan1` exclusion (`stage3_no_early_scan1_factor`) + `installDemand` +
Odd-Narrow + `scan2` exclusion (`stage3_no_early_scan2_factor`) into `Stage23Executed`
ready to enter Stage 4. -/
@[expose] def golden_stage23_build_executed
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : Seeded (Classes u v)
      (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh
      ∃ p, CofinalOversampleProductionObservedCm.failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA tailMain tailScan1 tailScan2 : List Bool)
    (hcomp : let cg := Link1AcceptedClosure.production_character_grh grh
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))
        CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (.complete hA, afterA))
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {mRec mPrep mWide mScan1 mMir mInst mNar mScan2 : Store Tape Cell}
    {cFirst cGrouped cPrelude cMain cWide : List Bool}
    {wFirst wGrouped wPrelude wMain wRec wPrep wWide wScan1 wMir wInst wScan2 : ℕ}
    (narrow : CofinalOddNarrowReachedClockCm.Reach)
    (hcutMain : afterA = (cFirst ++ cGrouped ++ cPrelude ++ cMain) ++ tailMain)
    (hcutScan1 : afterA = (cFirst ++ cGrouped ++ cPrelude ++ cMain ++ ([] ++ cWide)) ++ tailScan1)
    (hcutScan2 : afterA =
      (cFirst ++ cGrouped ++ cPrelude ++ cMain ++
        ([] ++ (cWide ++ (narrow.front ++ narrow.tail)))) ++ tailScan2)
    (hFirst : firstRest.Exec
      (overlay privateLink (firstStart (source privateRates k pos))
        (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
      outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec (overlay front (groupedStart (source privateRates k pos)) outFirst)
      outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec (overlay oldLink (preludeStart (source privateRates k pos)) outGrouped)
      outPrelude cPrelude wPrelude)
    (hMain : mainRest.Exec (overlay link (mainStart (source privateRates k pos)) outPrelude)
      outMain cMain wMain)
    (hCont : canContinue (peek (overlay CofinalWinningDriverCm.main
      (searchStart (source privateRates k pos)) outMain)) = true)
    (hRec : (receipt.subcall CofinalMainReceiptMountCm.block).Exec
      (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain) mRec wRec)
    (j f clock : List Cell) (lo hi M : ℕ) (rows : List (Record (u * v)))
    (fits : MainFactorPickCm.Fits lo hi M rows)
    (read : mRec CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) rows).reverse)
    (input : CofinalWideFirstMainFactorMountCm.compactProjection mRec =
      Compact.setup (Compact.bin (u * v)) j f clock [] [])
    (hBillMain : ∀ d : MainFactorPickCm.Proper (u * v),
      Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
        (Wave3GConcreteRunsFromLandingCm.privMaxLen
          (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
        (wFirst + wGrouped + wPrelude + wMain +
          ((wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 +
              (ScheduledPrivateDivisorReturnCm.price (u * v) j f clock .nil d.val + 2))) + 1 +
              ((1 + 2) + 1 + ((tape (MainFactorPickCm.saved (some d))).length + 2)))) + 2)) ≤
        CofinalScheduleBudgetSplitCm.publicBudget k (u * v))
    (hPrep : (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
      mRec mPrep [] wPrep)
    (hWide : wideRun.Exec mPrep mWide cWide wWide)
    (hScan1 : scan.Exec mWide mScan1 wScan1)
    (hFactorPub1 : found (peek mScan1) = true →
      ∃ d, BitXHeap.Safe (u * v) d ∧ ∀ i, mScan1 (.inl i) = Compact.output (u * v) (some d) i)
    (hBillScan1 :
      Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
        (Wave3GConcreteRunsFromLandingCm.privMaxLen
          (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
        (wFirst + wGrouped + wPrelude + wMain +
          ((wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 + 3)) + 1 +
              (((wPrep + 1 + ((wWide + 1 + wScan1) + 1 + (1 + 2))) + 2) + 1 +
                ((tape T.nil).length + 2)))) + 2)) ≤
        CofinalScheduleBudgetSplitCm.publicBudget k (u * v))
    (hMir : mirrorMain.Exec mScan1 mMir wMir)
    (hInst : install.Exec mMir mInst wInst)
    (narrowInput : narrow.input = mInst)
    (narrowDone : CofinalOddNarrowRunCm.returned mInst
      (CofinalOddNarrowReachedClockCm.done narrow) = mNar)
    (hScan2 : scan.Exec mNar mScan2 wScan2)
    (hFactorPub2 : found (peek mScan2) = true →
      ∃ d, BitXHeap.Safe (u * v) d ∧ ∀ i, mScan2 (.inl i) = Compact.output (u * v) (some d) i)
    (hBillScan2 :
      Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
        (Wave3GConcreteRunsFromLandingCm.privMaxLen
          (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
        (wFirst + wGrouped + wPrelude + wMain +
          ((wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 + 3)) + 1 +
              (((wPrep + 1 + ((wWide + 1 + wScan1) + 1 +
                ((((wMir + 1 + wInst) + 1 + CofinalOddNarrowReachedClockCm.work narrow) + 1 +
                  (wScan2 + 1 + (1 + 2))) + 2))) + 2) + 1 +
                ((tape T.nil).length + 2)))) + 2)) ≤
        CofinalScheduleBudgetSplitCm.publicBudget k (u * v)) :
    Stage23Executed (N := u * v) (source privateRates k pos) outPrelude :=
  have hNoMain : MainFactorPickCm.first rows = Option.none :=
    stage2_no_early_main_factor odd pos s x hfault hA afterA tailMain hcomp hcutMain
      hFirst hGrouped hPrelude hMain hCont hRec j f clock lo hi M rows fits read input hBillMain
  have hNoScan1 : found (peek mScan1) = false :=
    stage3_no_early_scan1_factor odd pos s x hfault hA afterA tailScan1 hcomp hcutScan1
      hFirst hGrouped hPrelude hMain hCont hRec lo hi M rows fits read hNoMain
      hPrep hWide hScan1 hFactorPub1 hBillScan1
  have hDemNar : (CofinalWideFirstMixedCm.installDemand.draw.seq CofinalOddNarrowRunCm.block).Exec
      mScan1 mNar (narrow.front ++ narrow.tail)
      ((wMir + 1 + wInst) + 1 + CofinalOddNarrowReachedClockCm.work narrow) := by
    have hDem : CofinalWideFirstMixedCm.installDemand.Exec mScan1 mInst (wMir + 1 + wInst) :=
      hMir.seq hInst
    obtain ⟨hNar, _⟩ := CofinalOddNarrowReachedClockCm.reached narrow
    rw [narrowInput, narrowDone] at hNar
    simpa only [List.nil_append] using hDem.draw.seq hNar
  have hNoScan2 : found (peek mScan2) = false :=
    stage3_no_early_scan2_factor odd pos s x hfault hA afterA tailScan2 hcomp hcutScan2
      hFirst hGrouped hPrelude hMain hCont hRec lo hi M rows fits read hNoMain
      hPrep hWide hScan1 hNoScan1 hDemNar hScan2 hFactorPub2 hBillScan2
  { outMain, mRec, mPrep, mWide, mScan1, mMir, mInst, mNar, mScan2,
    lo, hi, M, rows, cMain, cWide, narrow,
    wMain, wRec, wPrep, wWide, wScan1, wMir, wInst, wScan2,
    hMain, hCont, hRec, fits, read, noMainFactor := hNoMain,
    hPrep, hWide, hScan1, scan1NotFound := hNoScan1,
    hMir, hInst, narrowInput, narrowDone, hScan2, scan2NotFound := hNoScan2 }

end Wave3GConcreteGoldenStages23Cm

#print axioms Wave3GConcreteGoldenStages23Cm.units_mono
#print axioms Wave3GConcreteGoldenStages23Cm.pfxWidePool_depth_le
#print axioms Wave3GConcreteGoldenStages23Cm.pfxAfterSetup_depth_le
#print axioms Wave3GConcreteGoldenStages23Cm.admitOnTail_cover
#print axioms Wave3GConcreteGoldenStages23Cm.goldenCascadeBad_room_eventual
#print axioms Wave3GConcreteGoldenStages23Cm.not_goldenCascadeBad_unpack
#print axioms Wave3GConcreteGoldenStages23Cm.goldenAuxBad_room_eventual
#print axioms Wave3GConcreteGoldenStages23Cm.stage2_no_early_main_factor
#print axioms Wave3GConcreteGoldenStages23Cm.stage3_no_early_scan1_factor
#print axioms Wave3GConcreteGoldenStages23Cm.stage3_no_early_scan2_factor
#print axioms Wave3GConcreteGoldenStages23Cm.golden_stages23_rates_fit_publicBudget
#print axioms Wave3GConcreteGoldenStages23Cm.golden_stage3_quota_and_no_miss
#print axioms Wave3GConcreteGoldenStages23Cm.golden_stage3_wideRun_from_billed
#print axioms Wave3GConcreteGoldenStages23Cm.golden_stages23_fibre_replay
#print axioms Wave3GConcreteGoldenStages23Cm.golden_stage23_build_executed
