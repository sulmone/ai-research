/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteOpeningWiringCm
public import Wave3GConcreteMainSetupBoundsCm
public import Wave3GConcreteAuxWideSetupBoundsCm
public import Wave3GStage1OpeningBridgeCm
public import Wave3GConcretePrivateSourceCm
public import CofinalSplitPrivateColumnPlanCm
public import WideEnumeratedCofinalPlanCm
public import WideEnumeratedSetupReceiptCm
public import WideSingletonArchiveCm
public import NarrowGroupedArchiveRateCm
public import RetimedMainNoiseResidentCm
public import CofinalMainSourcePortsCm
public import CofinalRetimedCoefficientLossCm
public import Batteries.Tactic.OpenPrivate
import all Wave3GConcreteOpeningWiringCm
public import WideSetupReplyBoundCm
import all WideSetupReplyBoundCm
public import SharedSlotTapeCm
import all SharedSlotTapeCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
import all GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
public import AuxiliaryFromPlanCm
import all AuxiliaryFromPlanCm
public import CofinalFreshAuxCm
import all CofinalFreshAuxCm
public import CofinalGroupedAuxCm
import all CofinalGroupedAuxCm
public import AddressPoolCm
import all AddressPoolCm
public import BitSeedSelection
import all BitSeedSelection
public import GroupedAuxSetupFromGeometryCm
import all GroupedAuxSetupFromGeometryCm
public import AcceptedFieldArchiveCm
import all AcceptedFieldArchiveCm
public import MainSettledFieldCm
import all MainSettledFieldCm
public import MainSettledReadCm
import all MainSettledReadCm
public import CompactSourcePlanCm
import all CompactSourcePlanCm
import all Wave3GConcreteAuxWideSetupBoundsCm
import all MainSettledAccessorCm
import all FreshSeedMountCm
import all CofinalMainSignedSchedulerCm
import all PrivateThenSetupCm
import all CofinalGroupedAndWideCm

public section

/-! Golden Witness Part 1 — Stage 1 Setup & Resident Feed Instantiation.

1. Eliminates the 1-slot Main `.factor` non-row corner via `mainOneSlotNonRow`,
   `eMainPoolStrict`, `setupBadStrict`, `setupBadStrict_room_eventual`, and
   `not_setupBadStrict_concrete_unpack` (unconditional, zero extra hypotheses).
2. Instantiates concrete Stage-1 executions (`firstRest`, `groupedRest`,
   `preludeRest` at `Rate (15 / 8)` and `CofinalMainResidentFeedCm.block` at
   `Rate 0` + `MainActualResidentDispatchCm.Bound`) on the production `source`
   and `privateOut` uniformly for every history `h : History` (so fibre members
   reuse identical Stage-1 coins and work), exposing all Main/GroupedAux/Wide
   archive, geometry, probe, saved-plan, and capped-ledger postconditions on
   `outPrelude h`. -/
noncomputable section
namespace Wave3GConcreteGoldenStage1Cm

open Filter Real IntegerInputScales BitTape BitXCode BitYCost BitYBackend
open BitTape.TreeIO (tape state width)
open FairStoppedSuffix FairStoppedSuffix.Reader
open FixedCofinalParametersCm (Parameters privateQuery)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open ScheduledNativeClockCm (gen)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitYSetup.Field (InitR Strong OutcomeR baseForm allBits)
open BitYProbeCount (Correct)
open BitYFamily (Resident)
open NativeProbeRejectionTable (Bad)
open KalaiCompositeRow (Classes classEquiv)
open CofinalIdealWinningFloorCm (Seeded Word readEvent read_mass suffix_mass)
open Wave3GPrivateTenCenteredVisit (raw)
open PrivateVirtualUniform (prob prob_prod prob_equiv indicator)
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off injection_off drawSub)
open Wave3GConcreteOpeningWiringCm (nMain MMain nGrp MGrp nWide MWide auxCount auxGroups
  probeFuel rMainPool rMainProbe rGroupedPool rGroupedProbe rWidePool rWideProbe
  tailMainProbe tailGroupedPool tailGroupedProbe tailWidePool tailWideProbe
  pfxScreens pfxOfTail badMainProbe badGroupedProbe badWideProbe
  eMainProbe eGroupedPool eGroupedProbe eWidePool eWideProbe
  setupBad setupCoinsCap SetupScales setup_scales_eventual
  MainStageOpened GroupedPoolOpened GroupedProbeOpened WideStageOpened SetupOpened
  groupedAcceptedFields wideAcceptedField)
open private postMain_subStage_bound rMainPool_depth_le rGroupedPool_depth_le
  rWidePool_depth_le rMainProbe_depth_le rGroupedProbe_depth_le
  rWideProbe_depth_le from Wave3GConcreteOpeningWiringCm
open private options_width table_width from WideSetupReplyBoundCm
open private drawBody finishBody from SharedSlotTapeCm
open PrivateThenSetupCm (privateLink setupLink)
open GroupedAuxAfterMainCm (front aux)
open private stopped from GroupedAuxAfterMainCm
open CofinalGroupedAndWideCm (oldLink wide)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart privateStart firstRest groupedRest preludeRest)
open AuxiliaryFromPlanCm (empty)
open private evalLink copy stamp clean geometry bands probe from AuxiliaryFromPlanCm
open private decode numbers from CofinalFreshAuxCm
open private pre count run emptyCounts emptyScratch from CofinalGroupedAuxCm
open private flag stop from AddressPoolCm
open private mainTime_eq from BitSeedSelection
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 178000

/-! ### Part 1: Strict 1-slot Main Non-Row Loss & `setupBadStrict` -/

/-- Non-row indicator on `Outcome N (Accepted n)`: `0` on `.row _`, `1` on `.failed` or `.factor`. -/
@[expose] def nonRow {N n : ℕ} : Outcome N (Accepted n) → ℝ
  | .row _ => 0
  | _ => 1

/-- Boolean non-row flag on `Outcome N (Accepted n)`: `false` iff `.row _`. -/
@[expose] def nonRowFlag {N n : ℕ} : Outcome N (Accepted n) → Bool
  | .row _ => false
  | _ => true

/-- At a reached unit address `(Q, r)`, the probability that the single retimed Main
coefficient slot returns ANY non-row outcome (either `.failed` or `.factor d safe`)
is at most `3 * exp (-(K * H N))`. -/
theorem at_address_nonRow {Bmain : ℚ} (positive : (0 : ℝ) < Bmain) (K : ℝ) (gain : 0 < K) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
      ∀ {n M Q r : ℕ}, n + 2 ≤ N.size → 4 ≤ M →
      Q ∈ FifthIncoming.fieldPrimes M → r ∈ FifthIncoming.offsets M →
      IsUnit (Q : ZMod N) →
        (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma N Bmain) N n Q r).mean
          nonRow ≤ 3 * Real.exp (-(K * H N)) := by
  filter_upwards [Wave3GMainTerminalGuard.rejection K 0 gain le_rfl
    (fun N => Wave3GPrivateTenMainInputs.sigma N Bmain) (Wave3GResidentMainPoint.noise_above positive),
    Wave3GResidentMainPoint.noise_above positive, InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    AuxiliaryActualRootLaw.wide K gain] with N guard wider large largeExponent
  intro nz odd rough n M Q r degree height hQ hr unit
  let seed := BitOrderedBaseSeed.seed N n M odd height
  let σ := Wave3GPrivateTenMainInputs.sigma N Bmain
  let sp : 0 < σ := Wave3GPrivateTenMainInputs.sigma_pos Bmain large
  let jp : 0 < N.size := (by decide : 0 < 64).trans_le large
  let g := PhysicalAuxiliaryCountLaw.emptySystem (n + 2)
  let P := OriginalFiniteCoefficientLaw.vectors σ N.size sp jp (n + 2)
  let S := PhysicalFiniteSampler.accepts id g.event
  let A := PhysicalAcceptedMoments.accept (N := N) Q r (seed.base.form Q r)
  have form : seed.base.form Q r = baseForm N n Q r := rfl
  have idx : Real.log (g.index : ℝ) ≤ (0 : ℝ) * H N := by
    have index : g.index = 1 := by simp [g, CompatibleFiniteRoots.System.index]
    rw [index, Nat.cast_one, Real.log_one, zero_mul]
  have conditional : 1 - (PhysicalAcceptedMoments.rootLaw g σ N.size sp jp).prob A ≤
      Real.exp (-(K * H N)) :=
    guard odd rough degree seed.base hQ hr unit g (fun i => Fin.elim0 i) idx wider jp
  have remove := NativeEmptyCrtGuard.removeCondition P S A
  change 1 - P.prob A ≤ (1 - P.prob S) + (1 - (PhysicalAcceptedMoments.rootLaw g σ N.size sp jp).prob A) at remove
  have mass : P.prob S = FifthOwnFieldCount.finiteMean σ N.size (n + 2) (fun _ => 1) := by
    dsimp only [P, S, g]
    rw [PhysicalAuxiliaryCountLaw.emptyEvent, PhysicalMarkedGuardMeasure.mass]
    simp only [OriginalSignedRootTape.finiteMass, Set.indicator_univ, FifthOwnFieldCount.finiteMean]
  have exhaust := FifthOwnFieldCount.exhaustionBound σ N.size (n + 2) large sp degree
  have sizeOne : (1 : ℝ) ≤ N.size := Nat.one_le_cast.mpr ((by decide : 1 ≤ 64).trans large)
  have sq : Real.sqrt (N.size : ℝ) ≤ (N.size : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, le_self_pow₀ sizeOne (by decide : (2 : ℕ) ≠ 0)⟩
  have tail : Real.exp (-((N.size : ℝ) ^ 10)) ≤ Real.exp (-(K * H N)) :=
    Real.exp_le_exp.mpr (neg_le_neg (largeExponent.trans
      (sq.trans (le_self_pow₀ sizeOne (by decide : (10 : ℕ) ≠ 0)))))
  have small : 1 - P.prob S ≤ 2 * Real.exp (-(K * H N)) := by
    rw [mass]
    exact exhaust.trans (mul_le_mul_of_nonneg_left tail (by norm_num))
  have native : (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma N Bmain) N n Q r).mean
      nonRow = P.mean (fun xs => nonRow (SharedRootDrawCm.result (N := N) (baseForm N n) Q r xs)) :=
    RetimedMainNoiseSlotCm.reader_mean σ N n Q r sp jp nonRow
  have bounded : P.mean (fun xs => nonRow (SharedRootDrawCm.result (N := N) (baseForm N n) Q r xs)) ≤
      P.prob (fun xs => ¬ A xs) := by
    unfold FiniteExpectation.Law.prob
    apply P.mono
    intro xs _
    by_cases accepted : A xs
    · have got := accepted
      change PhysicalFieldSetup.run (N := N) Q r (seed.base.form Q r) xs =
        .row (MainParentChildIncidences.tapeForm Q r (seed.base.form Q r) xs) at got
      rw [form] at got
      have zero : nonRow (SharedRootDrawCm.result (N := N) (baseForm N n) Q r xs) = 0 := by
        simp [SharedRootDrawCm.result, RoughInitializedSetupPacket.finish, got, nonRow]
      rw [zero, ite_eq_right (fun no : ¬ A xs => no accepted)]
    · rw [ite_eq_left accepted]
      cases SharedRootDrawCm.result (N := N) (baseForm N n) Q r xs <;>
        simp [nonRow]
  have complement := AcceptedCountTransfer.complement P A
  rw [native]
  apply bounded.trans
  linarith only [remove, small, conditional, complement]

/-- Strict one-slot Main pool reader: returns `false` iff the address reader returns
`.row (Q, r)` AND the retimed Main coefficient slot returns `.row leaf`, else `true`. -/
@[expose] def mainOneSlotNonRow (N n : ℕ) [NeZero N] (Bmain : ℚ) : Reader Bool :=
  (FreshAddressTapeCm.reader N (Wave3GPrivateTenMainInputs.fieldHeight N)).bind (fun out =>
    match out with
    | .row (Q, r) =>
      (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma N Bmain) N n Q r).bind
        (fun o => .done (nonRowFlag o))
    | _ => .done true)

private theorem depth_bind_mono {A B C : Type*} (r : Reader A)
    (f : A → Reader B) (g : A → Reader C)
    (h : ∀ a, (f a).depth ≤ (g a).depth) :
    (r.bind f).depth ≤ (r.bind g).depth := by
  induction r with
  | done a => exact h a
  | draw l r ihl ihr =>
    simp only [Reader.bind, Reader.depth]
    omega

theorem mainOneSlotNonRow_depth_le_field (N n : ℕ) [NeZero N] (Bmain : ℚ) :
    (mainOneSlotNonRow N n Bmain).depth ≤
      (CofinalMainPoolAdmissionCm.field N n 1 Bmain).depth := by
  unfold mainOneSlotNonRow CofinalMainPoolAdmissionCm.field CofinalMainPoolLawCm.selectReader
  apply depth_bind_mono
  intro out
  cases out with
  | failed => simp [Reader.depth]
  | factor _ _ => simp [Reader.depth]
  | row address =>
    obtain ⟨Q, r⟩ := address
    simp only [FreshAuxPaidPoolCm.pool, Reader.bind,
      Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
    exact le_rfl

/-- The mean of `mainOneSlotNonRow` is at most `5 * exp (- H N)`. -/
theorem mainOneSlotNonRow_mean (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) {Bmain : ℚ} (positive : (0 : ℝ) < Bmain) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
      ∀ (n : ℕ), n + 2 ≤ N.size →
        (mainOneSlotNonRow N n Bmain).mean (fun b => indicator (b = true)) ≤
          5 * Real.exp (- H N) := by
  let cg : CharacterAbel.GRH := Link1AcceptedClosure.production_character_grh grh
  have prime := NativeLiteralPrimeTest.correct rh cg
  filter_upwards [CofinalRetimedFieldMissCm.finite_main rh cg 1,
    at_address_nonRow positive 1 zero_lt_one,
    (AuxiliaryFieldGeometry.heightTop Wave3GPrivateTenMainInputs.δ
      (by norm_num [Wave3GPrivateTenMainInputs.δ, TenScreenSchedule.delta_10])).eventually_ge_atTop 4,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N miss coeff height large
  intro nz odd rough n dim
  obtain ⟨env, envBound⟩ := miss
  let A := FreshAddressTapeCm.reader N (Wave3GPrivateTenMainInputs.fieldHeight N)
  let S := fun (Q r : ℕ) =>
    RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma N Bmain) N n Q r
  let f : Outcome N (ℕ × ℕ) → ℝ := fun out =>
    match out with
    | .row (Q, r) => (S Q r).mean nonRow
    | _ => 1
  let g : Outcome N (ℕ × ℕ) → ℝ := fun out =>
    Wave3GConcreteMainOneSlotLossCm.addrFail out + 3 * Real.exp (- H N)
  have step : (mainOneSlotNonRow N n Bmain).mean (fun b => indicator (b = true)) = A.mean f := by
    unfold mainOneSlotNonRow
    rw [Reader.mean_bind]
    apply congrArg A.mean
    funext out
    cases out with
    | failed => simp [Reader.mean, f, indicator]
    | factor _ _ => simp [Reader.mean, f, indicator]
    | row address =>
      obtain ⟨Q, r⟩ := address
      rw [Reader.mean_bind]
      simp only [Reader.mean, f]
      congr 1
      funext o
      cases o <;> simp [indicator, nonRow, nonRowFlag]
  have mono : A.mean f ≤ A.mean g := by
    apply RoughFieldProbeComposition.mean_mono_reached
    intro out found
    cases out with
    | failed =>
      simp only [f, g, Wave3GConcreteMainOneSlotLossCm.addrFail]
      have h0 : (0 : ℝ) ≤ 3 * Real.exp (- H N) := by positivity
      linarith
    | factor _ _ =>
      simp only [f, g, Wave3GConcreteMainOneSlotLossCm.addrFail]
      have h0 : (0 : ℝ) ≤ 3 * Real.exp (- H N) := by positivity
      linarith
    | row address =>
      obtain ⟨Q, r⟩ := address
      simp only [f, g, Wave3GConcreteMainOneSlotLossCm.addrFail, zero_add]
      obtain ⟨bits, tail, seen⟩ := found
      obtain ⟨hQ, hr, unit⟩ := CofinalMainPoolAdmissionCm.address prime seen
      have paid := coeff odd rough dim height hQ hr unit
      simpa only [one_mul] using paid
  have split : A.mean g = A.mean Wave3GConcreteMainOneSlotLossCm.addrFail + 3 * Real.exp (- H N) := by
    have hg : g = fun out => Wave3GConcreteMainOneSlotLossCm.addrFail out +
        (fun _ : Outcome N (ℕ × ℕ) => 3 * Real.exp (- H N)) out := rfl
    rw [hg, Reader.mean_add, Reader.mean_const]
  have addrBound : A.mean Wave3GConcreteMainOneSlotLossCm.addrFail ≤ 2 * Real.exp (- H N) := by
    let R0 := CofinalRetimedFieldLawCm.reader N (Wave3GPrivateTenMainInputs.fieldHeight N) n
      (RetimedMainExactSetupCm.sigma N Bmain)
    have eq : A.mean Wave3GConcreteMainOneSlotLossCm.addrFail =
        R0.mean (fun a => indicator (a = none)) := by
      unfold R0 CofinalRetimedFieldLawCm.reader
      rw [Reader.mean_bind]
      apply congrArg A.mean
      funext out
      cases out with
      | failed => simp [Reader.mean, Wave3GConcreteMainOneSlotLossCm.addrFail, indicator]
      | factor _ _ => simp [Reader.mean, Wave3GConcreteMainOneSlotLossCm.addrFail, indicator]
      | row address =>
        obtain ⟨Q, r⟩ := address
        rw [Reader.mean_bind]
        have hfun : (fun xs : SharedRootDrawCm.Coefficients =>
            (Reader.done (some ((Q, r), xs) : Option CofinalRetimedFieldLawCm.Raw)).mean
              (fun a => indicator (a = none))) = fun _ => (0 : ℝ) := by
          funext xs
          simp [Reader.mean, indicator]
        rw [hfun, Reader.mean_const]
        rfl
    have read := read_mass R0 (fun a => a = none) R0.depth le_rfl
    have bound := envBound n R0.depth Bmain large le_rfl
    rw [one_mul] at bound
    rw [eq, ← read]
    exact bound
  linarith only [step, mono, split, addrBound]

private theorem reader_mean_le_const {A : Type*} (r : Reader A) (pay : A → ℝ) (bound : ℝ)
    (point : ∀ a, pay a ≤ bound) : r.mean pay ≤ bound := by
  induction r with
  | done a => exact point a
  | draw l r hl hr =>
    change (l.mean pay + r.mean pay) / 2 ≤ bound
    linarith only [hl, hr]

/-- Strict Main pool non-row fault event on `Seeded`. -/
@[expose] def eMainPoolStrict (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (Bpriv ζpriv Bcol : ℚ) (before fresh : ℕ)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)) : Prop :=
  ∃ res tail,
    (CofinalIdealPrivatePrefixCm.screens rh cg (classEquiv.symm x.1)
      (fun i => classEquiv.symm (x.2.1 i))
      CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (res, tail) ∧
    readEvent
      (mainOneSlotNonRow (u * v) (Wave3GPrivateTenMainInputs.degree (u * v) - 2) Bcol)
      (fun b => b = true) (tail.take fresh)

/-- The weaker `eMainPool` implies `eMainPoolStrict`. -/
theorem eMainPool_imp_strict (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (Bpriv ζpriv Bcol : ℚ) (before fresh : ℕ)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh))
    (h : Wave3GConcreteSetupPhaseClosedCm.eMainPool rh cg Bpriv ζpriv Bcol before fresh x) :
    eMainPoolStrict rh cg Bpriv ζpriv Bcol before fresh x := by
  obtain ⟨res, tail, hscr, b, rem, hread, hb⟩ := h
  subst hb
  refine ⟨res, tail, hscr, true, rem, ?_, rfl⟩
  unfold Wave3GConcreteMainOneSlotLossCm.mainOneSlotFailed at hread
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hread
  obtain ⟨out, mid, haddr, hrest⟩ := hread
  unfold mainOneSlotNonRow
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨out, mid, haddr, ?_⟩
  cases out with
  | failed => exact hrest
  | factor _ _ => exact hrest
  | row address =>
    obtain ⟨Q, r⟩ := address
    dsimp only at hrest ⊢
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hrest ⊢
    obtain ⟨o, rem', hslot, hdone⟩ := hrest
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hdone
    obtain ⟨hflag, rfl⟩ := hdone
    refine ⟨o, rem', hslot, ?_⟩
    cases o with
    | failed => rfl
    | factor _ _ => cases hflag
    | row _ => cases hflag

/-- Relative probability bound `≤ (1 / 50) * prob admit` for `eMainPoolStrict`. -/
theorem eMainPoolStrict_bound (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) {Bcol Bpriv ζpriv : ℚ}
    (hBcolPos : (0 : ℝ) < Bcol) (hzSmall : (ζpriv : ℝ) ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in atTop, ∀ (odd : Odd N) (rough : MainPrivateGenusLimit.Rough N)
      (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)],
      u * v = N → ∀ (before fresh : ℕ),
      (Wave3GPrivateTenMainInputs.degree (u * v) - 2) + 2 ≤ (u * v).size →
      ∀ (admit : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh) → Prop),
      let cg := Link1AcceptedClosure.production_character_grh grh
      (∀ (seed : KalaiClassLaw.Reduced (u * v))
        (draws : Fin (raw (u * v) Bpriv ζpriv) → KalaiClassLaw.Reduced (u * v)),
        (CofinalIdealPrivatePrefixCm.screens rh cg seed draws
          CofinalPrivateHistoryPlanCm.empty).depth ≤ before) →
      (CofinalMainPoolAdmissionCm.field (u * v)
        (Wave3GPrivateTenMainInputs.degree (u * v) - 2) 1 Bcol).depth ≤ fresh →
      (1 / 4 : ℝ) * Real.exp (-((ζpriv : ℝ) / 32) * H (u * v)) ≤ prob admit →
      prob (fun x => admit x ∧ eMainPoolStrict rh cg Bpriv ζpriv Bcol before fresh x) ≤
        (1 / 50 : ℝ) * prob admit := by
  let cg : CharacterAbel.GRH := Link1AcceptedClosure.production_character_grh grh
  filter_upwards [mainOneSlotNonRow_mean rh grh hBcolPos,
    CofinalRelativeLossCm.restricted 5 (1 / 50) (1 / 4) ((ζpriv : ℝ) / 32) 1
      (by norm_num) (by norm_num) (by
        have h : (ζpriv : ℝ) / 32 ≤ (1 / 4000 : ℝ) / 32 :=
          div_le_div_of_nonneg_right hzSmall (by norm_num)
        have h2 : (1 / 4000 : ℝ) / 32 = 1 / 128000 := by norm_num
        linarith only [h, h2])]
    with N meanBound relBound
  intro odd rough u v _ _ _ hN before fresh dim admit _cg prefixFits fieldFits floor
  subst hN
  let n := Wave3GPrivateTenMainInputs.degree (u * v) - 2
  have slotFits : (mainOneSlotNonRow (u * v) n Bcol).depth ≤ fresh :=
    (mainOneSlotNonRow_depth_le_field (u * v) n Bcol).trans fieldFits
  have absolute : prob (fun x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh) =>
      eMainPoolStrict rh cg Bpriv ζpriv Bcol before fresh x) ≤
      5 * Real.exp (-1 * H (u * v)) := by
    let e := (Equiv.prodAssoc (Classes u v) (Fin (raw (u * v) Bpriv ζpriv) → Classes u v)
      (Word (before + fresh))).symm
    have reassoc := prob_equiv e (fun x : (Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v)) ×
        Word (before + fresh) =>
      ∃ res tail,
        (CofinalIdealPrivatePrefixCm.screens rh cg
          (classEquiv.symm x.1.1)
          (fun i => classEquiv.symm (x.1.2 i))
          CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2) = some (res, tail) ∧
        readEvent (mainOneSlotNonRow (u * v) n Bcol) (fun b => b = true) (tail.take fresh))
    change prob (fun x => eMainPoolStrict rh cg Bpriv ζpriv Bcol before fresh x) = _ at reassoc
    rw [reassoc, prob_prod (fun (y : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v))
        (w : Word (before + fresh)) =>
      ∃ res tail,
        (CofinalIdealPrivatePrefixCm.screens rh cg
          (classEquiv.symm y.1)
          (fun i => classEquiv.symm (y.2 i))
          CofinalPrivateHistoryPlanCm.empty).read (List.ofFn w) = some (res, tail) ∧
        readEvent (mainOneSlotNonRow (u * v) n Bcol) (fun b => b = true) (tail.take fresh))]
    have fibre (y : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v)) :
        prob (fun w : Word (before + fresh) =>
          ∃ res tail,
            (CofinalIdealPrivatePrefixCm.screens rh cg
              (classEquiv.symm y.1)
              (fun i => classEquiv.symm (y.2 i))
              CofinalPrivateHistoryPlanCm.empty).read (List.ofFn w) = some (res, tail) ∧
            readEvent (mainOneSlotNonRow (u * v) n Bcol) (fun b => b = true) (tail.take fresh)) ≤
          5 * Real.exp (- H (u * v)) := by
      rw [suffix_mass _ _ before fresh (prefixFits _ _)]
      have point : prob (fun w : Word fresh =>
          readEvent (mainOneSlotNonRow (u * v) n Bcol) (fun b => b = true) (List.ofFn w)) ≤
          5 * Real.exp (- H (u * v)) := by
        rw [read_mass _ _ fresh slotFits]
        exact meanBound odd rough n dim
      exact reader_mean_le_const _ _ _ (fun _ => point)
    calc
      _ ≤ (∑ _ : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v),
            5 * Real.exp (- H (u * v))) /
          (Fintype.card (Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v)) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => fibre y)) (Nat.cast_nonneg _)
      _ = 5 * Real.exp (- H (u * v)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card _ : ℝ)]
        exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      _ = 5 * Real.exp (-1 * H (u * v)) := by simp only [neg_one_mul]
  exact relBound _ admit _ floor absolute

/-- Strict six-part concrete setup fault predicate (replaces `eMainPool` with `eMainPoolStrict`,
so a 1-slot Main `.factor` outcome is charged inside the setup fault budget). -/
@[expose] def setupBadStrict (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (Bpriv ζpriv : ℚ) (before fresh : ℕ)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)) : Prop :=
  Wave3GConcreteSetupPhaseClosedCm.setupFaultOf
    (eMainPoolStrict rh (Link1AcceptedClosure.production_character_grh grh)
      Bpriv ζpriv (B column) before fresh)
    (eMainProbe rh grh column Bpriv ζpriv before fresh)
    (eGroupedPool rh grh column Bpriv ζpriv before fresh)
    (eGroupedProbe rh grh column Bpriv ζpriv before fresh)
    (eWidePool rh grh column Bpriv ζpriv before fresh)
    (eWideProbe rh grh column Bpriv ζpriv before fresh)
    x

theorem setupBad_imp_strict (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (Bpriv ζpriv : ℚ) (before fresh : ℕ)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh))
    (h : setupBad rh grh column Bpriv ζpriv before fresh x) :
    setupBadStrict rh grh column Bpriv ζpriv before fresh x := by
  rcases h with h1 | h2 | h3 | h4 | h5 | h6
  · exact Or.inl (eMainPool_imp_strict rh _ Bpriv ζpriv (B column) before fresh x h1)
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))

/-- Strict combined eventual six-stage bound. -/
theorem setup_combined_strict_eventual (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) {Bcol Bpriv ζpriv : ℚ}
    (hBcolPos : (0 : ℝ) < Bcol) (hzSmall : (ζpriv : ℝ) ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in atTop, ∀ (odd : Odd N) (rough : MainPrivateGenusLimit.Rough N)
      (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)],
      u * v = N → ∀ (before fresh : ℕ),
      (Wave3GPrivateTenMainInputs.degree (u * v) - 2) + 2 ≤ (u * v).size →
      ∀ (admit e2 e3 e4 e5 e6 :
        Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh) → Prop),
      let cg := Link1AcceptedClosure.production_character_grh grh
      (∀ (seed : KalaiClassLaw.Reduced (u * v))
        (draws : Fin (raw (u * v) Bpriv ζpriv) → KalaiClassLaw.Reduced (u * v)),
        (CofinalIdealPrivatePrefixCm.screens rh cg seed draws
          CofinalPrivateHistoryPlanCm.empty).depth ≤ before) →
      (CofinalMainPoolAdmissionCm.field (u * v)
        (Wave3GPrivateTenMainInputs.degree (u * v) - 2) 1 Bcol).depth ≤ fresh →
      (1 / 4 : ℝ) * Real.exp (-((ζpriv : ℝ) / 32) * H (u * v)) ≤ prob admit →
      (∀ x, admit x →
        Wave3GConcreteSetupPhaseClosedCm.setupFaultOf
          (eMainPoolStrict rh cg Bpriv ζpriv Bcol before fresh) e2 e3 e4 e5 e6 x →
        eMainPoolStrict rh cg Bpriv ζpriv Bcol before fresh x ∨
          e2 x ∨ e3 x ∨ e4 x ∨ e5 x ∨ e6 x) →
      prob (fun x => admit x ∧ e2 x) ≤ (1 / 64 : ℝ) * prob admit →
      prob (fun x => admit x ∧ e3 x) ≤ (1 / 100 : ℝ) * prob admit →
      prob (fun x => admit x ∧ e4 x) ≤ (1 / 64 : ℝ) * prob admit →
      prob (fun x => admit x ∧ e5 x) ≤ (1 / 100 : ℝ) * prob admit →
      prob (fun x => admit x ∧ e6 x) ≤ (1 / 64 : ℝ) * prob admit →
      prob (fun x => admit x ∧
        Wave3GConcreteSetupPhaseClosedCm.setupFaultOf
          (eMainPoolStrict rh cg Bpriv ζpriv Bcol before fresh) e2 e3 e4 e5 e6 x) ≤
        Wave3GConstantBatch.phasePrice .setup * prob admit := by
  filter_upwards [eMainPoolStrict_bound rh grh hBcolPos hzSmall] with N hN
  intro odd rough u v _ _ _ hNuv before fresh dim admit e2 e3 e4 e5 e6
    _cg prefixFits fieldFits floor hCover h2 h3 h4 h5 h6
  subst hNuv
  have h1 := hN odd rough u v rfl before fresh dim admit prefixFits fieldFits floor
  exact Wave3GConcreteSetupReadersCm.setup_six_part_bound_assembled
    admit (Wave3GConcreteSetupPhaseClosedCm.setupFaultOf
      (eMainPoolStrict rh (Link1AcceptedClosure.production_character_grh grh)
        Bpriv ζpriv Bcol before fresh) e2 e3 e4 e5 e6)
    (eMainPoolStrict rh (Link1AcceptedClosure.production_character_grh grh)
      Bpriv ζpriv Bcol before fresh) e2 e3 e4 e5 e6
    hCover h1 h2 h3 h4 h5 h6

/-- Eventual strict probability bound `prob (admit ∧ setupBadStrict) ≤ phasePrice .setup * prob admit`
for `ConcreteSetup` in a `Room`. -/
theorem setupBadStrict_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k)
    (haux : (value column.auxiliaryCount : ℝ) ≤ 13 / 100) :
    ∀ᶠ N : ℕ in atTop, BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
        ∀ (odd : Odd (u * v)) (pos : 0 < u * v),
          ∀ (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates
              margin k odd pos),
            let cg := Link1AcceptedClosure.production_character_grh grh
            letI : NeZero (u * v) := ⟨pos.ne'⟩
            let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
              (B privateRates) (ζ privateRates)
              s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
            prob (fun x => admit x ∧
                setupBadStrict rh grh column (B privateRates) (ζ privateRates)
                  s.toAdmitted.before s.toAdmitted.fresh x) ≤
              Wave3GConstantBatch.phasePrice .setup * prob admit := by
  obtain ⟨hlow, _, _, _, _⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp
      colEq privateSlack marginBase
  have hBcolPos : (0 : ℝ) < B column := lt_of_lt_of_le (by norm_num) hlow
  have hzSmall' : (ζ privateRates : ℝ) ≤ 1 / 4000 := by
    change (value privateRates.slack : ℝ) ≤ 1 / 4000
    rw [privateSlack]
    exact zSmall
  filter_upwards [
    setup_combined_strict_eventual rh grh
      (Bcol := B column) (Bpriv := B privateRates) (ζpriv := ζ privateRates)
      hBcolPos hzSmall',
    setup_scales_eventual rh grh room column privateRates z k zp colEq privateSlack
      marginBase hclock haux]
    with N hComb hSc
  intro _valid oddN roughN u v _ _ hNuv odd pos s
  subst hNuv
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  let cg := Link1AcceptedClosure.production_character_grh grh
  let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
    (B privateRates) (ζ privateRates)
    s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
  have hscreensFits : ∀ (seed : KalaiClassLaw.Reduced (u * v))
      (draws : Fin (raw (u * v) (B privateRates) (ζ privateRates)) →
        KalaiClassLaw.Reduced (u * v)),
      (CofinalIdealPrivatePrefixCm.screens rh cg seed draws
        CofinalPrivateHistoryPlanCm.empty).depth ≤ s.toAdmitted.before := by
    intro seed draws
    rw [s.before_eq]
    exact (CofinalProductionWordDepthCm.prefixes rh cg seed draws).1
  have hscreensY : ∀ y : Classes u v ×
      (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v),
      (pfxScreens rh grh y).depth ≤ s.toAdmitted.before :=
    fun y => hscreensFits _ _
  have hfieldFits : (rMainPool (u * v) (B column)).depth ≤ s.toAdmitted.fresh := by
    rw [s.fresh_eq]
    exact le_max_right _ _
  have hpubFits : CofinalScheduleBudgetSplitCm.publicBudget k (u * v) ≤ s.toAdmitted.fresh := by
    rw [s.fresh_eq]
    exact le_max_left _ _
  have hcapFresh : setupCoinsCap (auxCount column (u * v)) (u * v) ≤ s.toAdmitted.fresh :=
    hSc.hbudgetFits.trans hpubFits
  have hdMainPool : (rMainPool (u * v) (B column)).depth ≤ 20 * (u * v).size ^ 37 :=
    rMainPool_depth_le (u * v) (B column) pos hSc.h64 (by have := hSc.hdeg2Main; omega) hSc.hradMain
  have hdGrpPool : (rGroupedPool column (u * v)).depth ≤
      160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1) :=
    rGroupedPool_depth_le column (u * v) pos hSc.h64 (by have := hSc.hdeg2Grp; omega) hSc.hradAux
  have hdWidePool : (rWidePool (B column) (u * v)).depth ≤ 20 * (u * v).size ^ 37 :=
    rWidePool_depth_le (B column) (u * v) pos hSc.h64 (by have := hSc.hdeg2Wide; omega) hSc.hradAux
  let seed := CofinalMainChildSampleAgreementCm.nativeSeed (u * v) (nMain (u * v)) odd s.hfit4
  let decode := CofinalMainTotalSampleSettingCm.recover (k := k) rh cg s.hgood .nil .nil
  let excl := CofinalMainUnionMaskPriceCm.together
    (CofinalMainSourceCountMasksCm.address (B column))
    (CofinalMainUnionMaskPriceCm.together
      (CofinalMainSourceCountMasksCm.countTail (B column) seed.base)
      (CofinalMainActualSelectedMaskCm.erase (B column) (nMain (u * v))
        Wave3GOversampleCleanAdmissionCm.threshold decode))
  have hmask : s.toAdmitted.mask = CofinalMainPoolAdmissionCm.onWord
      (N := u * v) (n := nMain (u * v)) (fields := 1) (B column) excl :=
    s.mask_eq
  have ht2 : ∀ p, (tailMainProbe p).depth ≤ 0 := fun _ => le_rfl
  have ht3 : ∀ p, (tailGroupedPool (u * v) p).depth ≤ probeFuel (u * v) :=
    fun p => rMainProbe_depth_le (u * v) p.2
  have ht4 : ∀ p, (tailGroupedProbe column (u * v) p).depth ≤
      probeFuel (u * v) + 160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1) := by
    intro p
    unfold tailGroupedProbe
    refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind _ _
      (160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1)) ?_).trans ?_
    · intro _
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact hdGrpPool
    · exact Nat.add_le_add_right (rMainProbe_depth_le (u * v) p.2) _
  have ht5 : ∀ p, (tailWidePool column (u * v) p).depth ≤
      probeFuel (u * v) + 160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1) +
        probeFuel (u * v) := by
    intro p
    unfold tailWidePool
    refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind _ _ (probeFuel (u * v)) ?_).trans ?_
    · intro c4
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact rGroupedProbe_depth_le (u * v) c4.2
    · exact Nat.add_le_add_right (ht4 p) _
  have ht6 : ∀ p, (tailWideProbe column (u * v) p).depth ≤
      probeFuel (u * v) + 160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1) +
        probeFuel (u * v) + 20 * (u * v).size ^ 37 := by
    intro p
    unfold tailWideProbe
    refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind _ _ (20 * (u * v).size ^ 37) ?_).trans ?_
    · intro _
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact hdWidePool
    · exact Nat.add_le_add_right (ht5 p) _
  have hBound2 : prob (fun x => admit x ∧
      eMainProbe rh grh column (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh x) ≤ (1 / 64 : ℝ) * prob admit := by
    refine postMain_subStage_bound rh grh (B column) (B privateRates) (ζ privateRates)
      s.toAdmitted.before s.toAdmitted.fresh excl s.toAdmitted.mask hmask
      tailMainProbe (fun a => rMainProbe (u * v) a.1.2)
      (fun a w => badMainProbe rh grh (u * v) a.1.2 w)
      (1 / 64) (by norm_num) 0 (probeFuel (u * v))
      hscreensY hfieldFits ht2 (fun a => rMainProbe_depth_le (u * v) a.1.2)
      (by unfold setupCoinsCap at hcapFresh; omega) ?_
    intro a
    cases hout : a.1.2 with
    | none => simp [rMainProbe, badMainProbe, Reader.mean, indicator]
    | some rawAcc =>
      let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
      by_cases hex : ∃ (hodd : Odd (u * v)) (hM4 : 4 ≤ MMain (u * v))
          (hQ : rawAcc.1.1 ∈ FifthIncoming.fieldPrimes (MMain (u * v)))
          (hr : rawAcc.1.2 ∈ FifthIncoming.offsets (MMain (u * v))),
          ∀ i t, (((fun _ : FieldSlot 0 =>
            Wave3GConcreteProbeManySlotsCm.proposalOfDraw (n := nMain (u * v)) hodd hM4 hQ hr
              rawAcc.2) i).form t).natAbs ≤ u * v
      · obtain ⟨hodd', hM4', hQ', hr', hcoeff⟩ := hex
        let P : FieldSlot 0 → Proposal (u * v) (nMain (u * v)) :=
          fun _ => Wave3GConcreteProbeManySlotsCm.proposalOfDraw hodd' hM4' hQ' hr' rawAcc.2
        have hmeanEq : ((rMainProbe (u * v) (some rawAcc)).mean
            (fun w => indicator (badMainProbe rh grh (u * v) (some rawAcc) w))) =
            ((Wave3GAuxOneSlotAndProbeCm.exactBits (probeFuel (u * v))).bind fun word =>
              .done (readEvent (FreshProbeTapeCm.reader P ok)
                (Bad (LateUniformProbeFamily.Good P)) word)).mean indicator := by
          simp only [rMainProbe, Reader.mean_bind, Reader.mean]
          congr 1; funext word; congr 1; apply propext
          simp only [badMainProbe]
          exact ⟨fun ⟨_, _, _, _, _, hr⟩ => hr, fun hr => ⟨hodd', hM4', hQ', hr', hcoeff, hr⟩⟩
        rw [hmeanEq, Wave3GConcreteOpeningWiringCm.exactBits_readEvent_mean _ _ _ (hSc.hMainDepth P hcoeff)]
        exact hSc.hProbe64 P (Nat.zero_le _) (fun _ => hSc.hdeg2Main) (fun _ => hSc.hoddMain) hcoeff
      · simp only [rMainProbe, Reader.mean_bind]
        have hzero : (fun word : List Bool =>
            (Reader.done (some word)).mean
              (fun w => indicator (badMainProbe rh grh (u * v) (some rawAcc) w))) =
            fun _ => (0 : ℝ) := by
          funext word
          have hfalse : ¬ badMainProbe rh grh (u * v) (some rawAcc) (some word) := by
            rintro ⟨hodd', hM4', hQ', hr', hc, _⟩
            exact hex ⟨hodd', hM4', hQ', hr', hc⟩
          simp only [Reader.mean, indicator, hfalse, ↓reduceIte]
        rw [hzero, Reader.mean_const]
        norm_num
  have hBound3 : prob (fun x => admit x ∧
      eGroupedPool rh grh column (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh x) ≤ (1 / 100 : ℝ) * prob admit := by
    refine postMain_subStage_bound rh grh (B column) (B privateRates) (ζ privateRates)
      s.toAdmitted.before s.toAdmitted.fresh excl s.toAdmitted.mask hmask
      (tailGroupedPool (u * v)) (fun _ => rGroupedPool column (u * v))
      (fun _ gs => ¬ Wave3GAuxOneSlotAndProbeCm.groupedPoolAccepted (u * v) (nGrp (u * v)) gs)
      (1 / 100) (by norm_num) (probeFuel (u * v))
      (160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1))
      hscreensY hfieldFits ht3 (fun _ => hdGrpPool)
      (by unfold setupCoinsCap at hcapFresh; omega)
      (fun _ => hSc.hGrouped100 odd roughN)
  have hBound4 : prob (fun x => admit x ∧
      eGroupedProbe rh grh column (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh x) ≤ (1 / 64 : ℝ) * prob admit := by
    refine postMain_subStage_bound rh grh (B column) (B privateRates) (ζ privateRates)
      s.toAdmitted.before s.toAdmitted.fresh excl s.toAdmitted.mask hmask
      (tailGroupedProbe column (u * v)) (fun a => rGroupedProbe (u * v) a.2.2)
      (fun a w => badGroupedProbe rh grh column (u * v) a.2.2 w)
      (1 / 64) (by norm_num)
      (probeFuel (u * v) + 160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1))
      (probeFuel (u * v))
      hscreensY hfieldFits ht4 (fun a => rGroupedProbe_depth_le (u * v) a.2.2)
      (by unfold setupCoinsCap at hcapFresh; omega) ?_
    intro a
    cases hacc : groupedAcceptedFields (u * v) (nGrp (u * v)) a.2.2 with
    | nil => simp [rGroupedProbe, badGroupedProbe, hacc, Reader.mean, indicator]
    | cons a0 aTail =>
      let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
      let m := aTail.length
      let recAt : FieldSlot m → Accepted (nGrp (u * v)) :=
        SharedProbeTablesCm.field (a0, aTail) rfl
      by_cases hex : m ≤ auxGroups (u * v) * auxCount column (u * v) ∧
          ∃ (hodd : Odd (u * v)) (hM4 : 4 ≤ MGrp (u * v))
            (hQ : ∀ i : FieldSlot m, (recAt i).Q ∈ FifthIncoming.fieldPrimes (MGrp (u * v)))
            (hr : ∀ i : FieldSlot m, (recAt i).r ∈ FifthIncoming.offsets (MGrp (u * v))),
            ∀ i t, (((fun j : FieldSlot m =>
              Wave3GConcreteProbeManySlotsCm.proposalOfDraw (n := nGrp (u * v)) hodd hM4
                (hQ j) (hr j) (recAt j).coefficients) i).form t).natAbs ≤ u * v
      · obtain ⟨hmBound, hodd', hM4', hQ', hr', hcoeff⟩ := hex
        let P : FieldSlot m → Proposal (u * v) (nGrp (u * v)) :=
          fun i => Wave3GConcreteProbeManySlotsCm.proposalOfDraw hodd' hM4'
            (hQ' i) (hr' i) (recAt i).coefficients
        have hmeanEq : ((rGroupedProbe (u * v) a.2.2).mean
            (fun w => indicator (badGroupedProbe rh grh column (u * v) a.2.2 w))) =
            ((Wave3GAuxOneSlotAndProbeCm.exactBits (probeFuel (u * v))).bind fun word =>
              .done (readEvent (FreshProbeTapeCm.reader P ok)
                (Bad (LateUniformProbeFamily.Good P)) word)).mean indicator := by
          simp only [rGroupedProbe, hacc, Reader.mean_bind, Reader.mean]
          congr 1; funext word; congr 1; apply propext
          simp only [badGroupedProbe, hacc]
          exact ⟨fun ⟨_, _, _, _, _, _, hr⟩ => hr,
            fun hr => ⟨hmBound, hodd', hM4', hQ', hr', hcoeff, hr⟩⟩
        rw [hmeanEq, Wave3GConcreteOpeningWiringCm.exactBits_readEvent_mean _ _ _ (hSc.hGrpDepth P hmBound hcoeff)]
        exact hSc.hProbe64Grp P (hmBound.trans (Nat.mul_le_mul_left _ hSc.hcountLe1)) hcoeff
      · simp only [rGroupedProbe, hacc, Reader.mean_bind]
        have hzero : (fun word : List Bool =>
            (Reader.done (some word)).mean
              (fun w => indicator (badGroupedProbe rh grh column (u * v) a.2.2 w))) =
            fun _ => (0 : ℝ) := by
          funext word
          have hfalse : ¬ badGroupedProbe rh grh column (u * v) a.2.2 (some word) := by
            unfold badGroupedProbe; rw [hacc]
            rintro ⟨hm, hodd', hM4', hQ', hr', hc, _⟩
            exact hex ⟨hm, hodd', hM4', hQ', hr', hc⟩
          simp only [Reader.mean, indicator, hfalse, ↓reduceIte]
        rw [hzero, Reader.mean_const]
        norm_num
  have hBound5 : prob (fun x => admit x ∧
      eWidePool rh grh column (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh x) ≤ (1 / 100 : ℝ) * prob admit := by
    refine postMain_subStage_bound rh grh (B column) (B privateRates) (ζ privateRates)
      s.toAdmitted.before s.toAdmitted.fresh excl s.toAdmitted.mask hmask
      (tailWidePool column (u * v)) (fun _ => rWidePool (B column) (u * v))
      (fun _ outWide =>
        ¬ Wave3GAuxOneSlotAndProbeCm.slotAccepted (u * v) (nWide (B column) (u * v)) outWide)
      (1 / 100) (by norm_num)
      (probeFuel (u * v) + 160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1) +
        probeFuel (u * v))
      (20 * (u * v).size ^ 37)
      hscreensY hfieldFits ht5 (fun _ => hdWidePool)
      (by unfold setupCoinsCap at hcapFresh; omega)
      (fun _ => hSc.hWide100 odd roughN)
  have hBound6 : prob (fun x => admit x ∧
      eWideProbe rh grh column (B privateRates) (ζ privateRates)
        s.toAdmitted.before s.toAdmitted.fresh x) ≤ (1 / 64 : ℝ) * prob admit := by
    refine postMain_subStage_bound rh grh (B column) (B privateRates) (ζ privateRates)
      s.toAdmitted.before s.toAdmitted.fresh excl s.toAdmitted.mask hmask
      (tailWideProbe column (u * v)) (fun a => rWideProbe (B column) (u * v) a.2.2)
      (fun a w => badWideProbe rh grh (B column) (u * v) a.2.2 w)
      (1 / 64) (by norm_num)
      (probeFuel (u * v) + 160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1) +
        probeFuel (u * v) + 20 * (u * v).size ^ 37)
      (probeFuel (u * v))
      hscreensY hfieldFits ht6 (fun a => rWideProbe_depth_le (B column) (u * v) a.2.2)
      (by unfold setupCoinsCap at hcapFresh; omega) ?_
    intro a
    cases hacc : wideAcceptedField (u * v) (nWide (B column) (u * v)) a.2.2 with
    | none => simp [rWideProbe, badWideProbe, hacc, Reader.mean, indicator]
    | some leaf =>
      let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
      by_cases hex : ∃ (hodd : Odd (u * v)) (hM4 : 4 ≤ MWide (B column) (u * v))
          (hQ : leaf.Q ∈ FifthIncoming.fieldPrimes (MWide (B column) (u * v)))
          (hr : leaf.r ∈ FifthIncoming.offsets (MWide (B column) (u * v))),
          ∀ i t, (((fun _ : FieldSlot 0 =>
            Wave3GConcreteProbeManySlotsCm.proposalOfDraw (n := nWide (B column) (u * v)) hodd hM4
              hQ hr leaf.coefficients) i).form t).natAbs ≤ u * v
      · obtain ⟨hodd', hM4', hQ', hr', hcoeff⟩ := hex
        let P : FieldSlot 0 → Proposal (u * v) (nWide (B column) (u * v)) :=
          fun _ => Wave3GConcreteProbeManySlotsCm.proposalOfDraw hodd' hM4' hQ' hr' leaf.coefficients
        have hmeanEq : ((rWideProbe (B column) (u * v) a.2.2).mean
            (fun w => indicator (badWideProbe rh grh (B column) (u * v) a.2.2 w))) =
            ((Wave3GAuxOneSlotAndProbeCm.exactBits (probeFuel (u * v))).bind fun word =>
              .done (readEvent (FreshProbeTapeCm.reader P ok)
                (Bad (LateUniformProbeFamily.Good P)) word)).mean indicator := by
          simp only [rWideProbe, hacc, Reader.mean_bind, Reader.mean]
          congr 1; funext word; congr 1; apply propext
          simp only [badWideProbe, hacc]
          exact ⟨fun ⟨_, _, _, _, _, hr⟩ => hr, fun hr => ⟨hodd', hM4', hQ', hr', hcoeff, hr⟩⟩
        rw [hmeanEq, Wave3GConcreteOpeningWiringCm.exactBits_readEvent_mean _ _ _ (hSc.hWideDepth P hcoeff)]
        exact hSc.hProbe64 P (Nat.zero_le _) (fun _ => hSc.hdeg2Wide) (fun _ => hSc.hoddWide) hcoeff
      · simp only [rWideProbe, hacc, Reader.mean_bind]
        have hzero : (fun word : List Bool =>
            (Reader.done (some word)).mean
              (fun w => indicator (badWideProbe rh grh (B column) (u * v) a.2.2 w))) =
            fun _ => (0 : ℝ) := by
          funext word
          have hfalse : ¬ badWideProbe rh grh (B column) (u * v) a.2.2 (some word) := by
            unfold badWideProbe; rw [hacc]
            rintro ⟨hodd', hM4', hQ', hr', hc, _⟩
            exact hex ⟨hodd', hM4', hQ', hr', hc⟩
          simp only [Reader.mean, indicator, hfalse, ↓reduceIte]
        rw [hzero, Reader.mean_const]
        norm_num
  exact hComb oddN roughN u v rfl s.toAdmitted.before s.toAdmitted.fresh s.hdim admit
    (eMainProbe rh grh column (B privateRates) (ζ privateRates) s.toAdmitted.before s.toAdmitted.fresh)
    (eGroupedPool rh grh column (B privateRates) (ζ privateRates) s.toAdmitted.before s.toAdmitted.fresh)
    (eGroupedProbe rh grh column (B privateRates) (ζ privateRates) s.toAdmitted.before s.toAdmitted.fresh)
    (eWidePool rh grh column (B privateRates) (ζ privateRates) s.toAdmitted.before s.toAdmitted.fresh)
    (eWideProbe rh grh column (B privateRates) (ζ privateRates) s.toAdmitted.before s.toAdmitted.fresh)
    hscreensFits hfieldFits s.toAdmitted.admitFloor (fun _ _ h => h)
    hBound2 hBound3 hBound4 hBound5 hBound6

/-- Room-level strict setup bound directly matching `Wave3GFloorDataCm.IdealFloorData` hypotheses. -/
theorem setupBadStrict_room_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z margin : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (auxColEq : column.auxiliaryCount = room.parameters.auxiliaryCount)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k) :
    ∀ᶠ N : ℕ in atTop, BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
        ∀ (odd : Odd (u * v)) (pos : 0 < u * v),
          ∀ (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates
              margin k odd pos),
            let cg := Link1AcceptedClosure.production_character_grh grh
            letI : NeZero (u * v) := ⟨pos.ne'⟩
            let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
              (B privateRates) (ζ privateRates)
              s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
            prob (fun x => admit x ∧
                setupBadStrict rh grh column (B privateRates) (ζ privateRates)
                  s.toAdmitted.before s.toAdmitted.fresh x) ≤
              Wave3GConstantBatch.phasePrice .setup * prob admit := by
  have haux : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxColEq, room.countValue]
    linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  exact setupBadStrict_eventual rh grh room column privateRates z margin k zp zSmall
    colEq privateSlack marginBase hclock haux

/-- Direct deterministic unpacking of `admit x ∧ ¬ setupBadStrict`: produces a full
`SetupOpened` witness with NO early `.factor` branch. -/
theorem not_setupBadStrict_concrete_unpack
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (column : Parameters) (Bpriv ζpriv : ℚ) (k before fresh : ℕ)
    (hSc : SetupScales rh grh column k (u * v))
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh))
    (admit : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh) → Prop)
    (hadmit : admit x)
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool)
    (hscreens : (pfxScreens rh grh (x.1, x.2.1)).read (List.ofFn x.2.2) =
      some (.complete hA, afterA))
    (hnotStrict : ¬ setupBadStrict rh grh column Bpriv ζpriv before fresh x)
    (hcapFresh : setupCoinsCap (auxCount column (u * v)) (u * v) ≤ fresh)
    (hlen : fresh ≤ afterA.length) :
    Nonempty (SetupOpened rh grh column x hA afterA) := by
  have hnotWeak : ¬ setupBad rh grh column Bpriv ζpriv before fresh x :=
    fun h => hnotStrict (setupBad_imp_strict rh grh column Bpriv ζpriv before fresh x h)
  rcases Wave3GConcreteOpeningWiringCm.not_setupBad_concrete_unpack rh grh odd column
      Bpriv ζpriv k before fresh hSc x admit hadmit hA afterA hscreens hnotWeak hcapFresh hlen with
    ⟨Q, r, mid, d, safe, rest, hAddr, hSlot, _, _⟩ | hOpen
  · exfalso
    apply ((Wave3GConcreteSetupPhaseClosedCm.not_setupFaultOf _ _ _ _ _ _ x).mp hnotStrict).1
    refine ⟨.complete hA, afterA, hscreens, true, rest, ?_, rfl⟩
    unfold mainOneSlotNonRow
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    refine ⟨.row (Q, r), mid, hAddr, ?_⟩
    dsimp only
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
    exact ⟨.factor d safe, rest, hSlot, rfl⟩
  · exact hOpen

/-! ### Part 2: Stage-1 Index, Hypotheses (`SplitAuxDecodeHyp`, `Stage1ProbeBudgets`),
    and Reply-Width / Resident-Read Rate Helpers -/

/-- Canonical split query for `(column, privateRates, margin)` at modulus `N`. -/
abbrev splitQuery (column privateRates : Parameters) (margin : ℚ) (N : ℕ) (pos : 0 < N) :
    ProbePlanNumbersCm.Query :=
  CofinalSplitPrivateColumnPlanCm.mounted column privateRates margin N pos

/-- Stock auxiliary plan carrying `column`'s descending bands and auxiliary parameters. -/
abbrev stockAuxPlan (column : Parameters) (margin : ℚ) (N : ℕ) (pos : 0 < N) :
    CofinalAuxInputCm.Plan :=
  WideEnumeratedCofinalPlanCm.query column margin N pos

/-- Extend any finite coin prefix `bs` to an infinite `Stream`. -/
@[expose] def streamOfList (bs : List Bool) : Stream := fun i => bs.getD i false

theorem covers_streamOfList (bs : List Bool) : Draw.Covers (streamOfList bs) 0 bs := by
  have hgen : ∀ (k : ℕ) (xs : List Bool) (hlen : k + xs.length ≤ bs.length),
      (∀ i (hi : i < xs.length), bs[k + i]'(by omega) = xs[i]'hi) →
      Draw.Covers (streamOfList bs) k xs := by
    intro k xs
    induction xs generalizing k with
    | nil => intro _ _; trivial
    | cons b xs ih =>
      intro hlen hget
      have hlen' : k + 1 + xs.length ≤ bs.length := by simp only [List.length_cons] at hlen; omega
      refine ⟨?_, ih (k + 1) hlen' (fun i hi => ?_)⟩
      · have h0 := hget 0 (by simp)
        have hlt : k < bs.length := by simp only [List.length_cons] at hlen; omega
        simp only [streamOfList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
          Option.getD_some]
        simpa only [Nat.add_zero, List.getElem_cons_zero] using h0
      · have hi' := hget (i + 1) (by simp only [List.length_cons]; omega)
        simpa only [Nat.add_assoc, Nat.add_comm 1 i, List.getElem_cons_succ] using hi'
  exact hgen 0 bs (by simp) (fun i hi => by simp)

theorem covers_drop_of_append {w : Stream} {a b : List Bool}
    (h : Draw.Covers w 0 (a ++ b)) :
    Draw.Covers (Fair.drop a.length w) 0 b := by
  have ⟨_, hb⟩ := Draw.covers_append.mp h
  apply (Fair.covers_drop _ _ _ _).mpr
  simpa only [Nat.zero_add, Nat.add_zero] using hb

theorem covers_prefix_of_append {w : Stream} {a b : List Bool}
    (h : Draw.Covers w 0 (a ++ b)) : Draw.Covers w 0 a :=
  (Draw.covers_append.mp h).1

/-- Single clean hypothesis isolating the `CofinalAuxInputCm.program` decode of the
split saved plan `ProbePlanNumbersCm.saved qSplit` to `CofinalAuxInputCm.output pStock`. -/
def SplitAuxDecodeHyp (column privateRates : Parameters) (margin : ℚ) : Prop :=
  ∃ (exp : ℕ), ∀ (N : ℕ) (pos : 0 < N),
    let qSplit := CofinalSplitPrivateColumnPlanCm.mounted column privateRates margin N pos
    let pStock := WideEnumeratedCofinalPlanCm.query column margin N pos
    (TreeIO.body CofinalAuxInputCm.program).Exec
      (TreeIO.state (ProbePlanNumbersCm.saved qSplit) true)
      (TreeIO.state (CofinalAuxInputCm.output pStock) true)
      (TreeIO.bill CofinalAuxInputCm.program (ProbePlanNumbersCm.saved qSplit)
        (CofinalAuxInputCm.output pStock) true
        ((TreeIO.width (ProbePlanNumbersCm.saved qSplit) + 2) ^ exp + 2))

/-- Unconditional discharge of `SplitAuxDecodeHyp` via `CofinalAuxInputCm.runSplit`. -/
theorem splitAuxDecodeHyp_of_splitPlan (column privateRates : Parameters) (margin : ℚ) :
    SplitAuxDecodeHyp column privateRates margin := by
  refine ⟨CofinalAuxInputCm.exp, fun N pos => ?_⟩
  let pStock := WideEnumeratedCofinalPlanCm.query column margin N pos
  let sp : CofinalAuxInputCm.SplitPlan :=
    ⟨N, pos, pStock.main.knobs.tail,
      .pair (num pStock.main.a) (num pStock.main.b),
      PrivatePlanInputCm.rates (FixedCofinalParametersCm.privateQuery privateRates N pos),
      pStock.mainWidth, pStock.auxiliaryCount, pStock.algebraic, pStock.bands⟩
  exact CofinalAuxInputCm.runSplit sp

/-- Clean probe-budget interface isolating the `A`-dependent probe table/fee/source bounds
for a family `(A, n, m, P, outs)`. Discharged in 1 line by `stage1ProbeBudgets_of_poly_A`
whenever `A N x ≤ C * (N.size + 1) ^ p` (e.g. `A = 1`). -/
structure Stage1ProbeBudgets {X : ℕ → Type}
    (A n m : Cost X)
    (P : ∀ N (x : X N), FieldSlot (m N x) → Proposal N (n N x))
    (ok : Correct)
    (outs : ∀ N (x : X N), List (Outcome N (Accepted (n N x)))) : Type where
  L : Cost X
  V : Cost X
  B : Cost X
  H : Cost X
  hL : Rate (13 / 100) L
  hB : Rate (49 / 100) B
  hH : Rate (49 / 100) H
  hTables : ∀ᶠ N : ℕ in atTop, ∀ x : X N, ∀ payload,
    RL (BitYSetup.PricedRow (n N x) (BitYProbeCount.access (n N x + 3) + 20))
      (AcceptedFieldArchiveCm.accepted (outs N x)) payload →
    Resident (P N x) (fun i => (P N x i).form) (fun _ => rfl)
      (fun i => numbers (P N x i) (LateUniformProbeFamily.width N)) (fun _ => rfl) ok (A N x)
      (SharedProbeTablesCm.degrees N (n N x) payload)
      (SharedProbeTablesCm.proposals N (n N x) payload)
      (SharedProbeTablesCm.coeffs N (n N x) payload)
      (SharedProbeTablesCm.sizes N (n N x) payload) (L N x) (V N x)
  hFees : ∀ᶠ N : ℕ in atTop, ∀ x : X N, ∀ i,
    BitYProbeCount.fieldPrice N (n N x) (A N x) (P N x i).form
      (numbers (P N x i) (LateUniformProbeFamily.width N)) 220 (V N x) ≤ B N x
  hSource : ∀ᶠ N : ℕ in atTop, ∀ x : X N, ∀ i,
    BitProbePaidCursor.fieldCap (A N x) N (P N x i).form
      (numbers (P N x i) (LateUniformProbeFamily.width N)) ≤ H N x

section Stage1ProbeBudgetsSection

attribute [local irreducible] SharedProbeTablesCm.degrees SharedProbeTablesCm.proposals
  SharedProbeTablesCm.coeffs SharedProbeTablesCm.sizes

set_option maxHeartbeats 2500000 in
private theorem reportProgram_eq_reportCode :
    BitYProbeCount.reportProgram = BitYProbeCount.reportCode := rfl

/-- Automatic discharge of `Stage1ProbeBudgets` whenever `A` is polynomial in `N.size`
(in particular for `A = 1`, `C = 1, p = 0`), via `SharedProbeTablesCm.install_tables`,
`BitYProbeCount.resident`, and `Wave3GProbeVisitRate.local_caps`. -/
def stage1ProbeBudgets_of_poly_A {X : ℕ → Type}
    {δ : ℝ} (hdp : 0 < δ) (hdu : δ < 2) (hroom : δ / 3 < 49 / 100)
    (C p : ℕ) (A n m : Cost X)
    (P : ∀ N (x : X N), FieldSlot (m N x) → Proposal N (n N x))
    (ok : Correct)
    (outs : ∀ N (x : X N), List (Outcome N (Accepted (n N x))))
    (hm : Rate (13 / 100) m)
    (hA : ∀ᶠ N : ℕ in atTop, ∀ x : X N, A N x ≤ C * (N.size + 1) ^ p)
    (hDeg : ∀ᶠ N : ℕ in atTop, ∀ x : X N, n N x + 2 ≤ ActualFieldDegree.degree δ N)
    (hHalf : ∀ᶠ N : ℕ in atTop, ∀ x : X N, 2 * (n N x + 2) ≤ N.size)
    (hCoeff : ∀ᶠ N : ℕ in atTop, ∀ x : X N, ∀ i j, ((P N x i).form j).natAbs ≤ N)
    (hAcc : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      ∃ (a0 : Accepted (n N x)) (aTail : List (Accepted (n N x)))
        (hlen : aTail.length = m N x),
        AcceptedFieldArchiveCm.accepted (outs N x) = a0 :: aTail ∧
        ∀ i, SharedProbeTablesCm.forms (a0, aTail) hlen i = (P N x i).form) :
    Stage1ProbeBudgets A n m P ok outs := by
  let eRep := BitYProbeCount.reportExponent
  let eRaw := BitYProbeCount.rawExponent
  let rawCap : ℕ → ℕ := fun N => (N.size + N.size + N.size ^ 7 + 2) ^ eRaw + 39
  let kCap : ℕ → ℕ := fun N => BitYProbeCount.access (N.size + 3) + 20
  let vBase : ℕ → ℕ := fun N =>
    N.size + N.size + N.size ^ 7 + C * (N.size + 1) ^ p + kCap N + N.size + rawCap N + 2
  have hPolyRaw : ∃ D0 q0 : ℕ, ∀ N : ℕ, 64 ≤ N.size → vBase N ^ eRep + 90 ≤ D0 * (N.size + 1) ^ q0 := by
    have hK : ∀ N : ℕ, kCap N ≤ 300 * (N.size + 1) ^ 3 := by
      intro N
      unfold kCap BitYProbeCount.access
      have hs : (N.size + 3).size ≤ N.size + 3 := Nat.size_le.mpr Nat.lt_two_pow_self
      have h1 : N.size + 3 ≤ 3 * (N.size + 1) := by omega
      have h2 : 15 * (N.size + 3).size + 30 ≤ 75 * (N.size + 1) := by omega
      have h3 : (N.size + 3) * (15 * (N.size + 3).size + 30) ≤
          (3 * (N.size + 1)) * (75 * (N.size + 1)) := Nat.mul_le_mul h1 h2
      have h4 : (N.size + 1) ^ 2 ≤ (N.size + 1) ^ 3 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      have h5 : 1 ≤ (N.size + 1) ^ 3 := Nat.one_le_pow 3 (N.size + 1) (Nat.succ_pos _)
      have h6 : (3 * (N.size + 1)) * (75 * (N.size + 1)) = 225 * (N.size + 1) ^ 2 := by ring
      omega
    have hR : ∀ N, rawCap N ≤ (5 * (N.size + 1) ^ 7) ^ eRaw + 39 := by
      intro N
      unfold rawCap
      have h7 : N.size ^ 7 ≤ (N.size + 1) ^ 7 := Nat.pow_le_pow_left (Nat.le_succ _) 7
      have h1' : N.size ≤ (N.size + 1) ^ 7 :=
        (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
      have h2' : 2 ≤ 2 * (N.size + 1) ^ 7 := by
        have := Nat.one_le_pow 7 (N.size + 1) (Nat.succ_pos _)
        omega
      exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) _) 39
    let M : ℕ := 6 + C + 300 + 5 ^ eRaw + 39 + 2
    let eMax : ℕ := max p (max 7 (7 * eRaw))
    refine ⟨M ^ eRep + 90, eMax * eRep, fun N _ => ?_⟩
    have hge1 : 1 ≤ (N.size + 1) ^ eMax := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hePos : eMax ≠ 0 := by
      have : 7 ≤ eMax := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    have hp1 : N.size ≤ (N.size + 1) ^ eMax :=
      (Nat.le_succ _).trans (Nat.le_self_pow hePos _)
    have hp7 : N.size ^ 7 ≤ (N.size + 1) ^ eMax :=
      (Nat.pow_le_pow_left (Nat.le_succ _) 7).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hpp : (N.size + 1) ^ p ≤ (N.size + 1) ^ eMax :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hp3 : (N.size + 1) ^ 3 ≤ (N.size + 1) ^ eMax :=
      Nat.pow_le_pow_right (Nat.succ_pos _)
        (le_trans (by decide : 3 ≤ 7) (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hpRaw : (5 * (N.size + 1) ^ 7) ^ eRaw = 5 ^ eRaw * (N.size + 1) ^ (7 * eRaw) := by
      rw [mul_pow, ← pow_mul]
    have hp7e : (N.size + 1) ^ (7 * eRaw) ≤ (N.size + 1) ^ eMax :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hvb : vBase N ≤ M * (N.size + 1) ^ eMax := by
      unfold vBase
      have hk : kCap N ≤ 300 * (N.size + 1) ^ eMax := (hK N).trans (Nat.mul_le_mul_left 300 hp3)
      have hr : rawCap N ≤ 5 ^ eRaw * (N.size + 1) ^ eMax + 39 :=
        (hR N).trans (by rw [hpRaw]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp7e) 39)
      have hC : C * (N.size + 1) ^ p ≤ C * (N.size + 1) ^ eMax := Nat.mul_le_mul_left C hpp
      have h39 : 39 ≤ 39 * (N.size + 1) ^ eMax := Nat.le_mul_of_pos_right 39 hge1
      have h2' : 2 ≤ 2 * (N.size + 1) ^ eMax := Nat.le_mul_of_pos_right 2 hge1
      have hExpand : M * (N.size + 1) ^ eMax =
          6 * (N.size + 1) ^ eMax + C * (N.size + 1) ^ eMax + 300 * (N.size + 1) ^ eMax +
          5 ^ eRaw * (N.size + 1) ^ eMax + 39 * (N.size + 1) ^ eMax + 2 * (N.size + 1) ^ eMax := by
        dsimp only [M]; ring
      rw [hExpand]
      omega
    have hpow : vBase N ^ eRep ≤ M ^ eRep * (N.size + 1) ^ (eMax * eRep) := by
      rw [pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left hvb eRep
    have h90 : 90 ≤ 90 * (N.size + 1) ^ (eMax * eRep) :=
      Nat.le_mul_of_pos_right 90 (Nat.one_le_pow _ _ (Nat.succ_pos _))
    rw [Nat.add_mul]
    omega
  let D0 : ℕ := Classical.choose hPolyRaw
  have hPolyD0 := Classical.choose_spec hPolyRaw
  let q0 : ℕ := Classical.choose hPolyD0
  have hVpoly : ∀ N : ℕ, 64 ≤ N.size → vBase N ^ eRep + 90 ≤ D0 * (N.size + 1) ^ q0 :=
    Classical.choose_spec hPolyD0
  have hLocalCaps := Wave3GProbeVisitRate.local_caps C p D0 q0 hdp hdu hroom
  let Bfn : ℕ → ℕ := Classical.choose hLocalCaps
  have hLocalCaps1 := Classical.choose_spec hLocalCaps
  let Hfn : ℕ → ℕ := Classical.choose hLocalCaps1
  have ⟨hBrate, hHrate, hCaps⟩ := Classical.choose_spec hLocalCaps1
  let Lfn : Cost X := fun N x =>
    SharedProbeTablesCm.visit N (n N x) (m N x) N.size (BitYProbeCount.access (n N x + 3) + 20)
  let Vfn : Cost X := fun N _ => D0 * (N.size + 1) ^ q0
  have hLrate : Rate (13 / 100) Lfn := by
    unfold Lfn SharedProbeTablesCm.visit
    have haccM : Rate (13 / 100) (fun N x => BitYProbeCount.access (m N x)) :=
      hm.right (((Rate.c 15).left hm.size).add (Rate.c 30))
    have hNrate : Rate 0 (fun N x => n N x) := by
      apply Rate.bits.mono
      filter_upwards [hHalf] with N hh
      intro x
      have := hh x; omega
    have hwSize : Rate 0 (fun N (_ : X N) => (LateUniformProbeFamily.width N).size) := by
      apply (((Rate.c 2).left (Rate.bits (X := X))).add (Rate.c 1)).mono
      exact Eventually.of_forall fun N _ => by
        rw [LateUniformProbeFamily.width, Nat.size_pow]
    have hKrate : Rate 0 (fun N x => BitYProbeCount.access (n N x + 3) + 20) :=
      (((hNrate.add (Rate.c 3)).right (((Rate.c 15).left (hNrate.add (Rate.c 3)).size).add (Rate.c 30)))).add (Rate.c 20)
    have hMeta : Rate 0 (fun N x =>
        (N.size + 2) ^ BitYSeed.exp BitYFamily.widthFast +
          (N.size + n N x + (LateUniformProbeFamily.width N).size + N.size +
            (BitYProbeCount.access (n N x + 3) + 20) + 2) ^ BitYMetadata.exponent + 150) :=
      ((((Rate.bits.add (Rate.c 2)).pow _).add
        (((((((Rate.bits.add hNrate).add hwSize).add Rate.bits).add hKrate).add (Rate.c 2)).pow _))).add (Rate.c 150))
    have hsum := haccM.add (hMeta.widen (by norm_num : (0 : ℝ) ≤ 13 / 100))
    simpa only [Nat.add_assoc] using hsum
  have hBrateX : Rate (49 / 100) (fun N (_ : X N) => Bfn N) := by
    refine ⟨by norm_num, fun ε hε => ?_⟩
    filter_upwards [hBrate.2 ε hε] with N hN _
    exact hN ()
  have hHrateX : Rate (49 / 100) (fun N (_ : X N) => Hfn N) := by
    refine ⟨by norm_num, fun ε hε => ?_⟩
    filter_upwards [hHrate.2 ε hε] with N hN _
    exact hN ()
  refine ⟨Lfn, Vfn, fun N _ => Bfn N, fun N _ => Hfn N, hLrate, hBrateX, hHrateX, ?_, ?_, ?_⟩
  · filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop 64, hA, hHalf, hCoeff, hAcc]
      with N h64 hAN hHN hCN hAccN
    intro x payload hRL
    obtain ⟨a0, aTail, hlen, hEq, hForms⟩ := hAccN x
    rw [hEq] at hRL
    obtain ⟨u, w, rfl, ha0, haTail⟩ := hRL
    have hPriced : BitYSetup.PricedRows (n N x) (n N x)
        (BitYProbeCount.access (n N x + 3) + 20) (a0, aTail) (.pair u w) :=
      ⟨u, w, rfl, ha0, haTail⟩
    have hFormBound : ∀ i j, (SharedProbeTablesCm.forms (a0, aTail) hlen i j).natAbs.size ≤ N.size := by
      intro i j
      rw [hForms i]
      exact Nat.size_le_size (hCN x i j)
    have hTab := SharedProbeTablesCm.install_tables (N := N) hlen hPriced hFormBound
    have hTabP : BitYProbeCount.Tables (n := fun _ : FieldSlot (m N x) => n N x)
        (fun i => (P N x i).form)
        (fun i => numbers (P N x i) (LateUniformProbeFamily.width N))
        (SharedProbeTablesCm.degrees N (n N x) (.pair u w))
        (SharedProbeTablesCm.proposals N (n N x) (.pair u w))
        (SharedProbeTablesCm.coeffs N (n N x) (.pair u w))
        (SharedProbeTablesCm.sizes N (n N x) (.pair u w))
        (Lfn N x) (BitYProbeCount.access (n N x + 3) + 20) := by
      have hfeq : SharedProbeTablesCm.forms (a0, aTail) hlen = fun i => (P N x i).form :=
        funext hForms
      have hnumEq : (fun i => BitIntegerProbeCursor.numbers N (n N x)
            (P N x i).form (LateUniformProbeFamily.width N)) =
          (fun i => numbers (P N x i) (LateUniformProbeFamily.width N)) := by
        funext i
        exact BitIntegerProbeCursor.numbers_value (P N x i) (LateUniformProbeFamily.width N)
      rw [hfeq] at hTab
      rw [hnumEq] at hTab
      exact hTab
    refine BitYProbeCount.resident (P := P N x) (F := fun i => (P N x i).form) (same := fun _ => rfl)
      (a := fun i => numbers (P N x i) (LateUniformProbeFamily.width N)) (cert := fun _ => rfl)
      (ok := ok) (A := A N x) reportProgram_eq_reportCode hTabP (hCN x) ?_
    intro i
    have hprec : (numbers (P N x i) (LateUniformProbeFamily.width N)).precision ≤ N.size ^ 7 := by
      obtain ⟨_, _, _, hpeq, _, _⟩ := RoughReachedSetupData.numbers_exact (P N x i) (LateUniformProbeFamily.width N)
      exact hpeq.le.trans (PhysicalProbePrecisionBound.precisionBound (P N x i)
        (LateUniformProbeFamily.width N) h64 (hHN x) (hCN x i) le_rfl)
    have hnLe : n N x ≤ N.size := by have := hHN x; omega
    have hKLe : BitYProbeCount.access (n N x + 3) + 20 ≤ kCap N := by
      unfold kCap BitYProbeCount.access
      have h1 : n N x + 3 ≤ N.size + 3 := by omega
      have h2 := Nat.size_le_size h1
      exact Nat.add_le_add_right (Nat.mul_le_mul h1 (by omega)) 20
    have hRawLe : BitYProbeCount.rawFee N (n N x)
        (numbers (P N x i) (LateUniformProbeFamily.width N)).precision ≤ rawCap N := by
      unfold BitYProbeCount.rawFee rawCap
      exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) _) 39
    have hRepLe : BitYProbeCount.reportFee N (n N x)
        (numbers (P N x i) (LateUniformProbeFamily.width N)).precision (A N x)
        (BitYProbeCount.access (n N x + 3) + 20) N.size
        (BitYProbeCount.rawFee N (n N x)
          (numbers (P N x i) (LateUniformProbeFamily.width N)).precision) ≤
        vBase N ^ eRep + 90 := by
      unfold BitYProbeCount.reportFee vBase
      have hA' := hAN x
      exact Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) _) 90
    exact hRepLe.trans (hVpoly N h64)
  · filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop 64, hA, hDeg, hHalf, hCoeff]
      with N h64 hAN hDN hHN hCN
    intro x i
    exact (hCaps (P N x i) (LateUniformProbeFamily.width N) (A N x) (P N x i).form
      (numbers (P N x i) (LateUniformProbeFamily.width N)) (hAN x) h64 (hHN x) (hDN x)
      (hCN x i) le_rfl rfl rfl).1
  · filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop 64, hA, hDeg, hHalf, hCoeff]
      with N h64 hAN hDN hHN hCN
    intro x i
    exact (hCaps (P N x i) (LateUniformProbeFamily.width N) (A N x) (P N x i).form
      (numbers (P N x i) (LateUniformProbeFamily.width N)) (hAN x) h64 (hHN x) (hDN x)
      (hCN x i) le_rfl rfl rfl).2

end Stage1ProbeBudgetsSection

/-! #### General `RetimedMainNoiseSlotCm.ReplyFits` at arbitrary `σ` -/

@[expose] def retimedMainRoom (σ N n Q r : ℕ) : ℕ :=
  4 * N.size + 4 * Q.size + 4 * r.size + (n + 2) * (4 * allBits N n Q r σ + 8) +
    (n + 3) * (4 * WideSetupReplyBoundCm.coefficientRoom Q r (allBits N n Q r σ) + 8) +
    width BitYSetup.Field.fetch + 100

private theorem retimed_field_bits {σ N n Q r : ℕ} [NeZero N] {xs : List (Option ℤ)}
    {F : FieldIncidences.Form (n + 2)}
    (hit : BitNumericalFieldSetup.run (N := N) Q r (baseForm N n Q r) xs = .row F)
    (sample : ∀ i, (BitYSetup.Field.Guard.read xs i).natAbs.size ≤ allBits N n Q r σ) :
    ∀ i, (F i).natAbs.size ≤ WideSetupReplyBoundCm.coefficientRoom Q r (allBits N n Q r σ) := by
  have got := PhysicalFieldSetup.returned (N := N) Q r (baseForm N n Q r) xs F
    ((BitNumericalFieldSetup.run_eq (N := N) Q r _ _).symm.trans hit)
  rw [got.coefficients]
  let B0 := allBits N n Q r σ
  have limits (i : ℕ) : (BitYSetup.Field.Guard.coord (n + 2) xs i).natAbs.size ≤ B0 := by
    unfold BitYSetup.Field.Guard.coord
    split
    · exact sample i
    · exact Nat.zero_le _
  intro i
  let a := if i.val = 0 then (0 : ℤ) else BitYSetup.Field.Guard.coord (n + 2) xs (i.val - 1)
  let b := BitYSetup.Field.Guard.coord (n + 2) xs i.val
  have aFit : a.natAbs.size ≤ B0 := by
    dsimp only [a]; split
    · exact Nat.zero_le _
    · exact limits _
  have bFit : b.natAbs.size ≤ B0 := limits _
  have high := BitYBird.int_size_mul (Q : ℤ) a
  have low := BitYBird.int_size_mul (r : ℤ) b
  have diff := BitYBird.int_size_add ((Q : ℤ) * a) (-((r : ℤ) * b))
  rw [Int.natAbs_neg, ← sub_eq_add_neg] at diff
  have doubled := BitYBird.int_size_mul 2 ((Q : ℤ) * a - (r : ℤ) * b)
  have two : (2 : ℤ).natAbs.size = 2 := by decide
  have total := BitYBird.int_size_add (baseForm N n Q r i) (2 * ((Q : ℤ) * a - (r : ℤ) * b))
  have base := (BitYSetup.Field.base_bound N n Q r i).trans
    (show BitYSetup.Field.formBits N n Q r ≤ B0 from Nat.le_add_right _ _)
  rw [Int.natAbs_natCast] at high low
  simp only [MainParentChildIncidences.tapeForm, FifthIncoming.sampledForm, BitYSetup.Field.Guard.listed]
  change (baseForm N n Q r i + 2 * ((Q : ℤ) * a - (r : ℤ) * b)).natAbs.size ≤
    WideSetupReplyBoundCm.coefficientRoom Q r B0
  unfold WideSetupReplyBoundCm.coefficientRoom
  omega

private theorem retimed_answer_width {σ N n Q r : ℕ} [NeZero N] {w left : List Bool}
    {xs : List (Option ℤ)}
    (drawn : RoughDyadicCoefficientCursor.run σ N.size (n + 2) w = some (xs, left)) :
    width (.pair (WideLiteralSetupArchiveCm.answer Q r xs
      (BitNumericalFieldSetup.run (N := N) Q r (baseForm N n Q r) xs)) .nil) ≤
      retimedMainRoom σ N n Q r := by
  obtain ⟨_, len, lim⟩ := BitYGaussian.vector_out drawn
  let B0 := allBits N n Q r σ
  have input : ∀ i, (BitYSetup.Field.Guard.read xs i).natAbs.size ≤ B0 :=
    fun i => (lim i).trans (Nat.le_add_left _ _)
  have options := options_width xs B0 input
  rw [len] at options
  have q := Genus.width_num Q
  have rr := Genus.width_num r
  cases found : BitNumericalFieldSetup.run (N := N) Q r (baseForm N n Q r) xs with
  | failed =>
    have h : width (.pair BitYSetup.Field.Guard.failed .nil) ≤ 100 := by decide
    exact h.trans (by unfold retimedMainRoom; omega)
  | factor d good =>
    have bits := Nat.size_le_size good.2.1.le
    have dSize := Genus.width_num d
    have tag : width (.tag 2) ≤ 20 := by decide
    change width (.pair (BitYSetup.Field.Guard.factor d) .nil) ≤ _
    simp only [BitYSetup.Field.Guard.factor, TreeIO.pair_width, TreeIO.nil_width]
    unfold retimedMainRoom
    omega
  | row F =>
    have formed := table_width F (WideSetupReplyBoundCm.coefficientRoom Q r B0)
      (retimed_field_bits found input)
    have tag : width (.tag 1) ≤ 20 := by decide
    change width (.pair (WideLiteralSetupArchiveCm.rowTree Q r xs F) .nil) ≤ _
    simp only [WideLiteralSetupArchiveCm.rowTree, TreeIO.pair_width, TreeIO.nil_width]
    unfold retimedMainRoom
    dsimp only [B0] at formed options
    have more := Nat.mul_le_mul_left (n + 3)
      (show 4 * WideSetupReplyBoundCm.coefficientRoom Q r (allBits N n Q r σ) + 6 ≤
        4 * WideSetupReplyBoundCm.coefficientRoom Q r (allBits N n Q r σ) + 8 by omega)
    omega

/-- Exact `RetimedMainNoiseSlotCm.ReplyFits` analogue of `WideSetupReplyBoundCm.replyFits`. -/
theorem retimedMain_replyFits {σ N n Q r A D K : ℕ} [NeZero N] {u m v : T}
    (left : Call u (num Q) m A) (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K) :
    RetimedMainNoiseSlotCm.ReplyFits σ N n Q r A D K u (retimedMainRoom σ N n Q r) := by
  intro w _ actual ran
  have counted : ∃ out, Call RetimedMainNoiseSlotCm.program
      (.pair (RetimedMainNoiseSlotCm.header σ N n Q r u) (.bits w)) out
      (RetimedMainNoiseSlotCm.visit σ N n Q r A D K) ∧
      width out ≤ retimedMainRoom σ N n Q r := by
    let ρ := TreeIO.frame RetimedMainNoiseSlotCm.body
      (.pair (RetimedMainNoiseSlotCm.header σ N n Q r u) (.bits w)) .nil
    have a : Within .arg ρ (.pair (RetimedMainNoiseSlotCm.header σ N n Q r u) (.bits w)) 2 := .arg
    have setup := (Within.literal (y := BitYGaussian.vector)).mk a.left.left
    have input := a.left.right.left.mk a.right
    have tick := Within.app setup input (BitYGaussian.vector_count σ N.size (n + 2) w)
    change Within drawBody ρ _ _ at tick
    cases drawn : RoughDyadicCoefficientCursor.run σ N.size (n + 2) w with
    | none =>
      rw [drawn] at tick
      exact ⟨.nil, Call.body ((Within.app Within.lam tick (Within.arg.no Within.literal)).mono
        (by unfold RetimedMainNoiseSlotCm.visit; omega)),
        by unfold retimedMainRoom; rw [TreeIO.nil_width]; omega⟩
    | some p =>
      obtain ⟨xs, tail⟩ := p
      rw [drawn] at tick
      let reply := BitYGaussian.output (some (xs, tail))
      let ρ' := TreeIO.frame finishBody reply ρ
      have env : Within .outer ρ' ρ 3 := Within.outer
      have h := env.left.left.right.right
      have decoded : Within T.arg.fst.fst ρ' (BitYSetup.Field.Guard.tree xs) 4 :=
        Within.arg.left.left
      have baseFits i := (BitYSetup.Field.base_bound N n Q r i).trans
        (Nat.le_add_right _ (FiniteGaussianCost.radius σ N.size).size)
      have radius : (FiniteGaussianCost.radius σ N.size).size ≤ allBits N n Q r σ :=
        Nat.le_add_left _ _
      have finished := WideLiteralSetupArchiveCm.finalize h.left h.right.left Within.literal
        h.right.right.left h.right.right.right decoded left right calls baseFits drawn radius
      have endRun : Within finishBody ρ'
          (.pair (WideLiteralSetupArchiveCm.answer Q r xs
            (BitNumericalFieldSetup.run (N := N) Q r (baseForm N n Q r) xs)) .nil) _ :=
        Within.arg.yes (finished.mk Within.literal)
      exact ⟨_, Call.body ((Within.app Within.lam tick endRun).mono
        (by unfold RetimedMainNoiseSlotCm.visit allBits; omega)), retimed_answer_width drawn⟩
  obtain ⟨out, proved, limit⟩ := counted
  obtain ⟨b, c, p, actualRun⟩ := ran
  obtain ⟨b', c', p', provedRun⟩ := proved
  obtain ⟨rfl, rfl⟩ := T.pair.inj (p.symm.trans p')
  rw [BitYProbeCount.evaluation_unique actualRun.value provedRun.value]
  exact limit

/-- `Rate 0` bound on `retimedMainRoom` when `σ`, `n`, `Q`, `r` have `Rate 0` bit sizes. -/
theorem retimedMainRoom_rate {X : ℕ → Type} (σ n Q r : Cost X)
    (hSig : Rate 0 (fun N x => (σ N x).size))
    (hN : Rate 0 n)
    (hQ : Rate 0 (fun N x => (Q N x).size))
    (hR : Rate 0 (fun N x => (r N x).size)) :
    Rate 0 (fun N x => retimedMainRoom (σ N x) N (n N x) (Q N x) (r N x)) := by
  have hRad : Rate 0 (fun N x => (FiniteGaussianCost.radius (σ N x) N.size).size) := by
    apply (hSig.add ((Rate.c 10).left Rate.bits.size) |>.add (Rate.c 20)).mono
    exact Eventually.of_forall fun N x => by
      unfold FiniteGaussianCost.radius
      have h1 := BitYArithmetic.size_mul (σ N x) (N.size ^ 10)
      have h2 := BitYArithmetic.size_pow N.size 10
      omega
  have hForm : Rate 0 (fun N x => BitYSetup.Field.formBits N (n N x) (Q N x) (r N x)) := by
    unfold BitYSetup.Field.formBits BitYDigit.bits BitYDigit.span
    have hSpan : Rate 0 (fun N x => (Q N x).size + (r N x).size + (n N x + 2) +
        (N : ℤ).natAbs.size + (n N x + 2) + 2) :=
      (((((hQ.add hR).add (hN.add (Rate.c 2))).add (by simpa only [Int.natAbs_natCast] using Rate.bits (X := X))).add
        (hN.add (Rate.c 2))).add (Rate.c 2))
    exact (((hSpan.pow _).add hQ).add hR).add (Rate.c 4)
  have hAll : Rate 0 (fun N x => allBits N (n N x) (Q N x) (r N x) (σ N x)) := by
    unfold allBits
    exact hForm.add hRad
  have hCoeff : Rate 0 (fun N x =>
      WideSetupReplyBoundCm.coefficientRoom (Q N x) (r N x)
        (allBits N (n N x) (Q N x) (r N x) (σ N x))) := by
    unfold WideSetupReplyBoundCm.coefficientRoom
    exact ((hQ.add hR).add ((Rate.c 3).left hAll)).add (Rate.c 8)
  unfold retimedMainRoom
  exact (((((((Rate.c 4).left Rate.bits).add ((Rate.c 4).left hQ)).add ((Rate.c 4).left hR)).add
    ((hN.add (Rate.c 2)).left (((Rate.c 4).left hAll).add (Rate.c 8)))).add
    ((hN.add (Rate.c 3)).left (((Rate.c 4).left hCoeff).add (Rate.c 8)))).add
    (Rate.c (width BitYSetup.Field.fetch))).add (Rate.c 100)

/-! #### Stage-1 index type `Stage1Point` -/

section Stage1Index

attribute [local irreducible]
  NativeProbeInitializedTuple.pop
  ProbePrintedWindow.xNat
  NativeProbeParameters.precision
  NativeProbePrintedBudget.printedCount
  RoughProbeFamilyReader.run
  LateUniformProbeFamily.Good
  Wave3GExactAuxDegree.degree
  GroupedAuxNumeralsCm.groups
  FixedCompactProbeBudgetCm.fuel
  AuxiliaryPrintedScales.height
  LatePrivateCutoffs.units
  rGroupedPool
  groupedAcceptedFields
  Wave3GAuxOneSlotAndProbeCm.groupedPoolAccepted
  SharedProbeTablesCm.field
  SharedProbeTablesCm.forms

/-- Concrete Stage-1 point indexed by modulus `N`: carries a `SetupOpened` witness
on a `Seeded` instance `(u, v, x, hA, afterA)` with `u * v = N`. -/
structure Stage1Point (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (k N : ℕ) : Type where
  u : ℕ
  v : ℕ
  hu : Fact (2 < u)
  hv : Fact (2 < v)
  huv : u * v = N
  pos : 0 < u * v
  odd : Odd (u * v)
  before : ℕ
  fresh : ℕ
  hSc : SetupScales rh grh column k (u * v)
  x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh)
  hA : CofinalPrivateHistoryPlanCm.History
  afterA : List Bool
  opened : @SetupOpened rh grh u v hu hv ⟨pos.ne'⟩ column
    (B privateRates) (ζ privateRates) before fresh x hA afterA

end Stage1Index

attribute [local instance] Stage1Point.hu Stage1Point.hv

/-! ### Part 3: Split GroupedAux Setup (`Rate (15 / 8)`) and Main Settled Read (`Rate 0`) -/

/-- Execute `AuxiliaryFromPlanCm.block` on `savedTree := ProbePlanNumbersCm.saved qSplit`
using `SplitAuxDecodeHyp`, producing `CofinalAuxInputCm.output pStock` on `.geometry`,
`.bands`, `.probe` while preserving `.saved = tape savedTree`. -/
theorem split_auxFromPlan_exec (savedTree : T) (p : CofinalAuxInputCm.Plan) {work : ℕ}
    (hDec : (TreeIO.body CofinalAuxInputCm.program).Exec
      (state savedTree true) (state (CofinalAuxInputCm.output p) true) work) :
    let x := tape savedTree
    let y := CofinalAuxInputCm.output p
    AuxiliaryFromPlanCm.block.Exec
      (AuxiliaryFromPlanCm.bank x [] [] [] [] empty)
      (AuxiliaryFromPlanCm.bank x (tape y) (tape y.left.left) (tape y.left) (tape y.right) empty)
      (((Wave3GConcreteAuxWideSetupBoundsCm.decodeWithPrice savedTree work + 1 +
          ResidentTreeProjectionCm.fee [false, false] y) + 1 +
          ResidentTreeProjectionCm.fee [false] y) + 1 +
          ResidentTreeProjectionCm.fee [true] y) := by
  intro x y
  let afterDec := AuxiliaryFromPlanCm.bank x (tape y) [] [] [] empty
  let withGeo := AuxiliaryFromPlanCm.bank x (tape y) (tape y.left.left) [] [] empty
  let withBands := AuxiliaryFromPlanCm.bank x (tape y) (tape y.left.left) (tape y.left) [] empty
  let fin := AuxiliaryFromPlanCm.bank x (tape y) (tape y.left.left) (tape y.left) (tape y.right) empty
  have produced := Wave3GConcreteAuxWideSetupBoundsCm.decodeWith_exec
    CofinalAuxInputCm.program savedTree y hDec
  have geo := geometry.subrun (ResidentTreeProjectionCm.run [false, false] y)
    (m := afterDec) (s := withGeo)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by
      rintro (i | _) off
      · cases i <;> try rfl
        have hit := geometry.forward ResidentTreeProjectionCm.result (.inl .geometry) rfl
        rw [hit] at off; cases off
      · rfl)
  have schedule := bands.subrun (ResidentTreeProjectionCm.run [false] y)
    (m := withGeo) (s := withBands)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by
      rintro (i | _) off
      · cases i <;> try rfl
        have hit := bands.forward ResidentTreeProjectionCm.result (.inl .bands) rfl
        rw [hit] at off; cases off
      · rfl)
  have prepared := probe.subrun (ResidentTreeProjectionCm.run [true] y)
    (m := withBands) (s := fin)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by rintro (_ | i); rfl; cases i <;> rfl)
    (by
      rintro (i | _) off
      · cases i <;> try rfl
        have hit := probe.forward ResidentTreeProjectionCm.result (.inl .probe) rfl
        rw [hit] at off; cases off
      · rfl)
  exact ((produced.seq geo).seq schedule).seq prepared

/-- Split start store for `CofinalGroupedAuxCm.block`: identical to
`CofinalGroupedAuxCm.start p j f` except the saved-plan port holds `savedTree`. -/
def splitGroupedStart (savedTree : T) (p : CofinalGroupedAuxCm.Plan) (j f : ℕ) :
    Store CofinalGroupedAuxCm.Carrier Cell :=
  CofinalGroupedAuxCm.bank
    (CofinalFreshAuxCm.bank
      (ExactAuxProbeInputCm.start (AuxiliaryFromPlanCm.bank (tape savedTree) [] [] [] [] empty))
      (FreshAuxSetupFromGeometryCm.store
        (FreshSetupEntryCm.bank (Compact.source p.N j f) (FreshSetupEntryCm.blank [] 0) [] [])
        (fun _ => [])))
    emptyCounts emptyScratch

/-- Split prepared store after `CofinalFreshAuxCm.prepare` + `GroupedAuxGeometryPortsCm.block`. -/
def splitGroupedPrepared (savedTree : T) (p : CofinalGroupedAuxCm.Plan) (j f : ℕ) :
    Store CofinalGroupedAuxCm.Carrier Cell :=
  let y := CofinalAuxInputCm.output p
  let auxFin := AuxiliaryFromPlanCm.bank (tape savedTree) (tape y)
    (tape y.left.left) (tape y.left) (tape y.right) empty
  let armed := FreshAuxSetupFromGeometryCm.store
    (FreshSetupEntryCm.bank
      (Compact.setup (Compact.bin p.N) (Compact.bin j) (Compact.bin f) [] [] [.bit true])
      (FreshSetupEntryCm.blank [] 0) [] [])
    (fun _ => [])
  CofinalGroupedAuxCm.bank
    (CofinalFreshAuxCm.bank (ExactAuxProbeInputCm.after p auxFin) armed)
    (fun i => if i = .inr .source then []
      else GroupedAuxGeometryPortsCm.settled p.N (CofinalGroupedAuxCm.n p)
        (CofinalGroupedAuxCm.height p) (CofinalGroupedAuxCm.fields p) i)
    emptyScratch

private theorem splitGroupedPrepared_connected (savedTree : T) (p : CofinalGroupedAuxCm.Plan)
    (j f : ℕ) :
    ∀ i, GroupedAuxSetupFromGeometryCm.initial p.N j f (CofinalGroupedAuxCm.n p)
        (CofinalGroupedAuxCm.height p) (GroupedAuxNumeralsCm.groups p.N)
        (CofinalGroupedAuxCm.fields p) (CofinalGroupedAuxCm.cutoff p)
        (CofinalGroupedAuxCm.fuel p) i =
      splitGroupedPrepared savedTree p j f (CofinalGroupedAuxCm.openPort i) := by
  rintro (((c | (s | (_ | b))) | mid) | (_ | u))
  · cases c <;> rfl
  · rfl
  · rfl
  · cases b <;> rfl
  · cases mid <;> rfl
  · rfl
  · cases u; rfl

/-- Explicit work bound for split `CofinalGroupedAuxCm` preparation. -/
@[expose] def splitGroupedPreparePrice (savedTree : T) (p : CofinalGroupedAuxCm.Plan) (decWork : ℕ) : ℕ :=
  let y := CofinalAuxInputCm.output p
  let auxP := (((Wave3GConcreteAuxWideSetupBoundsCm.decodeWithPrice savedTree decWork + 1 +
      ResidentTreeProjectionCm.fee [false, false] y) + 1 +
      ResidentTreeProjectionCm.fee [false] y) + 1 +
      ResidentTreeProjectionCm.fee [true] y)
  let freshP := (auxP + 1 + Wave3GConcreteAuxWideSetupBoundsCm.probePrepPrice p.N
    (CofinalFreshAuxCm.n p) (CofinalFreshAuxCm.cutoff p) (CofinalFreshAuxCm.fuel p)) + 1 + 1
  freshP + 1 + Wave3GConcreteAuxWideSetupBoundsCm.groupedGeometryPortsPrice p.N
    (CofinalGroupedAuxCm.n p) (CofinalGroupedAuxCm.height p) (CofinalGroupedAuxCm.fields p)

/-- Preparation sub-block of `CofinalGroupedAuxCm.block`. -/
def splitGroupedPrepareBlock : Block CofinalGroupedAuxCm.Carrier :=
  (pre.subcall CofinalFreshAuxCm.prepare).seq
    (count.subcall GroupedAuxGeometryPortsCm.block)

theorem splitGroupedPrepare_exec (savedTree : T) (p : CofinalGroupedAuxCm.Plan) (j f : ℕ)
    {decWork : ℕ}
    (hDec : (TreeIO.body CofinalAuxInputCm.program).Exec
      (state savedTree true) (state (CofinalAuxInputCm.output p) true) decWork) :
    splitGroupedPrepareBlock.Exec
      (splitGroupedStart savedTree p j f) (splitGroupedPrepared savedTree p j f)
      (splitGroupedPreparePrice savedTree p decWork) := by
  let y := CofinalAuxInputCm.output p
  let auxStart := AuxiliaryFromPlanCm.bank (tape savedTree) [] [] [] [] empty
  let auxFin := AuxiliaryFromPlanCm.bank (tape savedTree) (tape y)
    (tape y.left.left) (tape y.left) (tape y.right) empty
  let common := FreshAuxSetupFromGeometryCm.store
    (FreshSetupEntryCm.bank (Compact.source p.N j f) (FreshSetupEntryCm.blank [] 0) [] [])
    (fun _ => [])
  let armed := FreshAuxSetupFromGeometryCm.store
    (FreshSetupEntryCm.bank
      (Compact.setup (Compact.bin p.N) (Compact.bin j) (Compact.bin f) [] [] [.bit true])
      (FreshSetupEntryCm.blank [] 0) [] [])
    (fun _ => [])
  let a := CofinalFreshAuxCm.bank (ExactAuxProbeInputCm.start auxFin) common
  let b := CofinalFreshAuxCm.bank (ExactAuxProbeInputCm.after p auxFin) common
  let freshInit := CofinalFreshAuxCm.bank (ExactAuxProbeInputCm.start auxStart) common
  let freshReady := CofinalFreshAuxCm.bank (ExactAuxProbeInputCm.after p auxFin) armed
  have hAux := split_auxFromPlan_exec savedTree p hDec
  have hFirst := decode.subrun hAux (m := freshInit) (s := a) (fun _ => rfl) (fun _ => rfl)
    (by
      rintro ((i | (t | u)) | _) none
      · have imp := none.symm.trans (decode.forward i (.inl (.inl i)) rfl); cases imp
      · cases t <;> rfl
      · cases u; rfl
      · rfl)
  have hNum := Wave3GConcreteAuxWideSetupBoundsCm.exactAuxProbeInput_exec p.N
    (CofinalFreshAuxCm.n p) (CofinalFreshAuxCm.cutoff p) (CofinalFreshAuxCm.fuel p) auxFin rfl
  have hSecond := numbers.subrun hNum (m := a) (s := b) (fun _ => rfl) (fun _ => rfl)
    (by
      rintro (i | _) none
      · have imp := none.symm.trans (numbers.forward i (.inl i) rfl); cases imp
      · rfl)
  have hThird : (Order.Control.one (fun (_ : View CofinalFreshAuxCm.Tape Cell) i =>
      match i with | .inr (.inl (.inl (.inl .flag))) => .push (.bit true) | _ => .stay)).Exec
      b freshReady 1 := by
    apply Order.Control.exec
    rintro (i | (((c | s) | m) | e))
    · rfl
    · cases c <;> rfl
    · rfl
    · cases m <;> rfl
    · rfl
  have hWarm : CofinalFreshAuxCm.prepare.Exec freshInit freshReady _ :=
    (hFirst.seq hSecond).seq hThird
  let mid := CofinalGroupedAuxCm.bank freshReady emptyCounts emptyScratch
  have hPre := pre.subrun hWarm (m := splitGroupedStart savedTree p j f) (s := mid)
    (fun _ => rfl) (fun _ => rfl)
    (by
      rintro (i | _) h
      · have imp := h.symm.trans (pre.forward i (.inl i) rfl); cases imp
      · rfl)
  have hCnt := Wave3GConcreteAuxWideSetupBoundsCm.groupedGeometryPorts_exec p.N
    (CofinalGroupedAuxCm.n p) (CofinalGroupedAuxCm.height p) (CofinalGroupedAuxCm.fields p)
  have hSecondG := count.subrun hCnt (m := mid) (s := splitGroupedPrepared savedTree p j f)
    (by rintro (i | i) <;> cases ‹_› <;> rfl)
    (by rintro (i | i) <;> cases ‹_› <;> rfl)
    (by
      rintro (i | (i | i)) off
      · rfl
      · rcases i with (i | i)
        · have imp := off.symm.trans (count.forward (.inl i) (.inr (.inl (.inl i))) rfl); cases imp
        · cases i <;> try rfl
          all_goals
            first
            | have bad := off.symm.trans (count.forward (.inr .decoded) _ rfl); cases bad
            | have bad := off.symm.trans (count.forward (.inr .geometry) _ rfl); cases bad
            | have bad := off.symm.trans (count.forward (.inr .individualCount) _ rfl); cases bad
            | have bad := off.symm.trans (count.forward (.inr .unary) _ rfl); cases bad
      · rfl)
  exact hPre.seq hSecondG

open private boot aux from GroupedAuxSetupFromGeometryCm in
private theorem groupedAuxSetupFromGeometry_opened_compact
    (N index cutoff n h groupsCount size A fuel : ℕ) (w : Stream)
    {s : Store GroupedAuxProbeMountCm.Tape Cell} {bits : List Bool} {paid : ℕ}
    (run : GroupedAuxProbeMountCm.block.Exec
      (GroupedAuxProbeMountCm.start
        (SetupFromGeometryCm.readyBank N n h groupsCount A fuel (WideLiteralFreshSeedCm.actual N n h)) size)
      s bits paid)
    (fair : Draw.Covers w 0 bits) :
    ∃ out, GroupedAuxSetupFromGeometryCm.block.Exec
        (GroupedAuxSetupFromGeometryCm.initial N index cutoff n h groupsCount size A fuel)
        out bits (WideCanonicalSetupFromGeometryCm.price N n h groupsCount + 1 + paid) ∧
      Draw.Covers w 0 bits ∧
      BitYBaseCalls.Coefficients N n (WideLiteralFreshSeedCm.actual N n h) ∧
      out (.inl (.inl (.inl .x))) = Compact.bin N ∧
      out (.inl (.inl (.inl .j))) = Compact.bin index ∧
      out (.inl (.inl (.inl .f))) = Compact.bin cutoff ∧
      ∀ i, out (GroupedAuxSetupFromGeometryCm.auxPort i) = s i := by
  obtain ⟨coeff, formed⟩ := WideCanonicalSetupFromGeometryCm.exec N index cutoff n h groupsCount A fuel
  let u := WideActualFreshSetupGeometryCm.closure N n h
  let data := FreshSetupPacketCm.payload N n h groupsCount u
  let header := ScanReader.buffer (FreshAddressTapeCm.header N h) []
  let seed := AddressPoolCm.seed N n u
  let publicState := FreshSetupBootCm.configured N index cutoff data false
  let mid := tape (.pair header seed)
  let countCell := Compact.bin groupsCount
  let armed := GroupedAuxSetupFromGeometryCm.store
    (FreshSetupEntryCm.bank publicState
      (SetupFromGeometryCm.readyBank N n h groupsCount A fuel (WideLiteralFreshSeedCm.actual N n h)) mid countCell)
    (GroupedAuxSetupFromGeometryCm.groupScratch size)
  let out := GroupedAuxSetupFromGeometryCm.store
    (FreshSetupEntryCm.bank publicState (fun i => s (.inl (.inl i))) mid countCell)
    (Sum.elim (fun i => s (.inl (.inr i))) (fun i => s (.inr i)))
  have front := boot.subrun formed
    (m := GroupedAuxSetupFromGeometryCm.initial N index cutoff n h groupsCount size A fuel) (s := armed)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) off <;> first | rfl | cases off)
  have second := aux.drawRun run (m := armed) (s := out)
    (by rintro ((_ | _) | _) <;> rfl) (by rintro ((_ | _) | _) <;> rfl)
    (by rintro (((_ | _) | j) | (_ | _)) off <;> first | rfl | (cases j <;> rfl) | cases off)
  have executed : GroupedAuxSetupFromGeometryCm.block.Exec
      (GroupedAuxSetupFromGeometryCm.initial N index cutoff n h groupsCount size A fuel) out bits
      (WideCanonicalSetupFromGeometryCm.price N n h groupsCount + 1 + paid) := by
    simpa only [GroupedAuxSetupFromGeometryCm.block, List.nil_append] using front.draw.seq second
  exact ⟨out, executed, fair, coeff, rfl, rfl, rfl, by rintro ((_ | _) | _) <;> rfl⟩

set_option maxHeartbeats 1600000 in
/-- Rate-bounded split `CofinalGroupedAuxCm.block.Exec` (exact analogue of
`Wave3GConcreteAuxWideSetupBoundsCm.grouped_setup_rate_bounded` starting from
`splitGroupedStart savedTree p j f` and preserving `.saved = tape savedTree` and
`.bands = tape (CofinalAuxInputCm.output p).left`!). -/
theorem split_grouped_setup_rate_bounded {X : ℕ → Type}
    (savedTree : ∀ N, X N → T)
    (p : ∀ N, X N → CofinalGroupedAuxCm.Plan) (sameN : ∀ N x, (p N x).N = N)
    (savedWidth : Rate 0 (fun N x => width (savedTree N x)))
    (planWidth : Rate 0 (fun N x => width (CofinalAuxInputCm.input (p N x))))
    (fieldsRate : Rate (13 / 100) (fun N x => CofinalGroupedAuxCm.fields (p N x)))
    (exp : ℕ)
    (hDec : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (TreeIO.body CofinalAuxInputCm.program).Exec
        (state (savedTree N x) true)
        (state (CofinalAuxInputCm.output (p N x)) true)
        (TreeIO.bill CofinalAuxInputCm.program (savedTree N x)
          (CofinalAuxInputCm.output (p N x)) true ((width (savedTree N x) + 2) ^ exp + 2)))
    (j f : Cost X) (w : ∀ N, X N → Stream)
    (m : Cost X) (hm : Rate (13 / 100) m)
    (outs : ∀ N (x : X N), List (Outcome N (Accepted (CofinalGroupedAuxCm.n (p N x)))))
    (rows : ∀ N, X N → List T)
    (P : ∀ N (x : X N), FieldSlot (m N x) → Proposal N (CofinalGroupedAuxCm.n (p N x)))
    (ok : Correct)
    (hBudgets : Stage1ProbeBudgets (fun N x => CofinalGroupedAuxCm.cutoff (p N x))
      (fun N x => CofinalGroupedAuxCm.n (p N x)) m P ok outs)
    (fieldCoins : ∀ N, X N → List Bool) (fieldWork : Cost X)
    (hFieldWork : Rate (15 / 8) fieldWork)
    (hCells : Rate (13 / 100) (fun N x => width (AcceptedFieldArchiveCm.cells (rows N x))))
    (hTrace : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      let n := CofinalGroupedAuxCm.n (p N x)
      let h := CofinalGroupedAuxCm.height (p N x)
      let header := tape (ScanReader.buffer (FreshAddressTapeCm.header N h) [])
      let seed := AddressPoolCm.seed N n (WideActualFreshSetupGeometryCm.closure N n h)
      let retained := FieldArchiveDecodeCm.archive ((rows N x).map fun y => .pair y .nil)
      GroupedAuxPoolCm.Trace header (tape seed) (CofinalGroupedAuxCm.fields (p N x))
        (GroupedAuxNumeralsCm.groups N) [] retained (w N x) (fieldCoins N x) (fieldWork N x))
    (hValid : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      List.Forall₂ (OutcomeR N (Strong (CofinalGroupedAuxCm.n (p N x)))) (outs N x) (rows N x))
    (hLen : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (rows N x).length ≤ GroupedAuxNumeralsCm.groups N * CofinalGroupedAuxCm.fields (p N x))
    (hNonempty : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (AcceptedFieldArchiveCm.accepted (outs N x)).length = m N x + 1)
    (hCoeff : ∀ᶠ N : ℕ in atTop, ∀ x : X N, ∀ i t, ((P N x i).form t).natAbs ≤ N) :
    ∃ fee : Cost X, Rate (15 / 8) fee ∧
      ∀ᶠ N : ℕ in atTop, ∀ x : X N,
        let n := CofinalGroupedAuxCm.n (p N x)
        let h := CofinalGroupedAuxCm.height (p N x)
        let built := WideLiteralFreshSeedCm.actual N n h
        let retained := FieldArchiveDecodeCm.archive ((rows N x).map fun y => .pair y .nil)
        let word := BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel N)
          (Fair.drop (fieldCoins N x).length (w N x))
        ∃ out : Store CofinalGroupedAuxCm.Carrier Cell,
          ∃ s : Store GroupedAuxProbeMountCm.Tape Cell,
          ∃ book tail,
          CofinalGroupedAuxCm.block.Exec (splitGroupedStart (savedTree N x) (p N x) (j N x) (f N x))
            out (fieldCoins N x ++ word) (fee N x) ∧
          Draw.Covers (w N x) 0 (fieldCoins N x ++ word) ∧
          BitYBaseCalls.Coefficients N n built ∧
          out (.inl (.inl (.inl (.inl .saved)))) = tape (savedTree N x) ∧
          out (.inl (.inl (.inl (.inl .bands)))) = tape (CofinalAuxInputCm.output (p N x)).left ∧
          out (.inl (FreshAuxAfterMainCm.auxPublic .x)) = Compact.bin N ∧
          out (.inl (FreshAuxAfterMainCm.auxPublic .j)) = Compact.bin (j N x) ∧
          out (.inl (FreshAuxAfterMainCm.auxPublic .f)) = Compact.bin (f N x) ∧
          (∀ i, out (CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort i)) = s i) ∧
          s (GroupedAuxProbeMountCm.basePort (.inr none)) = retained ∧
          (FreshProbeTapeCm.reader (P N x) ok).read word = some (book, tail) ∧
          (∀ i, s (GroupedAuxProbeMountCm.basePort (.inl (.inl i))) =
            ScanReader.state word (Wave3GCompactProbeMount.encoded (P N x) book) false i) ∧
          s (GroupedAuxProbeMountCm.basePort (.inl (.inr (some false)))) =
            tape (ScanReader.buffer (SharedSlotTapeCm.header N n 0 0
              (WideActualFreshSetupGeometryCm.closure N n h)) []) := by
  let decWork : Cost X := fun N x =>
    TreeIO.bill CofinalAuxInputCm.program (savedTree N x)
      (CofinalAuxInputCm.output (p N x)) true ((width (savedTree N x) + 2) ^ exp + 2)
  let slots : Cost X := fun N x => GroupedAuxNumeralsCm.groups N * CofinalGroupedAuxCm.fields (p N x)
  let fee : Cost X := fun N x =>
    let n := CofinalGroupedAuxCm.n (p N x)
    let h := CofinalGroupedAuxCm.height (p N x)
    let A := CofinalGroupedAuxCm.cutoff (p N x)
    let fuel := FixedCompactProbeBudgetCm.fuel N
    let headerLen := (tape (ScanReader.buffer (FreshAddressTapeCm.header N h) [])).length
    let cellW := width (AcceptedFieldArchiveCm.cells (rows N x))
    let probeWork := ((headerLen + 2 + 1 + (3 * cellW + 4)) + 1 +
      FreshAuxProbeMountCm.wrapFee (AddressPoolCm.seed N n (WideActualFreshSetupGeometryCm.closure N n h))) + 1 +
      Wave3GConcreteAuxWideSetupBoundsCm.compactProbeCap N n (m N x) A
        (hBudgets.L N x) (hBudgets.B N x) (hBudgets.H N x) (slots N x) cellW 1 fuel
    let auxWork := fieldWork N x + 1 + 1 + (probeWork + 2)
    splitGroupedPreparePrice (savedTree N x) (p N x) (decWork N x) + 1 +
      (WideCanonicalSetupFromGeometryCm.price N n h (GroupedAuxNumeralsCm.groups N) + 1 + auxWork)
  -- Rate 0 for `CofinalAuxInputCm.output (p N x)` width & `splitGroupedPreparePrice`
  have hBasePrep := Wave3GConcreteAuxWideSetupBoundsCm.groupedPrepare_rate p sameN planWidth fieldsRate
  have hOutW : Rate 0 (fun N x => width (CofinalAuxInputCm.output (p N x))) := by
    have hDeg0 : Rate 0 (fun N x => CofinalGroupedAuxCm.n (p N x)) := by
      apply Rate.bits.mono
      filter_upwards [eventually_gt_atTop (0 : ℕ),
        NativeProbeActualMetadata.degree_half_eventually (δ := Coppersmith.kappa_u)
          (by linarith only [Coppersmith.kappa_u_bounds.1])] with N hpos hhalf
      intro x
      change Wave3GExactAuxDegree.degree (p N x).N - 2 ≤ N.size
      rw [sameN N x, Wave3GExactAuxDegree.exact N hpos]
      omega
    have hHeight0 : Rate 0 (fun N x => (CofinalGroupedAuxCm.height (p N x)).size) := by
      apply Rate.bits.mono
      exact Eventually.of_forall fun N x => by
        have hpos : 0 < Wave3GExactAuxDegree.degree (p N x).N := by
          unfold Wave3GExactAuxDegree.degree; omega
        have hle : (ExactAuxDegreeMountCm.height (p N x).numeric) ^
            Wave3GExactAuxDegree.degree (p N x).N ≤ (p N x).N := by
          have ex := ExactAuxDegreeMountCm.exact (p N x).numeric
          rw [ex.2]; unfold AuxiliaryPrintedScales.height; rw [← ex.1]
          have h0 : 0 ≤ ((p N x).N : ℝ) := Nat.cast_nonneg _
          have hfl : (⌊((p N x).N : ℝ) ^ (1 / (Wave3GExactAuxDegree.degree (p N x).N : ℝ))⌋₊ : ℝ) ≤
              ((p N x).N : ℝ) ^ (1 / (Wave3GExactAuxDegree.degree (p N x).N : ℝ)) :=
            Nat.floor_le (Real.rpow_nonneg h0 _)
          have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl (Wave3GExactAuxDegree.degree (p N x).N)
          rw [← Real.rpow_natCast (((p N x).N : ℝ) ^ _), ← Real.rpow_mul h0,
            one_div_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne'), Real.rpow_one] at hp
          exact_mod_cast hp
        have hleN : ExactAuxDegreeMountCm.height (p N x).numeric ≤ N := by
          have hle' : ExactAuxDegreeMountCm.height (p N x).numeric ≤ (p N x).N := by
            by_cases hz : ExactAuxDegreeMountCm.height (p N x).numeric = 0
            · rw [hz]; exact Nat.zero_le _
            · exact (Nat.le_self_pow hpos.ne' _).trans hle
          rwa [sameN N x] at hle'
        exact Nat.size_le_size hleN
    have hCut0 : Rate 0 (fun N x => (CofinalGroupedAuxCm.cutoff (p N x)).size) :=
      Rate.c (1 : ℕ).size
    have hFuel0 : Rate (X := X) 0 (fun N _ => (FixedCompactProbeBudgetCm.fuel N).size) := by
      have hTB : Rate (X := X) 0 (fun N _ => FifthWindowCase.timeBits N) := by
        apply (Rate.bits.pow 2).mono
        filter_upwards [NativeProbeActualMetadata.degree_half_eventually (δ := 83 / 100)
          (by norm_num)] with N deg _
        unfold FifthWindowCase.timeBits FifthWindowCase.mainDegree
        rw [pow_two]
        exact Nat.mul_le_mul (by omega) (Nat.size_le.mpr Nat.lt_two_pow_self)
      apply (((Rate.c 4).left hTB).add (Rate.c 1)).mono
      exact Eventually.of_forall fun N _ => by
        unfold FixedCompactProbeBudgetCm.fuel ScheduledThresholdCm.cutoff
        rw [Nat.size_pow]
        have := ScheduledThresholdCm.exponent_le N 5 8 (by decide) (by decide)
        omega
    have hFld0 : Rate 0 (fun N x => (CofinalGroupedAuxCm.fields (p N x)).size) :=
      fieldsRate.size
    have hSpecs0 : Rate 0 (fun N x => width (ScaleBandPlanCm.specs (p N x).bands)) := by
      apply planWidth.mono
      exact Eventually.of_forall fun N x => by
        have wR : ∀ a b : T, width b ≤ width (.pair a b) := fun a b => by
          rw [TreeIO.pair_width]; omega
        unfold CofinalAuxInputCm.input ProbePlanNumbersCm.saved EnumeratedScheduleCm.packet
          EnumeratedFreshNumericCm.plan ProbePlanNumbersCm.rest CofinalAuxInputCm.Plan.main
          MainPrivatePlanCm.query PrivateThenSetupCm.withPrivate CofinalAuxInputCm.Plan.tail
          CofinalAuxInputCm.Plan.auxiliary
        exact (wR _ _).trans ((wR _ _).trans ((wR _ _).trans ((wR _ _).trans
          ((wR _ _).trans ((wR _ _).trans (wR _ _))))))
    have numW (f : Cost X) (hf : Rate 0 (fun N x => (f N x).size)) :
        Rate 0 (fun N x => width (num (f N x))) :=
      (((Rate.c 4).left hf).add (Rate.c 1)).mono (Eventually.of_forall fun _ _ => Genus.width_num _)
    have pairW (a b : ∀ N, X N → T) (ha : Rate 0 (fun N x => width (a N x)))
        (hb : Rate 0 (fun N x => width (b N x))) :
        Rate 0 (fun N x => width (.pair (a N x) (b N x))) := by
      simpa only [TreeIO.pair_width] using (ha.add hb).add (Rate.c 1)
    have hNnum : Rate 0 (fun N (x : X N) => width (num (p N x).N)) := by
      simpa only [sameN] using numW (fun N _ => N) Rate.bits
    have hPkt0 : Rate 0 (fun N x => width (ExactAuxDegreeMountCm.packet (p N x).numeric)) := by
      unfold ExactAuxDegreeMountCm.packet
      exact pairW _ _ hNnum (pairW _ _ (numW _ hDeg0.size) (pairW _ _ (numW _ hHeight0) (numW _ hFld0)))
    have hPrb0 : Rate 0 (fun N x => width (ProbePreparationPortsCm.packet (p N x).N
        (Wave3GExactAuxDegree.degree (p N x).N - 2) 1
        (FixedCompactProbeBudgetCm.fuel (p N x).N))) := by
      unfold ProbePreparationPortsCm.packet
      exact pairW _ _ hNnum (pairW _ _ (numW _ hDeg0.size) (pairW _ _ (numW _ hCut0)
        (by simpa only [sameN] using numW _ hFuel0)))
    exact pairW _ _ (pairW _ _ hPkt0 hSpecs0) hPrb0
  have hDecRate : Rate 0 decWork := by
    have hStep : Rate 0 (fun N x => (width (savedTree N x) + 2) ^ exp + 2) :=
      ((savedWidth.add (Rate.c 2)).pow exp).add (Rate.c 2)
    apply ((((savedWidth.add hOutW).add hStep).add (Rate.c 2)).pow
      (TreeIO.each CofinalAuxInputCm.program).choose).mono
    exact Eventually.of_forall fun N x =>
      (Nat.le_add_right _ 2).trans ((TreeIO.each CofinalAuxInputCm.program).choose_spec
        (savedTree N x) (CofinalAuxInputCm.output (p N x)) true _)
  have hSplitPrepRate : Rate (5 / 8) (fun N x =>
      splitGroupedPreparePrice (savedTree N x) (p N x) (decWork N x)) := by
    have hDiff : Rate 0 (fun N x =>
        Wave3GConcreteAuxWideSetupBoundsCm.decodeWithPrice (savedTree N x) (decWork N x)) := by
      apply ((((Rate.c 3).left savedWidth).add (Rate.c 20)).add hDecRate).mono
      exact Eventually.of_forall fun N x => by
        unfold Wave3GConcreteAuxWideSetupBoundsCm.decodeWithPrice
        omega
    apply (hBasePrep.add (hDiff.widen (by norm_num : (0 : ℝ) ≤ 5 / 8))).mono
    exact Eventually.of_forall fun N x => by
      unfold splitGroupedPreparePrice
        Wave3GConcreteAuxWideSetupBoundsCm.groupedPreparePrice
        Wave3GConcreteAuxWideSetupBoundsCm.freshAuxPreparePrice
        Wave3GConcreteAuxWideSetupBoundsCm.auxFromPlanPrice
      dsimp only
      omega
  -- Now finish identically to `grouped_setup_rate_bounded`
  have hLev : Rate 0 (fun N x => CofinalGroupedAuxCm.n (p N x)) := by
    apply Rate.bits.mono
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      NativeProbeActualMetadata.degree_half_eventually (δ := Coppersmith.kappa_u)
        (by linarith only [Coppersmith.kappa_u_bounds.1])] with N hpos hhalf
    intro x
    change Wave3GExactAuxDegree.degree (p N x).N - 2 ≤ N.size
    rw [sameN N x, Wave3GExactAuxDegree.exact N hpos]
    omega
  have hFeeBit : Rate 0 (fun N x => BitYBinary.fee (CofinalGroupedAuxCm.n (p N x) + 2)) := by
    apply (BitYBinary.fee_rate (X := X) (δ := Coppersmith.kappa_u)
      (by linarith only [Coppersmith.kappa_u_bounds.1])).mono
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hpos
    intro x
    have h3 : 3 ≤ Wave3GExactAuxDegree.degree N := by unfold Wave3GExactAuxDegree.degree; omega
    have heq : CofinalGroupedAuxCm.n (p N x) + 2 = ActualFieldDegree.degree Coppersmith.kappa_u N := by
      change Wave3GExactAuxDegree.degree (p N x).N - 2 + 2 = _
      rw [sameN N x, ← Wave3GExactAuxDegree.exact N hpos]; omega
    rw [heq]
  have hHeight : Rate 0 (fun N x => (CofinalGroupedAuxCm.height (p N x)).size) := by
    apply Rate.bits.mono
    exact Eventually.of_forall fun N x => by
      have hpos : 0 < Wave3GExactAuxDegree.degree (p N x).N := by
        unfold Wave3GExactAuxDegree.degree; omega
      have hle : (ExactAuxDegreeMountCm.height (p N x).numeric) ^
          Wave3GExactAuxDegree.degree (p N x).N ≤ (p N x).N := by
        have ex := ExactAuxDegreeMountCm.exact (p N x).numeric
        rw [ex.2]; unfold AuxiliaryPrintedScales.height; rw [← ex.1]
        have h0 : 0 ≤ ((p N x).N : ℝ) := Nat.cast_nonneg _
        have hfl : (⌊((p N x).N : ℝ) ^ (1 / (Wave3GExactAuxDegree.degree (p N x).N : ℝ))⌋₊ : ℝ) ≤
            ((p N x).N : ℝ) ^ (1 / (Wave3GExactAuxDegree.degree (p N x).N : ℝ)) :=
          Nat.floor_le (Real.rpow_nonneg h0 _)
        have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl (Wave3GExactAuxDegree.degree (p N x).N)
        rw [← Real.rpow_natCast (((p N x).N : ℝ) ^ _), ← Real.rpow_mul h0,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne'), Real.rpow_one] at hp
        exact_mod_cast hp
      have hleN : ExactAuxDegreeMountCm.height (p N x).numeric ≤ N := by
        have hle' : ExactAuxDegreeMountCm.height (p N x).numeric ≤ (p N x).N := by
          by_cases hz : ExactAuxDegreeMountCm.height (p N x).numeric = 0
          · rw [hz]; exact Nat.zero_le _
          · exact (Nat.le_self_pow hpos.ne' _).trans hle
        rwa [sameN N x] at hle'
      exact Nat.size_le_size hleN
  have hCut : Rate 0 (fun N x => (CofinalGroupedAuxCm.cutoff (p N x)).size) :=
    Rate.c (1 : ℕ).size
  have hGroups : Rate (X := X) 0 (fun N _ => GroupedAuxNumeralsCm.groups N) :=
    (Rate.c 8).left (Rate.bits (X := X))
  have hSlots : Rate (13 / 100) slots := hGroups.left fieldsRate
  have hFeeRate : Rate (15 / 8) fee := by
    have hPrep := hSplitPrepRate.widen (by norm_num : (5 / 8 : ℝ) ≤ 15 / 8)
    have hCanon := (Wave3GConcreteAuxWideSetupBoundsCm.canonicalSetup_price_rate0
      hLev hFeeBit hHeight hGroups).widen (by norm_num : (0 : ℝ) ≤ 15 / 8)
    have hHdrLen : Rate 0 (fun N x => (tape (ScanReader.buffer
        (FreshAddressTapeCm.header N (CofinalGroupedAuxCm.height (p N x))) [])).length) := by
      have wPay := WideActualFreshSetupGeometryCm.rate hLev hHeight
      apply wPay.mono
      exact Eventually.of_forall fun N x => by
        rw [TreeIO.tape_len]
        have hwl : ∀ a b : T, width a ≤ width (.pair a b) := fun a b => by
          rw [TreeIO.pair_width]; omega
        exact hwl _ _
    have hCompact := Wave3GConcreteAuxWideSetupBoundsCm.compactProbeCap_rate (X := X)
      hLev.size hm hCut hBudgets.hL hBudgets.hB hBudgets.hH hSlots hCells (Rate.c 1)
    have hWrap : Rate 0 (fun N x => FreshAuxProbeMountCm.wrapFee
        (AddressPoolCm.seed N (CofinalGroupedAuxCm.n (p N x))
          (WideActualFreshSetupGeometryCm.closure N (CofinalGroupedAuxCm.n (p N x))
            (CofinalGroupedAuxCm.height (p N x))))) :=
      Wave3GConcreteAuxWideSetupBoundsCm.wrapFee_rate0 hLev hHeight
    have c15 (c0 : ℕ) : Rate (X := X) (15 / 8) (fun _ _ => c0) := (Rate.c c0).widen (by norm_num)
    have hProbe : Rate (15 / 8) (fun N x =>
        (((tape (ScanReader.buffer (FreshAddressTapeCm.header N (CofinalGroupedAuxCm.height (p N x))) [])).length +
          2 + 1 + (3 * width (AcceptedFieldArchiveCm.cells (rows N x)) + 4)) + 1 +
          FreshAuxProbeMountCm.wrapFee (AddressPoolCm.seed N (CofinalGroupedAuxCm.n (p N x))
            (WideActualFreshSetupGeometryCm.closure N (CofinalGroupedAuxCm.n (p N x))
              (CofinalGroupedAuxCm.height (p N x))))) + 1 +
        Wave3GConcreteAuxWideSetupBoundsCm.compactProbeCap N (CofinalGroupedAuxCm.n (p N x)) (m N x)
          (CofinalGroupedAuxCm.cutoff (p N x)) (hBudgets.L N x) (hBudgets.B N x) (hBudgets.H N x)
          (slots N x) (width (AcceptedFieldArchiveCm.cells (rows N x))) 1
          (FixedCompactProbeBudgetCm.fuel N)) :=
      ((((((((hHdrLen.widen (by norm_num)).add (c15 2)).add (c15 1)).add
        (((Rate.c 3).left (hCells.widen (by norm_num))).add (c15 4))).add (c15 1)).add
        (hWrap.widen (by norm_num))).add (c15 1)).add hCompact)
    have hAux : Rate (15 / 8) (fun N x => fieldWork N x + 1 + 1 +
        ((((tape (ScanReader.buffer (FreshAddressTapeCm.header N (CofinalGroupedAuxCm.height (p N x))) [])).length +
          2 + 1 + (3 * width (AcceptedFieldArchiveCm.cells (rows N x)) + 4)) + 1 +
          FreshAuxProbeMountCm.wrapFee (AddressPoolCm.seed N (CofinalGroupedAuxCm.n (p N x))
            (WideActualFreshSetupGeometryCm.closure N (CofinalGroupedAuxCm.n (p N x))
              (CofinalGroupedAuxCm.height (p N x))))) + 1 +
        Wave3GConcreteAuxWideSetupBoundsCm.compactProbeCap N (CofinalGroupedAuxCm.n (p N x)) (m N x)
          (CofinalGroupedAuxCm.cutoff (p N x)) (hBudgets.L N x) (hBudgets.B N x) (hBudgets.H N x)
          (slots N x) (width (AcceptedFieldArchiveCm.cells (rows N x))) 1
          (FixedCompactProbeBudgetCm.fuel N) + 2)) :=
      ((hFieldWork.add (c15 1)).add (c15 1)).add (hProbe.add (c15 2))
    exact (hPrep.add (c15 1)).add ((hCanon.add (c15 1)).add hAux)
  refine ⟨fee, hFeeRate, ?_⟩
  have hEnough := FixedCompactProbeBudgetCm.enough
    (Wave3GConcreteAuxWideSetupBoundsCm.cap_rate_62 hm hBudgets.hL hBudgets.hB hBudgets.hH)
  have hk_pos : (0 : ℝ) < Coppersmith.kappa_u := by linarith only [Coppersmith.kappa_u_bounds.1]
  filter_upwards [eventually_ge_atTop (2 ^ 100),
    NativeProbeActualMetadata.degree_half_eventually hk_pos.le,
    hDec, hEnough, hTrace, hValid, hLen, hNonempty,
    hBudgets.hTables, hBudgets.hFees, hBudgets.hSource, hCoeff] with
    N hNbig hHalf hDecN hEn hTr hVal hL1 hNE hTab hFe hSrc hCo
  intro x
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hNbig
  have hBig64 : 64 ≤ N.size := by
    by_contra hlt
    have hlt' : N.size < 64 := Nat.lt_of_not_le hlt
    have h1 : N < 2 ^ N.size := Nat.lt_size_self N
    have h2 : 2 ^ N.size ≤ 2 ^ 100 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hDeg2 : 2 * (CofinalGroupedAuxCm.n (p N x) + 2) ≤ N.size := by
    have h3 : 3 ≤ Wave3GExactAuxDegree.degree N := by unfold Wave3GExactAuxDegree.degree; omega
    have heq : CofinalGroupedAuxCm.n (p N x) + 2 = Wave3GExactAuxDegree.degree N := by
      change Wave3GExactAuxDegree.degree (p N x).N - 2 + 2 = _
      rw [sameN N x]; omega
    rw [heq, Wave3GExactAuxDegree.exact N hNpos]
    exact hHalf
  let n := CofinalGroupedAuxCm.n (p N x)
  let h := CofinalGroupedAuxCm.height (p N x)
  let A := CofinalGroupedAuxCm.cutoff (p N x)
  let cnt := CofinalGroupedAuxCm.fields (p N x)
  let grps := GroupedAuxNumeralsCm.groups N
  let fuel := FixedCompactProbeBudgetCm.fuel N
  let built := WideLiteralFreshSeedCm.actual N n h
  let u := WideActualFreshSetupGeometryCm.closure N n h
  let header := tape (ScanReader.buffer (FreshAddressTapeCm.header N h) [])
  let seed := AddressPoolCm.seed N n u
  let retained := FieldArchiveDecodeCm.archive ((rows N x).map fun y => .pair y .nil)
  let suffix := Fair.drop (fieldCoins N x).length (w N x)
  let word := BitZFair.readPrefix fuel suffix
  obtain ⟨book, tail, hRead, hProbeCov, hCompactExec⟩ :=
    Wave3GConcreteAuxWideSetupBoundsCm.wide_fixed_probe_archive_bounded
      (P N x) (fun i => (P N x i).form) (fun _ => rfl)
      (fun i => numbers (P N x i) (LateUniformProbeFamily.width N)) (fun _ => rfl) ok A
      suffix [.bit true] (hVal x) (hL1 x) (hNE x) (hTab x) (hFe x) (hSrc x) hBig64 hDeg2 (hCo x)
      fuel (hEn x)
  have hProbeExec := WideProbeSavedRowCm.probe header retained (ProbeBookEntryCm.inputPrefix N n A)
    [.bit true] seed fuel hCompactExec
  have hRetNonempty : retained ≠ [] := by
    have hne : rows N x ≠ [] := by
      intro hnil
      have h1 := (hVal x).length_eq
      rw [hnil, List.length_nil] at h1
      have h2 : outs N x = [] := List.eq_nil_of_length_eq_zero h1
      have h3 := hNE x
      rw [h2] at h3
      simp [AcceptedFieldArchiveCm.accepted] at h3
    cases hrow : rows N x with
    | nil => exact (hne hrow).elim
    | cons r rs =>
      intro hemp
      have hl := congrArg List.length hemp
      simp only [retained, hrow, List.map_cons, FieldArchiveDecodeCm.archive, List.flatMap_cons,
        List.length_append, TreeIO.tape_len, TreeIO.pair_width, TreeIO.nil_width, List.length_nil] at hl
      omega
  rw [← Wave3GConcreteAuxWideSetupBoundsCm.grouped_fieldState_eq header
    (ProbeBookEntryCm.inputPrefix N n A) [.bit true] retained seed grps cnt fuel] at hProbeExec
  obtain ⟨hAuxExec, hAuxCov, hAuxPres⟩ := GroupedAuxProbeMountCm.continued
    (SetupFromGeometryCm.readyBank N n h grps A fuel built) rfl rfl rfl rfl (hTr x) hRetNonempty
    hProbeExec hProbeCov
  obtain ⟨next, hGrpExec, hGrpCov, hCoeffBuilt, hGrpX, hGrpJ, hGrpF, hBook⟩ :=
    groupedAuxSetupFromGeometry_opened_compact
      N (j N x) (f N x) n h grps cnt A fuel (w N x) hAuxExec hAuxCov
  have hPre := splitGroupedPrepare_exec (savedTree N x) (p N x) (j N x) (f N x) (hDecN x)
  let ready := splitGroupedPrepared (savedTree N x) (p N x) (j N x) (f N x)
  let final := overlay run ready next
  have hSame : (p N x).N = N := sameN N x
  have hConn : ∀ i, GroupedAuxSetupFromGeometryCm.initial N (j N x) (f N x) n h grps cnt A fuel i =
      ready (CofinalGroupedAuxCm.openPort i) := by
    have hc := splitGroupedPrepared_connected (savedTree N x) (p N x) (j N x) (f N x)
    simpa only [hSame, n, h, grps, cnt, A, fuel, CofinalGroupedAuxCm.fuel, CofinalFreshAuxCm.fuel,
      ExactAuxProbeInputCm.fuel] using hc
  have hMounted := drawSub run CofinalGroupedAuxCm.openPort (fun _ => rfl) hGrpExec hConn
  have hWhole := hPre.draw.seq hMounted
  rw [List.nil_append] at hWhole
  have hOffSaved : run.fromSlot (.inl (.inl (.inl (.inl .saved)))) = none := by
    apply injection_off
    rintro (((c | (s | (_ | b))) | mid) | (_ | u)) same
    · cases c <;> cases same
    · cases same
    · cases same
    · cases b <;> cases same
    · cases mid <;> cases same
    · cases same
    · cases same
  have hOffBands : run.fromSlot (.inl (.inl (.inl (.inl .bands)))) = none := by
    apply injection_off
    rintro (((c | (s | (_ | b))) | mid) | (_ | u)) same
    · cases c <;> cases same
    · cases same
    · cases same
    · cases b <;> cases same
    · cases mid <;> cases same
    · cases same
    · cases same
  have hRetLen : retained.length ≤ width (AcceptedFieldArchiveCm.cells (rows N x)) :=
    Wave3GConcreteAuxWideSetupBoundsCm.archive_length_le_cells (rows N x)
  refine ⟨final, _, book, tail, hWhole.mono ?_, hGrpCov, hCoeffBuilt,
    (overlay_off run ready next hOffSaved).trans rfl,
    (overlay_off run ready next hOffBands).trans rfl,
    (overlay_at run ready next (i := .inl (.inl (.inl .x))) rfl).trans hGrpX,
    (overlay_at run ready next (i := .inl (.inl (.inl .j))) rfl).trans hGrpJ,
    (overlay_at run ready next (i := .inl (.inl (.inl .f))) rfl).trans hGrpF,
    fun i => (overlay_at run ready next (i := GroupedAuxSetupFromGeometryCm.auxPort i) rfl).trans (hBook i),
    (hAuxPres (.inr none)).trans rfl, hRead,
    fun i => (hAuxPres (.inl (.inl i))).trans rfl,
    ((hAuxPres (.inl (.inr (some false)))).trans (WideProbeSavedRowCm.output_header _ _ _)).trans
      (congrArg tape (FreshAuxProbeMountCm.wrapSeedValue_seed N n u))⟩
  dsimp only [decWork, fee, slots, n, h, A, cnt, grps, fuel, header, seed, u]
  have hfl : ([Cell.bit true] : List Cell).length = 1 := rfl
  rw [hfl]
  omega

/-! #### Helper lemmas for `main_settled_read_rate0` -/

theorem width_num_rate0 {X : ℕ → Type} {f : Cost X} (hf : Rate 0 (fun N x => (f N x).size)) :
    Rate 0 (fun N x => width (num (f N x))) :=
  (((Rate.c 4).left hf).add (Rate.c 1)).mono (Eventually.of_forall fun N x => Genus.width_num (f N x))

theorem width_int_rate0 {X : ℕ → Type} {f : ∀ N, X N → ℤ}
    (hf : Rate 0 (fun N x => (f N x).natAbs.size)) :
    Rate 0 (fun N x => width (integer (f N x))) :=
  (((Rate.c 4).left hf).add (Rate.c 5)).mono
    (Eventually.of_forall fun N x => BitTape.Private.Class.width_int (f N x))

theorem width_pair_rate0 {X : ℕ → Type} {a b : ∀ N, X N → T}
    (ha : Rate 0 (fun N x => width (a N x))) (hb : Rate 0 (fun N x => width (b N x))) :
    Rate 0 (fun N x => width (.pair (a N x) (b N x))) :=
  ((ha.add hb).add (Rate.c 1)).mono
    (Eventually.of_forall fun N x => by rw [TreeIO.pair_width])

private theorem width_denseTree_le (w : SparseBitPolynomial.Word) :
    width (BitYPre.denseTree w) ≤ 14 * w.length + 1 := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    change width (.pair (BitXCode.residue 2 b) (BitYPre.denseTree bs)) ≤ 14 * (bs.length + 1) + 1
    rw [TreeIO.pair_width]
    have hb : width (BitXCode.residue 2 b) ≤ 13 := by
      have hs : b.val.size ≤ (2 : ℕ).size := BitYPre.residue_width (by decide : 0 < 2) b
      have hw : width (BitXCode.residue 2 b) ≤ 4 * b.val.size + 1 := Genus.width_num b.val
      have h2 : (2 : ℕ).size = 2 := by decide
      omega
    omega

theorem width_left_le (t : T) : width t.left ≤ width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b => rw [T.left, TreeIO.pair_width]; omega

theorem width_right_le (t : T) : width t.right ≤ width t := by
  cases t with
  | nil => exact le_rfl
  | pair a b => rw [T.right, TreeIO.pair_width]; omega

private theorem width_slot_le (i : ℕ) (ρ : T) : width (BitYBaseCalls.slot i ρ) ≤ width ρ := by
  unfold BitYBaseCalls.slot
  refine (width_left_le _).trans ?_
  induction i with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (width_right_le _).trans ((width_right_le _).trans ih)

private theorem width_push_le (v p ρ : T) :
    width (BitYSparseCode.push v p ρ) ≤ width v + width p + width ρ + 2 := by
  simp only [BitYSparseCode.push, TreeIO.pair_width]
  omega

private theorem width_put_le (vs : List T) (p ρ : T) :
    width (BitYSeedBuild.put vs p ρ) ≤
      (vs.map TreeIO.width).sum + vs.length * (width p + 2) + width ρ := by
  induction vs generalizing p ρ with
  | nil => simp [BitYSeedBuild.put]
  | cons v vs ih =>
    simp only [BitYSeedBuild.put, List.map_cons, List.sum_cons, List.length_cons]
    have h1 := ih p.right (BitYSparseCode.push v p.right ρ)
    have h2 := width_push_le v p.right ρ
    have h3 : width p.right ≤ width p := width_right_le p
    have h4 : vs.length * (width p.right + 2) ≤ vs.length * (width p + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Explicit `FreshSeedMountCm.callbacks` variant that also exposes a polynomial
upper bound on `width final` in terms of `width u`, `N.size`, `n`, `Q.size`, `r.size`,
and the length of `BitYCorrection.out`. -/
private theorem callbacks_with_width {N n : ℕ} {built : T}
    (seed : BitYBaseCalls.Coefficients N n built) (Q r : ℕ) :
    let u := T.pair (.lam BitYBaseCalls.initBody) (FreshSeedMountCm.config n built)
    ∃ middle final,
      Call u (num Q) middle 1 ∧
      Call middle (num r) final (BitYBaseCalls.initCost N n Q r) ∧
      (∀ i, Call final (num i.val) (integer (baseForm N n Q r i))
        (BitYBaseCalls.fee N n Q r + 60)) ∧
      width final ≤
        6 * width u + 20 * N.size + 40 * Q.size + 40 * r.size + 60 * n +
        14 * (BitYCorrection.out (BitYBaseCalls.request N n Q r .nil)).length +
        8 * width BitYBaseCalls.fixedBody + 8 * width BitYBaseCalls.initBody +
        8 * width YPrograms.code.FifthSourcePairCase.fixed +
        8 * width BitYBaseCalls.digitBody + 8 * width BitYBaseCalls.fixBody +
        12 * width BitYDigit.inside + 8 * width BitYCorrection.access +
        8 * width BitYCorrection.build + 1000 := by
  intro u
  let ρ := FreshSeedMountCm.config n built
  let z := BitYBaseCalls.localEnv BitYBaseCalls.initBody ρ Q r
  have hx : BitYSetup.get ρ 1 = built := rfl
  have hn : BitYSetup.get ρ 4 = num n := rfl
  have a := BitYSparseCode.idx 3 built (env := z) hx
  have b := BitYSparseCode.idx 6 (num n) (env := z) hn
  have d := BitYSparseCode.idx 1 (num Q) (env := z) rfl
  have t := BitYSparseCode.idx 0 (num r) (env := z) rfl
  let fpair := built.right.right.right.right.left
  have val : Within BitYBaseCalls.seedPart z fpair 17 :=
    (Within.app .lam a Within.arg.snd.snd.snd.snd.fst).mono (by omega)
  have cW := Within.app .lam val Within.arg.fst
  have eW := Within.app .lam val Within.arg.snd.fst
  -- Explicit `BaseC` witness for `fpair.left`
  obtain ⟨t1, ht1, deg1, src1⟩ := seed.1
  let e1 := BitYBaseCalls.localEnv BitYBaseCalls.digitBody t1 Q r
  have d1 := BitYSeedBuild.offset_cost (BitYSparseCode.idx 6 (num n) (env := e1) deg1)
  have m1 := BitYSparseCode.idx 7 (num N) (env := e1) src1
  have z1 : Within (.app (.lam (.app BitXCode.ofNatCode (BitYSeedBuild.ix 0)))
      (BitYSeedBuild.ix 7)) e1 (integer N) 30 :=
    (Within.app .lam m1 (Within.app .lam .arg (Within.mk .literal .arg))).mono (by omega)
  have x1 := BitYDigit.curry (BitYSparseCode.idx 1 (num Q) (env := e1) rfl)
    (BitYSparseCode.idx 0 (num r) (env := e1) rfl) d1 z1
  have iW : Within (BitYBaseCalls.partialCall (.fst (BitYSeedBuild.ix 0))) z
      (BitYDigit.capture Q r (n + 2) N e1) (19 + 4 + 2 + BitYBaseCalls.setup n) := by
    rw [ht1] at cW
    refine (Within.app (.app cW d .lam) t x1).mono ?_
    unfold BitYBaseCalls.setup; omega
  -- Explicit `BaseE` witness for `fpair.right.left`
  obtain ⟨t2, ht2, deg2, ws2, base2⟩ := seed.2
  obtain ⟨t3, ht3, deg3, src3⟩ := base2
  let e2 := BitYBaseCalls.localEnv BitYBaseCalls.fixBody t2 Q r
  let e3 := BitYBaseCalls.localEnv BitYBaseCalls.digitBody t3 Q r
  have d2 := BitYSeedBuild.offset_cost (BitYSparseCode.idx 8 (num n) (env := e2) deg2)
  have rq2 := BitYSparseCode.idx 1 (num Q) (env := e2) rfl
  have rr2 := BitYSparseCode.idx 0 (num r) (env := e2) rfl
  have cb2 := BitYSparseCode.idx 3 (BitYBaseCalls.slot 1 t2) (env := e2) rfl
  have d3 := BitYSeedBuild.offset_cost (BitYSparseCode.idx 6 (num n) (env := e3) deg3)
  have m3 := BitYSparseCode.idx 7 (num N) (env := e3) src3
  have z3 : Within (.app (.lam (.app BitXCode.ofNatCode (BitYSeedBuild.ix 0)))
      (BitYSeedBuild.ix 7)) e3 (integer N) 30 :=
    (Within.app .lam m3 (Within.app .lam .arg (Within.mk .literal .arg))).mono (by omega)
  have x3 := BitYDigit.curry (BitYSparseCode.idx 1 (num Q) (env := e3) rfl)
    (BitYSparseCode.idx 0 (num r) (env := e3) rfl) d3 z3
  have comp3 : Within (.app (.app (BitYSeedBuild.ix 3) (BitYSeedBuild.ix 1)) (BitYSeedBuild.ix 0))
      e2 (BitYDigit.capture Q r (n + 2) N e3)
      (8 + 4 + 2 + BitYBaseCalls.setup n) := by
    rw [ht3] at cb2
    refine (Within.app (.app cb2 rq2 .lam) rr2 x3).mono ?_
    unfold BitYBaseCalls.setup; omega
  have xs2 := BitYSparseCode.idx 2 (BitYBinary.enc (BitOrderedBinarySeed.word (n + 2))) (env := e2) ws2
  rw [← BitYCorrection.same] at xs2
  have hCorr := BitYCorrection.counted (BitYBaseCalls.request N n Q r e3) d2 rr2 comp3 xs2
  have eqP : BitYCorrection.price (BitYBaseCalls.request N n Q r e3) =
      BitYCorrection.price (BitYBaseCalls.request N n Q r .nil) := rfl
  rw [eqP] at hCorr
  have jW : Within (BitYBaseCalls.partialCall (.fst (.snd (BitYSeedBuild.ix 0)))) z
      (BitYCorrection.saved (BitYBaseCalls.request N n Q r e3) e2)
      (20 + 4 + 2 + BitYBaseCalls.price N n Q r) := by
    rw [ht2] at eW
    refine (Within.app (.app eW d .lam) t hCorr).mono ?_
    unfold BitYBaseCalls.price BitYBaseCalls.setup; omega
  let middle := T.pair BitYBaseCalls.initBody (.pair (num Q) (.pair (.lam BitYBaseCalls.initBody) ρ))
  let cap1 := BitYDigit.capture Q r (n + 2) N e1
  let sav2 := BitYCorrection.saved (BitYBaseCalls.request N n Q r e3) e2
  let final := BitYBaseCalls.built n Q r cap1 sav2 z
  have hFirst : Call u (num Q) middle 1 := Call.body Within.lam
  have hSecond : Call middle (num r) final (BitYBaseCalls.initCost N n Q r) := by
    apply Call.body
    refine BitYCost.Within.mono (Within.app (Within.app (Within.app (Within.app
      (Within.app .lam b .lam) d .lam) t .lam) iW .lam) jW .lam) ?_
    unfold BitYBaseCalls.initCost; omega
  have hCalls : ∀ i, Call final (num i.val) (integer (baseForm N n Q r i))
      (BitYBaseCalls.fee N n Q r + 60) :=
    BitYBaseCalls.fixed N n Q r e1 e3 e2 z
  -- Width bounds on every subtree of `final`
  have hρu : width ρ ≤ width u := width_right_le u
  have hbu : width built ≤ width u := by
    have : built = ρ.right.right.left := rfl
    rw [this]
    exact (width_left_le _).trans ((width_right_le _).trans ((width_right_le _).trans hρu))
  have hfpu : width fpair ≤ width u := by
    exact (width_left_le _).trans ((width_right_le _).trans ((width_right_le _).trans
      ((width_right_le _).trans ((width_right_le _).trans hbu))))
  have ht1u : width t1 ≤ width u := by
    have : t1 = fpair.left.right := by rw [ht1]; rfl
    rw [this]; exact (width_right_le _).trans ((width_left_le _).trans hfpu)
  have ht2u : width t2 ≤ width u := by
    have : t2 = fpair.right.left.right := by rw [ht2]; rfl
    rw [this]; exact (width_right_le _).trans ((width_left_le _).trans ((width_right_le _).trans hfpu))
  have ht3u : width t3 ≤ width u := by
    have : t3 = (BitYBaseCalls.slot 1 t2).right := by rw [ht3]; rfl
    rw [this]; exact (width_right_le _).trans ((width_slot_le 1 t2).trans ht2u)
  have hqW : width (num Q) ≤ 4 * Q.size + 1 := Genus.width_num Q
  have hrW : width (num r) ≤ 4 * r.size + 1 := Genus.width_num r
  have hnW : width (num n) ≤ 4 * n + 1 :=
    (Genus.width_num n).trans (by have := BitYPre.size_self n; omega)
  have hn2W : width (num (n + 2)) ≤ 4 * (n + 2) + 1 :=
    (Genus.width_num (n + 2)).trans (by have := BitYPre.size_self (n + 2); omega)
  have hNW : width (integer N) ≤ 4 * N.size + 5 := by
    simpa only [Int.natAbs_natCast] using BitTape.Private.Class.width_int (N : ℤ)
  have hWordW : width (BitYPre.denseTree (BitOrderedBinarySeed.word (n + 2))) ≤ 14 * (n + 3) + 1 :=
    (width_denseTree_le _).trans (by have := BitYBinary.bounded (n + 2); omega)
  have hOutEq : (BitYCorrection.out (BitYBaseCalls.request N n Q r e3)).length =
      (BitYCorrection.out (BitYBaseCalls.request N n Q r .nil)).length := rfl
  have hOutW : width (BitYPre.denseTree (BitYCorrection.out (BitYBaseCalls.request N n Q r e3))) ≤
      14 * (BitYCorrection.out (BitYBaseCalls.request N n Q r .nil)).length + 1 := by
    rw [← hOutEq]; exact width_denseTree_le _
  have hTag6 : width (T.tag 6) ≤ 15 := by decide
  have hLoc : ∀ p0 env0, width (BitYBaseCalls.localEnv p0 env0 Q r) ≤
      width (num r) + width (num Q) + 2 * width p0 + width env0 + 20 := by
    intro p0 env0
    unfold BitYBaseCalls.localEnv
    have h1 := width_push_le (num r) p0 (BitYSparseCode.push (num Q) (.lam p0) env0)
    have h2 := width_push_le (num Q) (.lam p0) env0
    have h3 : width (.lam p0) ≤ width p0 + 16 := by
      simp only [T.lam, TreeIO.pair_width]; omega
    omega
  have hCap : ∀ env0, width (BitYDigit.capture Q r (n + 2) N env0) ≤
      width (integer N) + width (num (n + 2)) + width (num r) + width (num Q) +
      5 * width BitYDigit.inside + width env0 + 200 := by
    intro env0
    unfold BitYDigit.capture
    simp only [T.lam, BitYSparseCode.push, TreeIO.pair_width]
    omega
  have hzW : width z ≤ width (num r) + width (num Q) + 2 * width BitYBaseCalls.initBody + width u + 20 :=
    (hLoc _ _).trans (by omega)
  have he1W : width e1 ≤ width (num r) + width (num Q) + 2 * width BitYBaseCalls.digitBody + width u + 20 :=
    (hLoc _ _).trans (by omega)
  have he2W : width e2 ≤ width (num r) + width (num Q) + 2 * width BitYBaseCalls.fixBody + width u + 20 :=
    (hLoc _ _).trans (by omega)
  have he3W : width e3 ≤ width (num r) + width (num Q) + 2 * width BitYBaseCalls.digitBody + width u + 20 :=
    (hLoc _ _).trans (by omega)
  have hcap1W : width cap1 ≤ width (integer N) + width (num (n + 2)) + 2 * width (num r) +
      2 * width (num Q) + 5 * width BitYDigit.inside + 2 * width BitYBaseCalls.digitBody + width u + 220 :=
    (hCap e1).trans (by omega)
  have hcap3W : width (BitYDigit.capture Q r (n + 2) N e3) ≤ width (integer N) + width (num (n + 2)) +
      2 * width (num r) + 2 * width (num Q) + 5 * width BitYDigit.inside +
      2 * width BitYBaseCalls.digitBody + width u + 220 :=
    (hCap e3).trans (by omega)
  have hsav2W : width sav2 ≤ width (BitYPre.denseTree (BitYCorrection.out (BitYBaseCalls.request N n Q r e3))) +
      width (BitYPre.denseTree (BitOrderedBinarySeed.word (n + 2))) +
      width (BitYDigit.capture Q r (n + 2) N e3) + width (num r) + width (num (n + 2)) +
      2 * width BitYCorrection.access + 4 * width BitYCorrection.build + width e2 + 200 := by
    dsimp only [sav2, BitYCorrection.saved, BitYCorrection.env]
    change width (.pair BitYCorrection.access
      (BitYSparseCode.push (BitYPre.denseTree (BitYCorrection.out (BitYBaseCalls.request N n Q r e3)))
        (.lam BitYCorrection.access)
        (BitYSparseCode.push (BitYPre.denseTree (BitOrderedBinarySeed.word (n + 2)))
          BitYCorrection.build
          (BitYSparseCode.push (BitYDigit.capture Q r (n + 2) N e3)
            (.lam BitYCorrection.build)
            (BitYSparseCode.push (num r)
              (.lam (.lam BitYCorrection.build))
              (BitYSparseCode.push (num (n + 2))
                (.lam (.lam (.lam BitYCorrection.build))) e2)))))) ≤ _
    simp only [T.lam, BitYSparseCode.push, TreeIO.pair_width]
    omega
  have hFinalW : width final ≤ width BitYBaseCalls.fixedBody + width (num n) + width (num Q) +
      width (num r) + width cap1 + width sav2 + 5 * width YPrograms.code.FifthSourcePairCase.fixed +
      width z + 15 := by
    dsimp only [final, BitYBaseCalls.built]
    rw [TreeIO.pair_width]
    have hput := width_put_le [num n, num Q, num r, cap1, sav2] YPrograms.code.FifthSourcePairCase.fixed z
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil] at hput
    omega
  refine ⟨middle, final, hFirst, hSecond, hCalls, ?_⟩
  omega

section SingleRowRead

open private add body from AcceptedFieldArchiveCm
open private scanBody acceptedBody from MainSettledFieldCm
open private build_run from MainSettledReadCm
open private archive_run from CompactSourcePlanCm

/-- Single-row `MainSettledReadCm.block.Exec` returning `first := r0.right.left` explicitly,
so `width first ≤ width (AcceptedFieldArchiveCm.cells [r0])` holds immediately. -/
private theorem single_row_read_run {N n m Q r : ℕ}
    (P : FieldSlot m → Proposal N n) (x : LateUniformProbeFamily.Tuple P)
    (σ : ℕ) (s : Store FreshSetupEntryCm.Tape Cell) (extra seed : T)
    {leaf : Accepted n} {r0 : T}
    (h0 : OutcomeR N (Strong n) (.row leaf) r0)
    (archive : s CompactSourcePlanCm.archivePort =
      FieldArchiveDecodeCm.archive ([r0].map fun y => .pair y .nil))
    (headerOnTape : s CompactSourcePlanCm.headerPort =
      tape (RetimedMainNoiseResidentCm.header σ N n Q r seed))
    (book : s CompactSourcePlanCm.bookPort = tape (MainSettledProbeCountCm.raw P x)) :
    let first := r0.right.left
    Strong n leaf first ∧
    width first ≤ width (AcceptedFieldArchiveCm.cells [r0]) ∧
    let out := MainSettledFieldCm.packet N n extra seed first
      (MainSettledProbeCountCm.countPacket (MainSettledProbeCountCm.raw P x)
        (MainSettledProbeCountCm.count P))
    let input := MainSettledFieldCm.input extra
      (RetimedMainNoiseResidentCm.header σ N n Q r seed)
      (MainSettledProbeCountCm.raw P x) (AcceptedFieldArchiveCm.cells [r0])
    MainSettledReadCm.block.Exec (CompactSourcePlanCm.bank s [] [] (tape extra) [])
      (CompactSourcePlanCm.bank s (tape out) [] [] [.bit true])
      (MainSettledReadCm.fee s extra ([r0].map fun y => .pair y .nil) 1
        (MainSettledProbeCountCm.count P) out input) := by
  intro first
  have hStrong : Strong n leaf first := h0.2.1
  have hFirstW : width first ≤ width (AcceptedFieldArchiveCm.cells [r0]) := by
    have h1 : width first ≤ width r0 := (width_left_le _).trans (width_right_le r0)
    have h2 : width r0 ≤ width (AcceptedFieldArchiveCm.cells [r0]) := by
      change width r0 ≤ width (.pair (.pair r0 .nil) .nil)
      simp only [TreeIO.pair_width, TreeIO.nil_width]; omega
    exact h1.trans h2
  -- Single-element `AcceptedFieldArchiveCm.code` call yielding `.pair (num 1) (.pair first .nil)`
  have hNil : Call AcceptedFieldArchiveCm.code (AcceptedFieldArchiveCm.cells [])
      (.pair (num 0) .nil) 5 :=
    Call.body ((Within.arg.no Within.literal).mono (by simp))
  obtain ⟨_, _, eqNil, runNil⟩ := hNil
  cases eqNil
  let ρ0 := TreeIO.frame body (AcceptedFieldArchiveCm.cells [r0]) .nil
  have arg0 : Within .arg ρ0 (AcceptedFieldArchiveCm.cells [r0]) 2 := Within.arg
  have tag0 : Within T.arg.fst.fst.fst ρ0 r0.left 5 := arg0.left.left.fst
  rw [h0.1] at tag0
  have self0 : Within .self ρ0 AcceptedFieldArchiveCm.code 2 := Within.self
  have rec0 := Within.app self0 arg0.right runNil
  let ctx0 := TreeIO.frame add (.pair (num 0) .nil) ρ0
  have old0 : Within .outer ctx0 ρ0 3 := Within.outer
  have row0 : Within T.outer.fst.fst.fst.snd.fst ctx0 first 8 := old0.left.left.left.snd.fst
  have cnt0 : Within T.arg.fst ctx0 (num 0) 3 := Within.arg.left
  have out0 := (BitYPre.succ_apply cnt0).mk (row0.mk Within.arg.right)
  have picked : Call AcceptedFieldArchiveCm.code (AcceptedFieldArchiveCm.cells [r0])
      (.pair (num 1) (.pair first .nil)) (1 * AcceptedFieldArchiveCm.lapFee 1 + 5) :=
    Call.body ((arg0.yes (tag0.yes (tag0.right.no (Within.app Within.lam rec0 out0)))).mono
      (by
        have hs0 : Nat.size 0 = 0 := rfl
        have hs1 : Nat.size 1 = 1 := rfl
        unfold AcceptedFieldArchiveCm.lapFee
        omega))
  -- Now follow `RetimedMainNoiseResidentCm.counted` + `read_run` verbatim
  let data := MainSettledFieldCm.input extra (RetimedMainNoiseResidentCm.header σ N n Q r seed)
    (MainSettledProbeCountCm.raw P x) (AcceptedFieldArchiveCm.cells [r0])
  let ρ := TreeIO.frame scanBody data .nil
  have aW : Within .arg ρ data 2 := .arg
  have projected := picked.run Within.literal aW.right.right.right
  let reply := T.pair (num 1) (.pair first .nil)
  let env := TreeIO.frame acceptedBody reply ρ
  have replyArg : Within .arg env reply 2 := .arg
  have retained : Within T.outer.fst env data 4 := Within.outer.left
  have head := retained.right.left.right
  have probes := (MainSettledProbeCountCm.counted P x).run Within.literal retained.right.right.left
  have exposed := head.right.right.left.mk (head.right.right.right.left.mk
    (head.right.right.right.right.left.mk (replyArg.right.left.mk probes.left)))
  have printed := (retained.left.mk exposed).mk (Within.literal (y := T.bit true))
  have close := replyArg.left.positive (Nat.succ_pos _) printed (a := T.literal (.pair .nil (.bit false)))
  have hCounted : Call MainSettledFieldCm.program data
      (.pair (MainSettledFieldCm.packet N n extra seed first
        (MainSettledProbeCountCm.countPacket (MainSettledProbeCountCm.raw P x)
          (MainSettledProbeCountCm.count P))) (.bit true))
      (MainSettledFieldCm.fee 1 1 (MainSettledProbeCountCm.count P)) :=
    Call.body ((Within.app .lam projected close).mono (by unfold MainSettledFieldCm.fee; omega))
  have decodedRows := CompactSourcePlanCm.decode_valid ([r0].map fun y => .pair y .nil)
  rw [← archive] at decodedRows
  have decoded := archive_run s (tape extra) _ decodedRows
  have physical := build_run s extra _ _ _ _ headerOnTape book (TreeIO.one hCounted)
  exact ⟨hStrong, hFirstW,
    by simpa only [MainSettledReadCm.block, MainSettledReadCm.fee, List.length_map,
      List.length_singleton] using decoded.seq physical⟩

end SingleRowRead

private def dummySetting {k N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    BitTape.Private.Entry.Setting k N :=
  let base : T := .pair (.literal (integer 0)) .nil
  let s : BitYSetup.Field.Guard.Input :=
    ⟨1, 0, 0, 0, fun _ => 0, base, [], 1, 0, by decide,
      fun _ => Call.body Within.literal,
      fun _ => le_rfl,
      fun i => by simp [BitYSetup.Field.Guard.read]⟩
  ⟨rh, grh, s, 0, .nil⟩

section MainSettledReadSection

open private pairLink from CompactSourcePlanCm
attribute [local irreducible] MainSettledFieldCm.program MainSettledSettingCm.program

/-- Rate-0 execution of `MainSettledAccessorCm.block` on a reached retimed Main field with
`former := .nil`, producing `field : Setting k N` with `field.key = carry field.data .nil probes`
and `Rate 0` read work and key width (ready for `Wave3GConcreteMainSetupBoundsCm.resident_feed_rate_bounded`). -/
theorem main_settled_read_rate0 {X : ℕ → Type} (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) (k : ℕ)
    (σ n Q r : Cost X)
    (hSig : Rate 0 (fun N x => (σ N x).size))
    (hN : Rate 0 n)
    (hQ : Rate 0 (fun N x => (Q N x).size))
    (hR : Rate 0 (fun N x => (r N x).size))
    (hPos : ∀ N, X N → 0 < N)
    (P : ∀ N (x : X N), FieldSlot 0 → Proposal N (n N x))
    (book : ∀ N (x : X N), LateUniformProbeFamily.Tuple (P N x))
    (leaf : ∀ N (x : X N), Accepted (n N x))
    (built : ∀ N, X N → T)
    (rows : ∀ N, X N → List T)
    (probeBits : ∀ N, X N → List Bool)
    (global : ∀ N, X N → Store Compact.Stack Cell)
    (leftCell rightCell : ∀ N, X N → List Cell)
    (outs : ∀ N (x : X N), List (Outcome N (Accepted (n N x))))
    (bits tail : ∀ N, X N → List Bool)
    (hBuilt : ∀ᶠ N : ℕ in atTop, ∀ x : X N, BitYBaseCalls.Coefficients N (n N x) (built N x))
    (hBuiltW : Rate 0 (fun N x => width (T.pair (.lam BitYBaseCalls.initBody)
      (FreshSeedMountCm.config (n N x) (built N x)))))
    (hPool : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      letI : NeZero N := ⟨(hPos N x).ne'⟩
      RetimedMainNoisePoolCm.poolRun (σ N x) (baseForm N (n N x)) (Q N x) (r N x) 1 (bits N x) =
        some (outs N x, tail N x))
    (hMatched : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      List.Forall₂ (OutcomeR N (Strong (n N x))) (outs N x) (rows N x))
    (hHead : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      AcceptedFieldArchiveCm.accepted (outs N x).reverse = [leaf N x])
    (hSameField : ∀ᶠ N : ℕ in atTop, ∀ x : X N, (leaf N x).field = (P N x none).form)
    (hRowsW : Rate 0 (fun N x => width (AcceptedFieldArchiveCm.cells (rows N x).reverse)))
    (hCoeffBits : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      ∀ i, (BitYSetup.Field.Guard.read (leaf N x).coefficients i).natAbs.size ≤
        allBits N (n N x) (Q N x) (r N x) (σ N x))
    (hFieldBits : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      ∀ i, ((leaf N x).field i).natAbs.size ≤ N.size)
    (hHalf : ∀ᶠ N : ℕ in atTop, ∀ x : X N, 2 * (n N x + 2) ≤ N.size)
    (hCoeffP : ∀ᶠ N : ℕ in atTop, ∀ x : X N, ∀ i j, ((P N x i).form j).natAbs ≤ N) :
    ∃ (readPrice : Cost X) (field : ∀ N (x : X N), BitTape.Private.Entry.Setting k N),
      Rate 0 readPrice ∧
      Rate 0 (fun N x => width (field N x).key) ∧
      ∀ᶠ N : ℕ in atTop, ∀ x : X N,
        let probes := MainSettledProbeCountCm.countPacket
          (MainSettledProbeCountCm.raw (P N x) (book N x))
          (MainSettledProbeCountCm.count (P N x))
        let u := T.pair (.lam BitYBaseCalls.initBody) (FreshSeedMountCm.config (n N x) (built N x))
        let settled := RetimedMainNoiseResidentCm.settled (P N x) (book N x)
          (global N x) (leftCell N x) (rightCell N x)
          (σ N x) N (n N x) (Q N x) (r N x) u (probeBits N x) (rows N x)
        (field N x).key = MainSettledSettingCm.carry (field N x).data .nil probes ∧
        (field N x).s.N = 1 ∧
        (field N x).s.Q = Q N x ∧ (field N x).s.r = r N x ∧
        (∃ hn : (field N x).s.n = n N x, hn ▸ BitYSetup.Field.Guard.F (field N x).s = (leaf N x).field) ∧
        (field N x).s.xs = (leaf N x).coefficients ∧
        (field N x).bad = MainSettledSettingCm.discriminant N (leaf N x) ∧
        MainSettledAccessorCm.block.Exec
          (CompactSourcePlanCm.bank settled [] [] (tape (MainSettledSettingCm.options k .nil)) [])
          (CompactSourcePlanCm.bank settled (tape (field N x).key) [] [] [.bit true])
          (readPrice N x) := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  let probesFn (N : ℕ) (x : X N) : T :=
    MainSettledProbeCountCm.countPacket
      (MainSettledProbeCountCm.raw (P N x) (book N x))
      (MainSettledProbeCountCm.count (P N x))
  let uFn (N : ℕ) (x : X N) : T :=
    T.pair (.lam BitYBaseCalls.initBody) (FreshSeedMountCm.config (n N x) (built N x))
  let settledFn (N : ℕ) (x : X N) : Store FreshSetupEntryCm.Tape Cell :=
    RetimedMainNoiseResidentCm.settled (P N x) (book N x)
      (global N x) (leftCell N x) (rightCell N x)
      (σ N x) N (n N x) (Q N x) (r N x) (uFn N x) (probeBits N x) (rows N x)
  let Bfn : Cost X := fun N x => max N.size (allBits N (n N x) (Q N x) (r N x) (σ N x))
  let Kfn : Cost X := fun N x =>
    max (BitYBaseCalls.fee N (n N x) (Q N x) (r N x) + 60) (BitYProbeCount.access (n N x + 3) + 20)
  let badExp : ℕ := Classical.choose BitYMetadata.ready.bad.width
  let metaWeight : Cost X := fun N x =>
    N.size + n N x + (LateUniformProbeFamily.width N).size + Bfn N x + Kfn N x
  let Good (N : ℕ) (x : X N) : Prop :=
    letI : NeZero N := ⟨(hPos N x).ne'⟩
    BitYBaseCalls.Coefficients N (n N x) (built N x) ∧
    RetimedMainNoisePoolCm.poolRun (σ N x) (baseForm N (n N x)) (Q N x) (r N x) 1 (bits N x) =
      some (outs N x, tail N x) ∧
    List.Forall₂ (OutcomeR N (Strong (n N x))) (outs N x) (rows N x) ∧
    AcceptedFieldArchiveCm.accepted (outs N x).reverse = [leaf N x] ∧
    (leaf N x).field = (P N x none).form ∧
    (∀ i, (BitYSetup.Field.Guard.read (leaf N x).coefficients i).natAbs.size ≤
      allBits N (n N x) (Q N x) (r N x) (σ N x)) ∧
    (∀ i, ((leaf N x).field i).natAbs.size ≤ N.size)
  have buildGood : ∀ N (x : X N), Good N x →
      ∃ (a : BitTape.Private.Entry.Setting k N) (first : T) (wRead : ℕ),
        a.key = MainSettledSettingCm.carry a.data .nil (probesFn N x) ∧
        a.s.N = 1 ∧
        a.s.Q = Q N x ∧ a.s.r = r N x ∧
        (∃ hn : a.s.n = n N x, hn ▸ BitYSetup.Field.Guard.F a.s = (leaf N x).field) ∧
        a.s.xs = (leaf N x).coefficients ∧
        a.bad = MainSettledSettingCm.discriminant N (leaf N x) ∧
        width first ≤ width (AcceptedFieldArchiveCm.cells (rows N x).reverse) ∧
        width a.data ≤
          4 * N.size + 8 * (Q N x).size + 8 * (r N x).size + 8 * (n N x).size +
          4 * (metaWeight N x + 2) ^ badExp +
          6 * width (uFn N x) + 20 * N.size + 40 * (Q N x).size + 40 * (r N x).size + 60 * n N x +
          14 * (BitYCorrection.out (BitYBaseCalls.request N (n N x) (Q N x) (r N x) .nil)).length +
          width (AcceptedFieldArchiveCm.cells (rows N x).reverse) +
          width (BitYNumber.topTree k N) + width (BitYNumber.schedTree k N) +
          8 * width BitYBaseCalls.fixedBody + 8 * width BitYBaseCalls.initBody +
          8 * width YPrograms.code.FifthSourcePairCase.fixed +
          8 * width BitYBaseCalls.digitBody + 8 * width BitYBaseCalls.fixBody +
          12 * width BitYDigit.inside + 8 * width BitYCorrection.access +
          8 * width BitYCorrection.build + 1060 ∧
        wRead ≤
          MainSettledReadCm.fee (settledFn N x) (MainSettledSettingCm.options k .nil)
            ((rows N x).reverse.map fun y => .pair y .nil) 1 (MainSettledProbeCountCm.count (P N x))
            (MainSettledFieldCm.packet N (n N x) (MainSettledSettingCm.options k .nil) (uFn N x)
              first (probesFn N x))
            (MainSettledFieldCm.input (MainSettledSettingCm.options k .nil)
              (RetimedMainNoiseResidentCm.header (σ N x) N (n N x) (Q N x) (r N x) (uFn N x))
              (MainSettledProbeCountCm.raw (P N x) (book N x))
              (AcceptedFieldArchiveCm.cells (rows N x).reverse)) + 1 +
          TreeIO.bill MainSettledSettingCm.program
            (MainSettledSettingCm.readerInput N (n N x) k (uFn N x) first (probesFn N x) .nil)
            a.key true
            (MainSettledSettingCm.fee N (n N x) k 1 (BitYBaseCalls.initCost N (n N x) (Q N x) (r N x))
              (Kfn N x) (Bfn N x)) ∧
        MainSettledAccessorCm.block.Exec
          (CompactSourcePlanCm.bank (settledFn N x) [] []
            (tape (MainSettledSettingCm.options k .nil)) [])
          (CompactSourcePlanCm.bank (settledFn N x) (tape a.key) [] [] [.bit true]) wRead := by
    intro N x hGood
    letI : NeZero N := ⟨(hPos N x).ne'⟩
    obtain ⟨hB, hP, hM, hH, hSF, hCB, hFB⟩ := hGood
    obtain ⟨middle, base, hQcall, hRcall, hBcall, hBaseW⟩ := callbacks_with_width hB (Q N x) (r N x)
    have hMem : leaf N x ∈ AcceptedFieldArchiveCm.accepted (outs N x).reverse := by
      rw [hH]; exact List.mem_cons_self
    obtain ⟨out, hSeen, hSel⟩ := List.mem_filterMap.mp hMem
    have hRow : Outcome.row (leaf N x) ∈ outs N x := by
      cases out with
      | failed => cases hSel
      | factor _ _ => cases hSel
      | row w =>
        have hEq : w = leaf N x := Option.some.inj hSel
        subst w
        exact List.mem_reverse.mp hSeen
    obtain ⟨eqQ, eqr, valid⟩ := RetimedMainNoisePoolCm.pool_rows hP (leaf N x) hRow
    have hRowLen : (rows N x).reverse.length = 1 := by
      rw [List.length_reverse, ← hM.length_eq, RetimedMainNoisePoolCm.length_eq hP]
    have hArch : settledFn N x CompactSourcePlanCm.archivePort =
        FieldArchiveDecodeCm.archive ((rows N x).reverse.map fun y => .pair y .nil) := by
      simp only [settledFn, RetimedMainNoiseResidentCm.settled, CompactSourcePlanCm.archivePort,
        FreshSetupEntryCm.bank, FreshSetupPhaseCm.output, FreshSetupPhaseCm.bank,
        FieldArchiveDecodeCm.archive, LiveSharedPoolCm.archiveRows, List.flatMap_map, List.append_nil]
      rfl
    have hRevM : List.Forall₂ (OutcomeR N (Strong (n N x))) (outs N x).reverse (rows N x).reverse :=
      List.forall₂_reverse_iff.mpr hM
    -- Unpack the singleton `rows.reverse = [r0]` and `outs.reverse = [.row (leaf N x)]`
    obtain ⟨r0, hr0⟩ : ∃ r0, (rows N x).reverse = [r0] := by
      cases h : (rows N x).reverse with
      | nil => rw [h] at hRowLen; simp at hRowLen
      | cons a tl =>
        cases tl with
        | nil => exact ⟨a, rfl⟩
        | cons _ _ => rw [h] at hRowLen; simp at hRowLen
    have h0 : OutcomeR N (Strong (n N x)) (.row (leaf N x)) r0 := by
      rw [hr0] at hRevM
      cases ho : (outs N x).reverse with
      | nil => rw [ho] at hRevM; cases hRevM
      | cons o0 os0 =>
        rw [ho] at hRevM hH
        cases hRevM with
        | cons hRel hRest =>
          cases os0 with
          | cons _ _ => cases hRest
          | nil =>
            cases o0 with
            | failed => simp [AcceptedFieldArchiveCm.accepted] at hH
            | factor _ _ => simp [AcceptedFieldArchiveCm.accepted] at hH
            | row lf =>
              simp only [AcceptedFieldArchiveCm.accepted, List.filterMap_cons, List.filterMap_nil,
                List.cons.injEq, and_true] at hH
              subst hH
              exact hRel
    have hArch0 : settledFn N x CompactSourcePlanCm.archivePort =
        FieldArchiveDecodeCm.archive ([r0].map fun y => .pair y .nil) := by
      rw [← hr0]; exact hArch
    obtain ⟨exact, hFirstW0, materialized0⟩ := single_row_read_run (P N x) (book N x) (σ N x)
      (settledFn N x) (MainSettledSettingCm.options k .nil) (uFn N x) h0 hArch0 rfl rfl
    let first := r0.right.left
    have hFirstW : width first ≤ width (AcceptedFieldArchiveCm.cells (rows N x).reverse) := by
      rw [hr0]; exact hFirstW0
    have materialized : MainSettledReadCm.block.Exec
        (CompactSourcePlanCm.bank (settledFn N x) [] [] (tape (MainSettledSettingCm.options k .nil)) [])
        (CompactSourcePlanCm.bank (settledFn N x)
          (tape (MainSettledFieldCm.packet N (n N x) (MainSettledSettingCm.options k .nil) (uFn N x)
            first (probesFn N x))) [] [] [.bit true])
        (MainSettledReadCm.fee (settledFn N x) (MainSettledSettingCm.options k .nil)
          ((rows N x).reverse.map fun y => .pair y .nil) 1 (MainSettledProbeCountCm.count (P N x))
          (MainSettledFieldCm.packet N (n N x) (MainSettledSettingCm.options k .nil) (uFn N x)
            first (probesFn N x))
          (MainSettledFieldCm.input (MainSettledSettingCm.options k .nil)
            (RetimedMainNoiseResidentCm.header (σ N x) N (n N x) (Q N x) (r N x) (uFn N x))
            (MainSettledProbeCountCm.raw (P N x) (book N x))
            (AcceptedFieldArchiveCm.cells (rows N x).reverse))) := by
      simpa only [hr0] using materialized0
    have hQread : Call (uFn N x) (num (leaf N x).Q) middle 1 := by rw [eqQ]; exact hQcall
    have hRread : Call middle (num (leaf N x).r) base (BitYBaseCalls.initCost N (n N x) (Q N x) (r N x)) := by
      rw [eqr]; exact hRcall
    have hBread : ∀ i, Call base (num i.val) (integer (baseForm N (n N x) (leaf N x).Q (leaf N x).r i)) (Kfn N x) := by
      intro i
      rw [eqQ, eqr]
      exact (hBcall i).mono (le_max_left _ _)
    have hCB' : ∀ i, (BitYSetup.Field.Guard.read (leaf N x).coefficients i).natAbs.size ≤ Bfn N x :=
      fun i => (hCB i).trans (le_max_right _ _)
    have hFB' : ∀ i, ((leaf N x).field i).natAbs.size ≤ Bfn N x :=
      fun i => (hFB i).trans (le_max_left _ _)
    have hFPrice : BitYProbeCount.access (n N x + 3) + 20 ≤ Kfn N x := le_max_right _ _
    let a : BitTape.Private.Entry.Setting k N := MainSettledSettingCm.setting rh cg
      (MainSettledSettingCm.source N (leaf N x) base (Kfn N x) (Bfn N x) hBread hCB')
      (MainSettledSettingCm.discriminant N (leaf N x)) .nil (probesFn N x)
    have hCall := MainSettledSettingCm.counted (k := k) rh cg .nil (probesFn N x) exact
      hQread hRread hBread hCB' hFB' hFPrice
    have hReadPkt := pairLink.subrun (TreeIO.one hCall)
      (m := CompactSourcePlanCm.bank (settledFn N x)
        (tape (MainSettledSettingCm.readerInput N (n N x) k (uFn N x) first (probesFn N x) .nil))
        [] [] [.bit true])
      (s := CompactSourcePlanCm.bank (settledFn N x) (tape a.key) [] [] [.bit true])
      (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
      (by rintro (_ | _) h <;> first | rfl | cases h)
    have hJoined := materialized.seq hReadPkt
    have hSameF : BitYSetup.Field.Guard.F a.s = (leaf N x).field := by
      change MainParentChildIncidences.tapeForm (leaf N x).Q (leaf N x).r
        (baseForm N (n N x) (leaf N x).Q (leaf N x).r) (leaf N x).coefficients = (leaf N x).field
      rw [eqQ, eqr]
      exact valid.coefficients.symm
    -- Bound `a.bad.natAbs.size` via `BitYMetadata.ready.bad.width`
    let mSrc : BitYMetadata.Source :=
      ⟨N, n N x, (leaf N x).field, LateUniformProbeFamily.width N,
        first.right.right.right.left, Kfn N x, Bfn N x,
        fun i => (exact.2 i).mono hFPrice, hFB'⟩
    have hBadSize : a.bad.natAbs.size ≤ (metaWeight N x + 2) ^ badExp :=
      Classical.choose_spec BitYMetadata.ready.bad.width mSrc
    have hBadW : width (integer a.bad) ≤ 4 * (metaWeight N x + 2) ^ badExp + 5 :=
      (BitTape.Private.Class.width_int a.bad).trans (by omega)
    have hXsW : width (BitYSetup.Field.Guard.tree (leaf N x).coefficients) ≤
        width (AcceptedFieldArchiveCm.cells (rows N x).reverse) := by
      rw [← BitYSetup.Field.Guard.tree_exact exact.1.2.2.1]
      exact ((width_left_le _).trans ((width_right_le _).trans (width_right_le first))).trans hFirstW
    have hGuardW : width (BitYSetup.Field.Guard.input a.s) ≤
        4 * (n N x).size + 4 * (Q N x).size + 4 * (r N x).size + width base +
        width (AcceptedFieldArchiveCm.cells (rows N x).reverse) + 25 := by
      unfold BitYSetup.Field.Guard.input
      change width (.pair (num 1) (.pair (num (n N x)) (.pair (num (leaf N x).Q)
        (.pair (num (leaf N x).r) (.pair base (BitYSetup.Field.Guard.tree (leaf N x).coefficients)))))) ≤ _
      rw [eqQ, eqr]
      simp only [TreeIO.pair_width]
      have h1 : width (num 1) ≤ 5 := by decide
      have h2 := Genus.width_num (n N x)
      have h3 := Genus.width_num (Q N x)
      have h4 := Genus.width_num (r N x)
      omega
    have hDataW : width a.data ≤
        4 * N.size + 8 * (Q N x).size + 8 * (r N x).size + 8 * (n N x).size +
        4 * (metaWeight N x + 2) ^ badExp +
        6 * width (uFn N x) + 20 * N.size + 40 * (Q N x).size + 40 * (r N x).size + 60 * n N x +
        14 * (BitYCorrection.out (BitYBaseCalls.request N (n N x) (Q N x) (r N x) .nil)).length +
        width (AcceptedFieldArchiveCm.cells (rows N x).reverse) +
        width (BitYNumber.topTree k N) + width (BitYNumber.schedTree k N) +
        8 * width BitYBaseCalls.fixedBody + 8 * width BitYBaseCalls.initBody +
        8 * width YPrograms.code.FifthSourcePairCase.fixed +
        8 * width BitYBaseCalls.digitBody + 8 * width BitYBaseCalls.fixBody +
        12 * width BitYDigit.inside + 8 * width BitYCorrection.access +
        8 * width BitYCorrection.build + 1060 := by
      unfold BitTape.Private.Entry.Setting.data
      simp only [TreeIO.pair_width]
      have hQeq : a.s.Q = Q N x := eqQ
      have hreq : a.s.r = r N x := eqr
      have hneq : a.s.n = n N x := rfl
      rw [hQeq, hreq, hneq]
      have hNW := Genus.width_num N
      have hQW := Genus.width_num (Q N x)
      have hRW := Genus.width_num (r N x)
      have hnW := Genus.width_num (n N x)
      dsimp only [uFn]
      omega
    exact ⟨a, first, _, rfl, rfl, eqQ, eqr, ⟨rfl, hSameF⟩, rfl, rfl, hFirstW, hDataW, le_rfl, hJoined⟩
  -- Define total `field` using `Classical.em` on `Good`
  let field : ∀ N (x : X N), BitTape.Private.Entry.Setting k N := fun N x =>
    if h : Good N x then Classical.choose (buildGood N x h) else dummySetting rh cg
  -- Rate 0 bounds on every component of `width (field N x).key` and `readPrice`
  have hAllBits : Rate 0 (fun N x => allBits N (n N x) (Q N x) (r N x) (σ N x)) := by
    have hRad : Rate 0 (fun N x => (FiniteGaussianCost.radius (σ N x) N.size).size) := by
      apply ((hSig.add ((Rate.c 10).left Rate.bits.size)).add (Rate.c 20)).mono
      exact Eventually.of_forall fun N x => by
        unfold FiniteGaussianCost.radius
        have h1 := BitYArithmetic.size_mul (σ N x) (N.size ^ 10)
        have h2 := BitYArithmetic.size_pow N.size 10
        omega
    have hForm : Rate 0 (fun N x => BitYSetup.Field.formBits N (n N x) (Q N x) (r N x)) := by
      unfold BitYSetup.Field.formBits BitYDigit.bits BitYDigit.span
      have hSpan : Rate 0 (fun N x => (Q N x).size + (r N x).size + (n N x + 2) +
          (N : ℤ).natAbs.size + (n N x + 2) + 2) :=
        (((((hQ.add hR).add (hN.add (Rate.c 2))).add (by simpa only [Int.natAbs_natCast] using Rate.bits (X := X))).add
          (hN.add (Rate.c 2))).add (Rate.c 2))
      exact (((hSpan.pow _).add hQ).add hR).add (Rate.c 4)
    unfold allBits
    exact hForm.add hRad
  have hBfn : Rate 0 Bfn := (Rate.bits.add hAllBits).mono (Eventually.of_forall fun N x => by
    unfold Bfn; omega)
  have hPolyBase : Rate 0 (fun N x => BitYBaseCalls.fee N (n N x) (Q N x) (r N x)) ∧
      Rate 0 (fun N x => BitYBaseCalls.initCost N (n N x) (Q N x) (r N x)) ∧
      Rate 0 (fun N x => (BitYCorrection.out (BitYBaseCalls.request N (n N x) (Q N x) (r N x) .nil)).length) := by
    -- All three are polynomial in `N.size, n, Q.size, r.size` via `BitYBaseCalls.polynomial`
    have hSpan : Rate 0 (fun N x => BitYDigit.span (Q N x) (r N x) (n N x + 2) N) := by
      unfold BitYDigit.span
      have hd := hN.add (Rate.c 2)
      exact ((((hQ.add hR).add hd).add (by simpa only [Int.natAbs_natCast] using Rate.bits (X := X))).add hd).add (Rate.c 2)
    have hWork : Rate 0 (fun N x => BitYDigit.work (Q N x) (r N x) (n N x + 2) N) :=
      (hSpan.pow _).add (Rate.c 50)
    have hBits : Rate 0 (fun N x => BitYDigit.bits (Q N x) (r N x) (n N x + 2) N) :=
      hSpan.pow _
    have hWordLen : Rate 0 (fun N x => (BitOrderedBinarySeed.word (n N x + 2)).length) :=
      (hN.add (Rate.c 3)).mono (Eventually.of_forall fun N x => BitYBinary.bounded (n N x + 2))
    have hScale : Rate 0 (fun N x => BitYCorrection.scale (BitYBaseCalls.request N (n N x) (Q N x) (r N x) .nil)) := by
      unfold BitYCorrection.scale BitYBaseCalls.request BitYDigit.correctionRequest
      exact ((((hN.add (Rate.c 2)).add hR).add hWordLen).add hWork).add hBits
    have hCPrice : Rate 0 (fun N x => BitYCorrection.price (BitYBaseCalls.request N (n N x) (Q N x) (r N x) .nil)) :=
      ((hScale.add (Rate.c 2)).pow _).add (Rate.c 40)
    have hSetup : Rate 0 (fun N x => BitYBaseCalls.setup (n N x)) :=
      ((Rate.c 15).left (hN.add (Rate.c 2)).size).add (Rate.c 250)
    have hPrice : Rate 0 (fun N x => BitYBaseCalls.price N (n N x) (Q N x) (r N x)) :=
      (hCPrice.add ((Rate.c 2).left hSetup)).add (Rate.c 120)
    obtain ⟨kLen, hLenSpec⟩ := BitYCorrection.feasible.len
    have hOutLen : Rate 0 (fun N x => (BitYCorrection.out (BitYBaseCalls.request N (n N x) (Q N x) (r N x) .nil)).length) :=
      ((hScale.add (Rate.c 2)).pow kLen).mono (Eventually.of_forall fun N x => hLenSpec _)
    have hInit : Rate 0 (fun N x => BitYBaseCalls.initCost N (n N x) (Q N x) (r N x)) :=
      (hSetup.add hPrice).add (Rate.c 150)
    have hTick : Rate 0 (fun N x => BitYSparseCode.tick (n N x + 2) + 40) := by
      unfold BitYSparseCode.tick
      exact (((Rate.c 256).left ((hN.add (Rate.c 2)).size.add (Rate.c 1))).add (Rate.c 40)).mono
        (Eventually.of_forall fun N x => by omega)
    have hFee : Rate 0 (fun N x => BitYBaseCalls.fee N (n N x) (Q N x) (r N x)) := by
      have h1 : Rate 0 (fun N x => BitYBaseCalls.cCharge N (n N x) (Q N x) (r N x)) :=
        (hSetup.add hWork).add (Rate.c 1)
      have h2 : Rate 0 (fun N x => BitYBaseCalls.eCharge N (n N x) (Q N x) (r N x)) :=
        (hPrice.add (hOutLen.left hTick)).add (Rate.c 26)
      have hExtra : Rate 0 (fun N x => 1000 * ((Q N x).size + (r N x).size +
          BitYDigit.bits (Q N x) (r N x) (n N x + 2) N + n N x + 3)) :=
        (Rate.c 1000).left ((((hQ.add hR).add hBits).add hN).add (Rate.c 3))
      exact ((((Rate.c 4).left (h1.add h2)).add hExtra).add (Rate.c 1000)).mono (Eventually.of_forall fun N x => by
        unfold BitYBaseCalls.fee BitYBaseCalls.cCharge BitYBaseCalls.eCharge; omega)
    exact ⟨hFee, hInit, hOutLen⟩
  have hAcc : Rate 0 (fun N x => BitYProbeCount.access (n N x + 3) + 20) := by
    unfold BitYProbeCount.access
    exact ((hN.add (Rate.c 3)).left (((Rate.c 15).left (hN.add (Rate.c 3)).size).add (Rate.c 30))).add (Rate.c 20)
  have hKfn : Rate 0 Kfn := ((hPolyBase.1.add (Rate.c 60)).add hAcc).mono
    (Eventually.of_forall fun N x => by unfold Kfn; omega)
  have hWidthN : Rate 0 (fun N (_ : X N) => (LateUniformProbeFamily.width N).size) := by
    apply (((Rate.c 2).left Rate.bits).add (Rate.c 4)).mono
    exact Eventually.of_forall fun N _ => by
      rw [LateUniformProbeFamily.width, Nat.size_pow]; omega
  have hMetaW : Rate 0 metaWeight := (((Rate.bits.add hN).add hWidthN).add hBfn).add hKfn
  have hTopTreeW : Rate 0 (fun N (_ : X N) => width (BitYNumber.topTree k N)) := by
    unfold BitYNumber.topTree BitYNumber.baseEnv
    exact width_pair_rate0 (Rate.c _) (width_pair_rate0 (Rate.c _) (width_num_rate0 Rate.bits))
  have hSchedTreeW : Rate 0 (fun N (_ : X N) => width (BitYNumber.schedTree k N)) := by
    obtain ⟨eT, hT⟩ := (BitYNumber.baseCost (BitYNumber.argK (fun i : ℕ => i))
      (BitYNumber.argN (fun i : ℕ => i))).small
    obtain ⟨eM, hM'⟩ := (BitYNumber.levels (BitYNumber.argK (fun i : ℕ => i))
      (BitYNumber.argD (fun i : ℕ => i)) (BitYNumber.argN (fun i : ℕ => i)) (.const 1)).small
    have hUnit : Rate (X := X) 0 (fun N _ => BitYNumber.unit k N) :=
      ((Rate.c k).add (Rate.c (2 ^ k))).add Rate.bits
    have hTerm : Rate (X := X) 0 (fun N _ => ((BitPrivateNumberSchedule.schedule k N).terminal).size) :=
      ((hUnit.add (Rate.c 2)).pow eT).mono (Eventually.of_forall fun N _ =>
        (BitYPre.size_self _).trans (hT ⟨k, N, 0⟩))
    have hMaxL : Rate (X := X) 0 (fun N _ => ((BitPrivateNumberSchedule.schedule k N).maxLabel).size) :=
      ((hUnit.add (Rate.c 2)).pow eM).mono (Eventually.of_forall fun N _ =>
        (BitYPre.size_self _).trans (hM' ⟨k, N, 0⟩))
    unfold BitYNumber.schedTree BitYNumber.cursor BitYNumber.baseEnv
    exact width_pair_rate0 (width_num_rate0 hTerm)
      (width_pair_rate0 (width_num_rate0 hMaxL)
        (width_pair_rate0 (width_pair_rate0 (Rate.c _)
          (width_pair_rate0 (Rate.c _) (width_num_rate0 Rate.bits))) (Rate.c 1)))
  have hRawW : Rate 0 (fun N x => width (MainSettledProbeCountCm.raw (P N x) (book N x))) := by
    have hLim : Rate (X := X) 0 (fun N _ => Wave3GCompactProbeMount.limitWidth N 0) := by
      unfold Wave3GCompactProbeMount.limitWidth BitTape.Probe.Cache.space
        BitTape.Probe.Cache.span BitTape.Probe.primeBits
      have hPB : Rate (X := X) 0 (fun N _ => (N.size ^ 7) ^ 8 + 1) :=
        ((Rate.bits.pow 7).pow 8).add (Rate.c 1)
      have hb : Rate (X := X) 0 (fun N _ => 8 * ((N.size ^ 7) ^ 8 + 1) + 7) :=
        ((Rate.c 8).left hPB).add (Rate.c 7)
      have hsp : Rate (X := X) 0 (fun N _ =>
          N.size ^ 8 * (width BitTape.Probe.Cache.dispatch + (8 * ((N.size ^ 7) ^ 8 + 1) + 7) + 2) + 1) :=
        ((Rate.bits.pow 8).left (((Rate.c _).add hb).add (Rate.c 2))).add (Rate.c 1)
      exact (((Rate.c (width BitTape.Probe.Cache.choose)).add hsp).add (Rate.c 7)).mono
        (Eventually.of_forall fun _ _ => by simp only [Nat.zero_mul]; omega)
    apply hLim.mono
    filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop 64, hHalf, hCoeffP] with N h64 hHf hCP
    intro x
    have hOut := Wave3GCompactProbeMount.output_width (P N x) h64 (fun _ => hHf x) (hCP x)
      (some (some (book N x), []))
    simpa only [Wave3GCompactProbeMount.output, Option.elim_some, MainSettledProbeCountCm.raw] using hOut
  have hCountP : Rate 0 (fun N x => MainSettledProbeCountCm.count (P N x)) := by
    apply (Rate.bits.pow 8).mono
    filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop 64, hHalf, hCoeffP] with N h64 hHf hCP
    intro x
    exact PhysicalProbeSourceLaw.singleCap (P N x none) h64 (hHf x) (hCP x none)
  have hProbesW : Rate 0 (fun N x => width (probesFn N x)) := by
    unfold probesFn MainSettledProbeCountCm.countPacket
    have hMV : Rate 0 (fun N x => width (MainSettledProbeCountCm.mainVector
        (MainSettledProbeCountCm.raw (P N x) (book N x)))) :=
      hRawW.mono (Eventually.of_forall fun N x => by
        unfold MainSettledProbeCountCm.mainVector
        exact (width_left_le _).trans ((width_right_le _).trans ((width_left_le _).trans (width_left_le _))))
    exact width_pair_rate0 hRawW (width_pair_rate0 hMV (width_num_rate0 hCountP.size))
  -- Explicit Rate 0 upper bound on `width a.data` and `width (field N x).key`
  let dataBound : Cost X := fun N x =>
    4 * N.size + 8 * (Q N x).size + 8 * (r N x).size + 8 * (n N x).size +
    4 * (metaWeight N x + 2) ^ badExp +
    6 * width (uFn N x) + 20 * N.size + 40 * (Q N x).size + 40 * (r N x).size + 60 * n N x +
    14 * (BitYCorrection.out (BitYBaseCalls.request N (n N x) (Q N x) (r N x) .nil)).length +
    width (AcceptedFieldArchiveCm.cells (rows N x).reverse) +
    width (BitYNumber.topTree k N) + width (BitYNumber.schedTree k N) +
    8 * width BitYBaseCalls.fixedBody + 8 * width BitYBaseCalls.initBody +
    8 * width YPrograms.code.FifthSourcePairCase.fixed +
    8 * width BitYBaseCalls.digitBody + 8 * width BitYBaseCalls.fixBody +
    12 * width BitYDigit.inside + 8 * width BitYCorrection.access +
    8 * width BitYCorrection.build + 1060
  have hDataBoundRate : Rate 0 dataBound := by
    unfold dataBound
    have h1 := ((((Rate.c 4).left Rate.bits).add ((Rate.c 8).left hQ)).add
      ((Rate.c 8).left hR)).add ((Rate.c 8).left hN.size)
    have h2 := (Rate.c 4).left ((hMetaW.add (Rate.c 2)).pow badExp)
    have h3 := ((((Rate.c 6).left hBuiltW).add ((Rate.c 20).left Rate.bits)).add
      ((Rate.c 40).left hQ)).add (((Rate.c 40).left hR).add ((Rate.c 60).left hN))
    have h4 := (((Rate.c 14).left hPolyBase.2.2).add hRowsW).add (hTopTreeW.add hSchedTreeW)
    exact (((h1.add h2).add (h3.add h4)).add (Rate.c (
      8 * width BitYBaseCalls.fixedBody + 8 * width BitYBaseCalls.initBody +
      8 * width YPrograms.code.FifthSourcePairCase.fixed +
      8 * width BitYBaseCalls.digitBody + 8 * width BitYBaseCalls.fixBody +
      12 * width BitYDigit.inside + 8 * width BitYCorrection.access +
      8 * width BitYCorrection.build + 1060))).mono (Eventually.of_forall fun _ _ => by dsimp only [uFn]; omega)
  have hKeyRate : Rate 0 (fun N x => width (field N x).key) := by
    apply ((hDataBoundRate.add hProbesW).add (Rate.c 20)).mono
    exact Eventually.of_forall fun N x => by
      dsimp only [field]
      split_ifs with hG
      · have hSpec := Classical.choose_spec (buildGood N x hG)
        obtain ⟨first, wRead, hKeyEq, _, _, _, _, _, _, _, hDW, _, _⟩ := hSpec
        have hDW' : width (Classical.choose (buildGood N x hG)).data ≤ dataBound N x := hDW
        calc width (Classical.choose (buildGood N x hG)).key
            = width (MainSettledSettingCm.carry (Classical.choose (buildGood N x hG)).data .nil (probesFn N x)) :=
              congrArg TreeIO.width hKeyEq
          _ = (1 + (1 + 1 + 1) + 1) + (width (Classical.choose (buildGood N x hG)).data +
                (1 + width (probesFn N x) + 1) + 1) + 1 := by
              simp only [MainSettledSettingCm.carry, TreeIO.pair_width, TreeIO.nil_width]
          _ ≤ (1 + (1 + 1 + 1) + 1) + (dataBound N x + (1 + width (probesFn N x) + 1) + 1) + 1 := by
              gcongr
          _ ≤ dataBound N x + width (probesFn N x) + 20 := by omega
      · simp only [dummySetting, TreeIO.nil_width]
        omega
  -- Now bound `readPrice` at `Rate 0`
  have hHdrW : Rate 0 (fun N x => width (RetimedMainNoiseResidentCm.header (σ N x) N (n N x) (Q N x) (r N x) (uFn N x))) := by
    unfold RetimedMainNoiseResidentCm.header ScanReader.buffer RetimedMainNoiseSlotCm.header BitYGaussian.settings
    have headValW : Rate 0 (fun N x => width (BitYSetup.Field.headValue (Q N x) (r N x))) := by
      unfold BitYSetup.Field.headValue BitYSetup.Field.Guard.pass
      exact width_pair_rate0 (Rate.c (width (.tag 1)))
        (width_pair_rate0 (width_pair_rate0 (width_num_rate0 hQ) (width_num_rate0 hR)) (Rate.c (width .nil)))
    have settingsW := width_pair_rate0 (width_pair_rate0 (width_num_rate0 hSig) (width_num_rate0 Rate.bits.size))
      (width_num_rate0 (Rate.bits.pow 24).size)
    exact width_pair_rate0 (Rate.c _)
      (width_pair_rate0 settingsW
        (width_pair_rate0 (width_num_rate0 (hN.add (Rate.c 2)).size)
          (width_pair_rate0 (width_num_rate0 Rate.bits)
            (width_pair_rate0 (width_num_rate0 hN.size)
              (width_pair_rate0 hBuiltW headValW)))))
  have hOptW : Rate (X := X) 0 (fun _ _ => width (MainSettledSettingCm.options k .nil)) := Rate.c _
  have hPktBoundRate : Rate 0 (fun N x =>
      width (MainSettledSettingCm.options k .nil) + width (num N) + width (num (n N x)) +
      width (uFn N x) + width (AcceptedFieldArchiveCm.cells (rows N x).reverse) + width (probesFn N x) + 10) :=
    ((((((hOptW.add (width_num_rate0 Rate.bits)).add (width_num_rate0 hN.size)).add hBuiltW).add
      hRowsW).add hProbesW).add (Rate.c 10))
  have hInBoundRate : Rate 0 (fun N x =>
      width (MainSettledFieldCm.input (MainSettledSettingCm.options k .nil)
        (RetimedMainNoiseResidentCm.header (σ N x) N (n N x) (Q N x) (r N x) (uFn N x))
        (MainSettledProbeCountCm.raw (P N x) (book N x))
        (AcceptedFieldArchiveCm.cells (rows N x).reverse))) :=
    width_pair_rate0 hOptW (width_pair_rate0 hHdrW (width_pair_rate0 hRawW hRowsW))
  have hSetFeeRate : Rate 0 (fun N x =>
      MainSettledSettingCm.fee N (n N x) k 1 (BitYBaseCalls.initCost N (n N x) (Q N x) (r N x))
        (Kfn N x) (Bfn N x)) := by
    unfold MainSettledSettingCm.fee
    have hExp := (((Rate.bits (X := X)).add (Rate.c 2)).pow (BitYSeed.exp BitYFamily.widthFast))
    have hMeta := ((hMetaW.add (Rate.c 2)).pow BitYMetadata.exponent)
    have hOpen := (BitYNumber.small_fee (X := X) k).2
    exact ((((((Rate.c 1).add hPolyBase.2.1).add hExp).add hMeta).add hOpen).add (Rate.c 235)).mono
      (Eventually.of_forall fun N x => by unfold metaWeight; omega)
  let e1 := (TreeIO.each MainSettledFieldCm.program).choose
  let e2 := (TreeIO.each MainSettledSettingCm.program).choose
  let pktCap : Cost X := fun N x =>
    width (MainSettledSettingCm.options k .nil) + width (num N) + width (num (n N x)) +
    width (uFn N x) + width (AcceptedFieldArchiveCm.cells (rows N x).reverse) + width (probesFn N x) + 10
  let inCap : Cost X := fun N x =>
    width (MainSettledFieldCm.input (MainSettledSettingCm.options k .nil)
      (RetimedMainNoiseResidentCm.header (σ N x) N (n N x) (Q N x) (r N x) (uFn N x))
      (MainSettledProbeCountCm.raw (P N x) (book N x))
      (AcceptedFieldArchiveCm.cells (rows N x).reverse))
  let readPrice : Cost X := fun N x =>
    3 * width (AcceptedFieldArchiveCm.cells (rows N x).reverse) + 4 + 1 +
    CompactSourcePlanCm.decodeFee ((rows N x).reverse.map fun y => .pair y .nil) + 1 +
    (5 * width (MainSettledProbeCountCm.raw (P N x) (book N x)) + 9 + 1 +
     5 * width (RetimedMainNoiseResidentCm.header (σ N x) N (n N x) (Q N x) (r N x) (uFn N x)) + 9 + 1 +
     2 * width (MainSettledSettingCm.options k .nil) + 4 + 1 + 1 + 1 +
     (inCap N x + pktCap N x + MainSettledFieldCm.fee 1 1 (MainSettledProbeCountCm.count (P N x)) + 2) ^ e1 + 100) + 1 +
    (pktCap N x + (dataBound N x + width (probesFn N x) + 20) +
      MainSettledSettingCm.fee N (n N x) k 1 (BitYBaseCalls.initCost N (n N x) (Q N x) (r N x))
        (Kfn N x) (Bfn N x) + 2) ^ e2 + 100
  have hDecFeeRate : Rate 0 (fun N x =>
      CompactSourcePlanCm.decodeFee ((rows N x).reverse.map fun y => .pair y .nil)) := by
    apply (((Rate.c 2).left hRowsW).add (Rate.c 11)).mono
    filter_upwards [hPool, hMatched] with N hP hM
    intro x
    letI : NeZero N := ⟨(hPos N x).ne'⟩
    have hLen1 : (rows N x).reverse.length = 1 := by
      rw [List.length_reverse, ← (hM x).length_eq, RetimedMainNoisePoolCm.length_eq (hP x)]
    unfold CompactSourcePlanCm.decodeFee
    change 2 * width (AcceptedFieldArchiveCm.cells (rows N x).reverse) +
      ((rows N x).reverse.map fun y => T.pair y .nil).length + 10 ≤ _
    rw [List.length_map, hLen1]
  have hFieldFeeRate : Rate 0 (fun N x => MainSettledFieldCm.fee 1 1 (MainSettledProbeCountCm.count (P N x))) := by
    unfold MainSettledFieldCm.fee AcceptedFieldArchiveCm.lapFee
    exact (((hCountP.add (Rate.c 1)).left (((Rate.c 15).left hCountP.size).add (Rate.c 30))).add (Rate.c 300)).mono
      (Eventually.of_forall fun N x => by
        have hcb := MainSettledProbeCountCm.count_bound (MainSettledProbeCountCm.count (P N x))
        have hs1 : Nat.size 1 = 1 := by decide
        omega)
  have hReadPriceRate : Rate 0 readPrice := by
    have hPart1 := (((Rate.c 3).left hRowsW).add (Rate.c 5)).add (hDecFeeRate.add (Rate.c 1))
    have hPart2 := (((((Rate.c 5).left hRawW).add (Rate.c 10)).add
      (((Rate.c 5).left hHdrW).add (Rate.c 10))).add (((Rate.c 2).left hOptW).add (Rate.c 7))).add
      ((((hInBoundRate.add hPktBoundRate).add hFieldFeeRate).add (Rate.c 2)).pow e1 |>.add (Rate.c 100))
    have hPart3 := ((((hPktBoundRate.add ((hDataBoundRate.add hProbesW).add (Rate.c 20))).add
      hSetFeeRate).add (Rate.c 2)).pow e2).add (Rate.c 100)
    exact ((hPart1.add (hPart2.add (Rate.c 1))).add hPart3).mono
      (Eventually.of_forall fun N x => by dsimp only [readPrice, pktCap, inCap]; omega)
  refine ⟨readPrice, field, hReadPriceRate, hKeyRate, ?_⟩
  filter_upwards [hBuilt, hPool, hMatched, hHead, hSameField, hCoeffBits, hFieldBits] with
    N hB hP hM hH hSF hCB hFB
  intro x
  have hG : Good N x := ⟨hB x, hP x, hM x, hH x, hSF x, hCB x, hFB x⟩
  have hFieldEq : field N x = Classical.choose (buildGood N x hG) := dif_pos hG
  have hSpec := Classical.choose_spec (buildGood N x hG)
  obtain ⟨first, wRead, hKeyEq, hMeq, hQeq, hreq, hSF', hXseq, hBadeq, hFW, hDW, hWle, hExec⟩ := hSpec
  rw [hFieldEq]
  refine ⟨hKeyEq, hMeq, hQeq, hreq, hSF', hXseq, hBadeq, hExec.mono (hWle.trans ?_)⟩
  -- Compare `MainSettledReadCm.fee + 1 + TreeIO.bill` against `readPrice N x`
  have hPktLe : width (MainSettledFieldCm.packet N (n N x) (MainSettledSettingCm.options k .nil)
      (uFn N x) first (probesFn N x)) ≤ pktCap N x := by
    unfold MainSettledFieldCm.packet pktCap
    simp only [TreeIO.pair_width]
    omega
  have hRdrInLe : width (MainSettledSettingCm.readerInput N (n N x) k (uFn N x) first (probesFn N x) .nil) ≤
      pktCap N x := hPktLe
  have hKeyLe : width (Classical.choose (buildGood N x hG)).key ≤ dataBound N x + width (probesFn N x) + 20 := by
    have hDW' : width (Classical.choose (buildGood N x hG)).data ≤ dataBound N x := hDW
    calc width (Classical.choose (buildGood N x hG)).key
        = width (MainSettledSettingCm.carry (Classical.choose (buildGood N x hG)).data .nil (probesFn N x)) :=
          congrArg TreeIO.width hKeyEq
      _ = (1 + (1 + 1 + 1) + 1) + (width (Classical.choose (buildGood N x hG)).data +
            (1 + width (probesFn N x) + 1) + 1) + 1 := by
          simp only [MainSettledSettingCm.carry, TreeIO.pair_width, TreeIO.nil_width]
      _ ≤ (1 + (1 + 1 + 1) + 1) + (dataBound N x + (1 + width (probesFn N x) + 1) + 1) + 1 := by
          gcongr
      _ ≤ dataBound N x + width (probesFn N x) + 20 := by omega
  have hBill1 : TreeIO.bill MainSettledFieldCm.program
      (MainSettledFieldCm.input (MainSettledSettingCm.options k .nil)
        (RetimedMainNoiseResidentCm.header (σ N x) N (n N x) (Q N x) (r N x) (uFn N x))
        (MainSettledProbeCountCm.raw (P N x) (book N x))
        (AcceptedFieldArchiveCm.cells (rows N x).reverse))
      (MainSettledFieldCm.packet N (n N x) (MainSettledSettingCm.options k .nil)
        (uFn N x) first (probesFn N x)) true
      (MainSettledFieldCm.fee ((rows N x).reverse.map fun y => T.pair y .nil).length 1
        (MainSettledProbeCountCm.count (P N x))) ≤
      (inCap N x + pktCap N x + MainSettledFieldCm.fee 1 1 (MainSettledProbeCountCm.count (P N x)) + 2) ^ e1 := by
    letI : NeZero N := ⟨(hPos N x).ne'⟩
    have hLen1 : ((rows N x).reverse.map fun y => T.pair y .nil).length = 1 := by
      rw [List.length_map, List.length_reverse, ← (hM x).length_eq, RetimedMainNoisePoolCm.length_eq (hP x)]
    rw [hLen1]
    have hSp1 := (TreeIO.each MainSettledFieldCm.program).choose_spec
      (MainSettledFieldCm.input (MainSettledSettingCm.options k .nil)
        (RetimedMainNoiseResidentCm.header (σ N x) N (n N x) (Q N x) (r N x) (uFn N x))
        (MainSettledProbeCountCm.raw (P N x) (book N x))
        (AcceptedFieldArchiveCm.cells (rows N x).reverse))
      (MainSettledFieldCm.packet N (n N x) (MainSettledSettingCm.options k .nil)
        (uFn N x) first (probesFn N x)) true
      (MainSettledFieldCm.fee 1 1 (MainSettledProbeCountCm.count (P N x)))
    refine (Nat.le_add_right _ 2).trans (hSp1.trans (Nat.pow_le_pow_left ?_ e1))
    change inCap N x + width (MainSettledFieldCm.packet N (n N x) (MainSettledSettingCm.options k .nil)
        (uFn N x) first (probesFn N x)) + MainSettledFieldCm.fee 1 1 (MainSettledProbeCountCm.count (P N x)) + 2 ≤ _
    omega
  have hBill2 : TreeIO.bill MainSettledSettingCm.program
      (MainSettledSettingCm.readerInput N (n N x) k (uFn N x) first (probesFn N x) .nil)
      (Classical.choose (buildGood N x hG)).key true
      (MainSettledSettingCm.fee N (n N x) k 1 (BitYBaseCalls.initCost N (n N x) (Q N x) (r N x))
        (Kfn N x) (Bfn N x)) ≤
      (pktCap N x + (dataBound N x + width (probesFn N x) + 20) +
        MainSettledSettingCm.fee N (n N x) k 1 (BitYBaseCalls.initCost N (n N x) (Q N x) (r N x))
          (Kfn N x) (Bfn N x) + 2) ^ e2 := by
    have hSp2 := (TreeIO.each MainSettledSettingCm.program).choose_spec
      (MainSettledSettingCm.readerInput N (n N x) k (uFn N x) first (probesFn N x) .nil)
      (Classical.choose (buildGood N x hG)).key true
      (MainSettledSettingCm.fee N (n N x) k 1 (BitYBaseCalls.initCost N (n N x) (Q N x) (r N x))
        (Kfn N x) (Bfn N x))
    exact (Nat.le_add_right _ 2).trans (hSp2.trans (Nat.pow_le_pow_left (by omega) e2))
  have hArchLe : (settledFn N x CompactSourcePlanCm.archivePort).length ≤
      width (AcceptedFieldArchiveCm.cells (rows N x).reverse) := by
    have hA : settledFn N x CompactSourcePlanCm.archivePort =
        FieldArchiveDecodeCm.archive ((rows N x).reverse.map fun y => .pair y .nil) := by
      simp only [settledFn, RetimedMainNoiseResidentCm.settled, CompactSourcePlanCm.archivePort,
        FreshSetupEntryCm.bank, FreshSetupPhaseCm.output, FreshSetupPhaseCm.bank,
        FieldArchiveDecodeCm.archive, LiveSharedPoolCm.archiveRows, List.flatMap_map, List.append_nil]
      rfl
    rw [hA]
    exact Wave3GConcreteAuxWideSetupBoundsCm.archive_length_le_cells (rows N x).reverse
  have hBookLe : (settledFn N x CompactSourcePlanCm.bookPort).length =
      width (MainSettledProbeCountCm.raw (P N x) (book N x)) := by
    change (tape (MainSettledProbeCountCm.raw (P N x) (book N x))).length = _
    exact TreeIO.tape_len _
  have hHdrLe : (settledFn N x CompactSourcePlanCm.headerPort).length =
      width (RetimedMainNoiseResidentCm.header (σ N x) N (n N x) (Q N x) (r N x) (uFn N x)) := by
    change (tape (RetimedMainNoiseResidentCm.header (σ N x) N (n N x) (Q N x) (r N x) (uFn N x))).length = _
    exact TreeIO.tape_len _
  have hOptLen : (tape (MainSettledSettingCm.options k .nil)).length =
      width (MainSettledSettingCm.options k .nil) := TreeIO.tape_len _
  unfold MainSettledReadCm.fee CompactSourcePlanCm.prepareFee readPrice
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right ?_ 1) hBill2) (Nat.le_add_right _ 100)
  omega

end MainSettledReadSection

end Wave3GConcreteGoldenStage1Cm
