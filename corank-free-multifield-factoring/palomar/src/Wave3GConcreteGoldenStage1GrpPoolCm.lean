/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage1GrpRecCm
import all WideActualFreshSetupGeometryCm
import all WideLiteralFreshSeedCm

@[expose] public section

/-! Golden Witness Part 1 — GroupedAux Pool Trace & Work Rate (`Rate (15 / 8)`). -/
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
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 178000
set_option linter.style.haveILetI false

attribute [local irreducible] CofinalSplitPrivateColumnPlanCm.literal WideEnumeratedCofinalPlanCm.plan
  WideLiteralFreshSeedCm.actual BitYBaseCalls.initBody
  Wave3GCompactProbeMount.encoded FreshAddressTapeCm.header SharedSlotTapeCm.header
  RetimedMainNoiseSlotCm.header AddressPoolCm.seed
  groupedStepCap LiveSharedPoolCm.price Wave3GExactAuxDegree.degree
  WideActualFreshSetupGeometryCm.closure

/-! ##### Bundle 2a: GroupedAux Pool Trace & Work Rate (`Rate (15 / 8)`) -/

theorem stage1_grouped_pool_bundle
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (hAuxLe : (value column.auxiliaryCount : ℝ) ≤ 13 / 100) :
    let X := Stage1Point rh grh column privateRates k
    let pF := pFam rh grh column privateRates margin k
    ∃ (grpRows : ∀ N, X N → List T) (grpCoins : ∀ N, X N → List Bool) (grpFieldWork : Cost X),
      Rate (13 / 100) (fun N pt => CofinalGroupedAuxCm.fields (pF N pt)) ∧
      Rate (13 / 100) (fun N pt => width (AcceptedFieldArchiveCm.cells (grpRows N pt))) ∧
      Rate (15 / 8) grpFieldWork ∧
      ∀ N (pt : X N),
        letI : Fact (2 < pt.u) := pt.hu
        letI : Fact (2 < pt.v) := pt.hv
        letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
        letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
        GroupedAuxPoolCm.Trace
          (tape (ScanReader.buffer (FreshAddressTapeCm.header N (CofinalGroupedAuxCm.height (pF N pt))) []))
          (tape (AddressPoolCm.seed N (nGrp N)
            (WideActualFreshSetupGeometryCm.closure N (nGrp N) (CofinalGroupedAuxCm.height (pF N pt)))))
          (CofinalGroupedAuxCm.fields (pF N pt)) (GroupedAuxNumeralsCm.groups N)
          [] (FieldArchiveDecodeCm.archive ((grpRows N pt).map fun y => .pair y .nil))
          (streamOfList pt.opened.main.afterMainProbe) (grpCoins N pt) (grpFieldWork N pt) ∧
        List.Forall₂ (OutcomeR N (Strong (nGrp N)))
          ((pt.opened.groupedPool.gs.flatMap
            (Wave3GConcreteOpeningWiringCm.groupOutcomes (pt.u * pt.v) (nGrp (pt.u * pt.v)))).reverse.map
            (fun o => pt.huv ▸ o))
          (grpRows N pt) ∧
        (grpRows N pt).length ≤ GroupedAuxNumeralsCm.groups N * CofinalGroupedAuxCm.fields (pF N pt) ∧
        pt.opened.main.afterMainProbe = grpCoins N pt ++ pt.opened.groupedPool.afterGroupedPool := by
  intro X pF
  have hGrpHeight := hGrpHeight_eq rh grh column privateRates margin k
  have hGrpFields := hGrpFields_eq rh grh column privateRates margin k
  have hMGrpLe : ∀ N (pt : X N), CofinalGroupedAuxCm.height (pF N pt) ≤ N := by
    intro N pt; rw [hGrpHeight N pt]; exact mGrp_le_self N (pt.huv ▸ pt.pos)
  let grpRows : ∀ N, X N → List T := fun N pt =>
    letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
    ((grp_rec_exists rh grh column privateRates margin k N pt).choose.flatMap
      NarrowGroupedStripChronologyCm.Receipt.rows).reverse
  let grpCoins : ∀ N, X N → List Bool := fun N pt =>
    letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
    (grp_rec_exists rh grh column privateRates margin k N pt).choose.flatMap
      NarrowGroupedStripChronologyCm.Receipt.coins
  let grpFieldWork : Cost X := fun N pt =>
    letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
    ((grp_rec_exists rh grh column privateRates margin k N pt).choose.map
      NarrowGroupedStripChronologyCm.price).sum
  have hGrpFieldsRate : Rate (13 / 100) (fun N pt => CofinalGroupedAuxCm.fields (pF N pt)) := by
    have hauxQ : value column.auxiliaryCount ≤ (13 / 100 : ℚ) :=
      (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hAuxLe)
    have hu13 : Rate (X := X) (13 / 100) (fun N _ => LatePrivateCutoffs.units (13 / 100) N) := by
      have h := RetimedMainFloorSharpRateCm.units_rate (X := X) (b := (13 / 100 : ℚ)) (by norm_num)
      simpa only [Rat.cast_div, Rat.cast_ofNat] using h
    have h1 : Rate (X := X) (13 / 100) (fun N _ => auxCount column N) := by
      apply hu13.mono
      exact Eventually.of_forall fun N _ => by
        unfold auxCount LatePrivateCutoffs.units
        apply Nat.pow_le_pow_right (by decide)
        apply Nat.ceil_mono
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hauxQ (Nat.cast_nonneg _)) (by norm_num)
    exact h1.mono (Eventually.of_forall fun N pt => by rw [hGrpFields N pt])
  have hGrpDegRate : Rate 0 (fun N (_ : X N) => nGrp N) :=
    Rate.bits.mono (by filter_upwards [nGrp_le_size_ev] with N h _; exact h)
  have hGrpHtRate : Rate 0 (fun N pt => (CofinalGroupedAuxCm.height (pF N pt)).size) :=
    Rate.bits.mono (Eventually.of_forall fun N pt => Nat.size_le_size (hMGrpLe N pt))
  have hGrpURate : Rate 0 (fun N pt =>
      width (WideActualFreshSetupGeometryCm.closure N (nGrp N) (CofinalGroupedAuxCm.height (pF N pt)))) := by
    have hP := WideActualFreshSetupGeometryCm.rate hGrpDegRate hGrpHtRate
    exact hP.mono (Eventually.of_forall fun N pt =>
      closure_width_le_payload N (nGrp N) (CofinalGroupedAuxCm.height (pF N pt)) _)
  have hGrpRoomRate : Rate 0 (fun N (_ : X N) => NarrowGroupedArchiveRateCm.physicalRoom N (nGrp N)) :=
    NarrowGroupedArchiveRateCm.room_rate _ hGrpDegRate
  have hGrpCellsRate : Rate (13 / 100) (fun N pt => width (AcceptedFieldArchiveCm.cells (grpRows N pt))) := by
    have hGroups : Rate (X := X) 0 (fun N _ => GroupedAuxNumeralsCm.groups N) := (Rate.c 8).left Rate.bits
    have hBound : Rate (13 / 100) (fun N pt =>
        (GroupedAuxNumeralsCm.groups N * CofinalGroupedAuxCm.fields (pF N pt)) *
          (NarrowGroupedArchiveRateCm.physicalRoom N (nGrp N) + 3) + 1) :=
      ((hGroups.left hGrpFieldsRate).right (hGrpRoomRate.add (Rate.c 3))).add ((Rate.c 1).widen (by norm_num))
    apply hBound.mono
    exact Eventually.of_forall fun N pt => by
      have hSpec := (grp_rec_exists rh grh column privateRates margin k N pt).choose_spec
      have hW := cells_width_bound (grpRows N pt)
        (NarrowGroupedArchiveRateCm.physicalRoom N (nGrp N))
        (fun y hy => hSpec.2.2.2.2.1 y (List.mem_reverse.mp hy))
      have hLen : (grpRows N pt).length ≤ GroupedAuxNumeralsCm.groups N * CofinalGroupedAuxCm.fields (pF N pt) := by
        dsimp only [grpRows]; rw [List.length_reverse]; exact hSpec.2.2.2.1
      exact hW.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hLen) 1)
  have hGrpFieldWorkRate : Rate (15 / 8) grpFieldWork := by
    let Qmax : Cost X := fun N pt => (grp_argmax_exists rh grh column privateRates margin k N pt).choose
    let rmax : Cost X := fun N pt => (grp_argmax_exists rh grh column privateRates margin k N pt).choose_spec.choose
    have hMaxPrice : Rate (13 / 100) (fun N pt =>
        LiveSharedPoolCm.price N (nGrp N) (Qmax N pt) (rmax N pt) 1
          (BitYBaseCalls.initCost N (nGrp N) (Qmax N pt) (rmax N pt))
          (BitYBaseCalls.fee N (nGrp N) (Qmax N pt) (rmax N pt) + 60)
          (NarrowGroupedArchiveRateCm.physicalRoom N (nGrp N))
          (CofinalGroupedAuxCm.fields (pF N pt))
          (WideActualFreshSetupGeometryCm.closure N (nGrp N) (CofinalGroupedAuxCm.height (pF N pt)))) :=
      liveSharedPool_price_rate _ Qmax rmax _ _ _ hGrpDegRate
        (Eventually.of_forall fun N pt => (grp_argmax_exists rh grh column privateRates margin k N pt).choose_spec.choose_spec.1)
        (Eventually.of_forall fun N pt => (grp_argmax_exists rh grh column privateRates margin k N pt).choose_spec.choose_spec.2.1)
        hGrpRoomRate hGrpURate hGrpFieldsRate
    have hStepCap : Rate (13 / 100) (fun N pt =>
        groupedStepCap N (CofinalGroupedAuxCm.height (pF N pt)) (nGrp N)
          (CofinalGroupedAuxCm.fields (pF N pt))
          (WideActualFreshSetupGeometryCm.closure N (nGrp N) (CofinalGroupedAuxCm.height (pF N pt)))) :=
      groupedStepCap_rate _ _ _ (Eventually.of_forall hMGrpLe) hGrpDegRate hGrpFieldsRate
    have hGroups : Rate (X := X) 0 (fun N _ => GroupedAuxNumeralsCm.groups N) := (Rate.c 8).left Rate.bits
    apply ((hGroups.left (hStepCap.add hMaxPrice)).widen (by norm_num : (13 / 100 : ℝ) ≤ 15 / 8)).mono
    exact Eventually.of_forall fun N pt => by
      letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
      have hSpec := (grp_rec_exists rh grh column privateRates margin k N pt).choose_spec
      have hArg := (grp_argmax_exists rh grh column privateRates margin k N pt).choose_spec.choose_spec.2.2
      have hEqU := grp_closure_eq N (nGrp N) (CofinalGroupedAuxCm.height (pF N pt))
      have hCapEq := congrArg (groupedStepCap N (CofinalGroupedAuxCm.height (pF N pt)) (nGrp N)
        (CofinalGroupedAuxCm.fields (pF N pt))) hEqU
      have hPriceEq := congrArg (fun u =>
        (pt.opened.groupedPool.gs.map fun g =>
          LiveSharedPoolCm.price N (nGrp N) (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2) 1
            (BitYBaseCalls.initCost N (nGrp N) (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2))
            (BitYBaseCalls.fee N (nGrp N) (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2) + 60)
            (NarrowGroupedArchiveRateCm.physicalRoom N (nGrp N))
            (CofinalGroupedAuxCm.fields (pF N pt)) u).foldr max 0) hEqU
      refine hSpec.2.2.2.2.2.trans (Nat.mul_le_mul_left _ ?_)
      rw [hCapEq, hPriceEq]
      exact Nat.add_le_add_left hArg _
  refine ⟨grpRows, grpCoins, grpFieldWork, hGrpFieldsRate, hGrpCellsRate, hGrpFieldWorkRate, fun N pt => ?_⟩
  letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
  letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
  letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
  have hSpec := (grp_rec_exists rh grh column privateRates margin k N pt).choose_spec
  have hTr0 := NarrowGroupedStripChronologyCm.trace
    (grp_rec_exists rh grh column privateRates margin k N pt).choose []
    (streamOfList pt.opened.main.afterMainProbe)
    (covers_prefix_of_append (by rw [← hSpec.2.2.1]; exact covers_streamOfList _))
  rw [hSpec.1] at hTr0
  have hCfgEq := congrArg (fun u => tape (AddressPoolCm.seed N (nGrp N) u))
    (grp_closure_eq N (nGrp N) (CofinalGroupedAuxCm.height (pF N pt)))
  have hTr1 : GroupedAuxPoolCm.Trace
      (tape (ScanReader.buffer (FreshAddressTapeCm.header N (CofinalGroupedAuxCm.height (pF N pt))) []))
      (tape (AddressPoolCm.seed N (nGrp N)
        (WideActualFreshSetupGeometryCm.closure N (nGrp N) (CofinalGroupedAuxCm.height (pF N pt)))))
      (CofinalGroupedAuxCm.fields (pF N pt)) (GroupedAuxNumeralsCm.groups N)
      [] (LiveSharedPoolCm.archiveRows
        ((grp_rec_exists rh grh column privateRates margin k N pt).choose.flatMap
          NarrowGroupedStripChronologyCm.Receipt.rows) [])
      (streamOfList pt.opened.main.afterMainProbe) (grpCoins N pt) (grpFieldWork N pt) := by
    rw [← hCfgEq]
    exact hTr0
  rw [archiveRows_eq_archive] at hTr1
  have hR := NarrowGroupedStripChronologyCm.rows
    (grp_rec_exists rh grh column privateRates margin k N pt).choose
  rw [hSpec.2.1, ← List.map_reverse] at hR
  refine ⟨hTr1, hR, ?_, hSpec.2.2.1⟩
  dsimp only [grpRows]; rw [List.length_reverse]; exact hSpec.2.2.2.1

end Wave3GConcreteGoldenStage1Cm
