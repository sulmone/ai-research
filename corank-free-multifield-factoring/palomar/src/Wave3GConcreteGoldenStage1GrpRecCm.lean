/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage1MainCm
import all FreshSeedMountCm
import all WideActualFreshSetupGeometryCm
import all WideLiteralFreshSeedCm

@[expose] public section

/-! Golden Witness Part 1 — GroupedAux Receipt & Argmax Helpers. -/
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

lemma mGrp_le_self (N : ℕ) (hpos : 0 < N) : MGrp N ≤ N := by
  unfold MGrp AuxiliaryPrintedScales.height
  rw [← Wave3GExactAuxDegree.exact N hpos]
  exact floor_rpow_inv_le N _ (by unfold Wave3GExactAuxDegree.degree; omega)

lemma nGrp_le_size_ev : ∀ᶠ N : ℕ in atTop, nGrp N ≤ N.size := by
  filter_upwards [eventually_gt_atTop 0,
    NativeProbeActualMetadata.degree_half_eventually (δ := Coppersmith.kappa_u)
      (by linarith only [Coppersmith.kappa_u_bounds.1])] with N hpos hHalf
  change Wave3GExactAuxDegree.degree N - 2 ≤ N.size
  rw [Wave3GExactAuxDegree.exact N hpos]; omega

lemma archiveRows_eq_archive (rows : List T) :
    LiveSharedPoolCm.archiveRows rows [] =
      FieldArchiveDecodeCm.archive (rows.reverse.map fun y => .pair y .nil) := by
  simp only [LiveSharedPoolCm.archiveRows, FieldArchiveDecodeCm.archive,
    List.flatMap_map, List.append_nil]; rfl

lemma grp_closure_eq (N n h : ℕ) :
    T.pair (.lam BitYBaseCalls.initBody) (FreshSeedMountCm.config n (WideLiteralFreshSeedCm.actual N n h)) =
      WideActualFreshSetupGeometryCm.closure N n h := by rfl

attribute [local irreducible] CofinalSplitPrivateColumnPlanCm.literal WideEnumeratedCofinalPlanCm.plan
  WideLiteralFreshSeedCm.actual BitYBaseCalls.initBody
  Wave3GCompactProbeMount.encoded FreshAddressTapeCm.header SharedSlotTapeCm.header
  RetimedMainNoiseSlotCm.header AddressPoolCm.seed
  groupedStepCap LiveSharedPoolCm.price Wave3GExactAuxDegree.degree
  WideActualFreshSetupGeometryCm.closure

theorem grp_rec_exists
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (N : ℕ) (pt : Stage1Point rh grh column privateRates k N) :
    letI : Fact (2 < pt.u) := pt.hu
    letI : Fact (2 < pt.v) := pt.hv
    letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
    letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
    let p := pFam rh grh column privateRates margin k N pt
    let h := CofinalGroupedAuxCm.height p
    let cnt := CofinalGroupedAuxCm.fields p
    let grps := GroupedAuxNumeralsCm.groups N
    let u := T.pair (.lam BitYBaseCalls.initBody)
      (FreshSeedMountCm.config (nGrp N) (WideLiteralFreshSeedCm.actual N (nGrp N) h))
    let hHdr := tape (ScanReader.buffer (FreshAddressTapeCm.header N h) [])
    let cfg := tape (AddressPoolCm.seed N (nGrp N) u)
    ∃ xs : List (NarrowGroupedStripChronologyCm.Receipt N h (nGrp N) cnt hHdr cfg),
      xs.length = grps ∧
      xs.flatMap NarrowGroupedStripChronologyCm.Receipt.outcomes =
        (pt.opened.groupedPool.gs.flatMap
          (Wave3GConcreteOpeningWiringCm.groupOutcomes (pt.u * pt.v) (nGrp (pt.u * pt.v)))).map
          (fun o => pt.huv ▸ o) ∧
      pt.opened.main.afterMainProbe =
        xs.flatMap NarrowGroupedStripChronologyCm.Receipt.coins ++ pt.opened.groupedPool.afterGroupedPool ∧
      (xs.flatMap NarrowGroupedStripChronologyCm.Receipt.rows).length ≤ grps * cnt ∧
      (∀ y ∈ xs.flatMap NarrowGroupedStripChronologyCm.Receipt.rows,
        width y ≤ NarrowGroupedArchiveRateCm.physicalRoom N (nGrp N)) ∧
      (xs.map NarrowGroupedStripChronologyCm.price).sum ≤
        grps * (groupedStepCap N h (nGrp N) cnt u +
          (pt.opened.groupedPool.gs.map fun g =>
            LiveSharedPoolCm.price N (nGrp N) (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2) 1
              (BitYBaseCalls.initCost N (nGrp N) (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2))
              (BitYBaseCalls.fee N (nGrp N) (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2) + 60)
              (NarrowGroupedArchiveRateCm.physicalRoom N (nGrp N)) cnt u).foldr max 0) := by
  have hGrpHeight := hGrpHeight_eq rh grh column privateRates margin k
  have hGrpFields := hGrpFields_eq rh grh column privateRates margin k
  rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
  letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
  let pt' : Stage1Point rh grh column privateRates k (u * v) :=
    ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
  have hMLe : CofinalGroupedAuxCm.height (pFam rh grh column privateRates margin k (u * v) pt') ≤ u * v := by
    rw [hGrpHeight (u * v) pt']; exact mGrp_le_self (u * v) pos
  have hRead := opened.groupedPool.hGroupedPool
  unfold rGroupedPool at hRead
  rw [← hGrpHeight (u * v) pt', ← hGrpFields (u * v) pt'] at hRead
  obtain ⟨xs, hL, hOut, hSp, hRL, hW, hPr⟩ :=
    grouped_pool_receipts
      (WideLiteralFreshSeedCm.build (u * v) (nGrp (u * v))
        (CofinalGroupedAuxCm.height (pFam rh grh column privateRates margin k (u * v) pt'))).1 hMLe hRead
  exact ⟨xs, hL, hOut.trans (List.map_id' _).symm, hSp, hRL, hW, hPr⟩

private lemma pool_group_mem_le {N M n count : ℕ} [NeZero N] (hM : M ≤ N)
    {grps : ℕ} {bs rem : List Bool}
    {ls : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))}
    (hRead : (FreshAuxPaidPoolCm.pool (GroupedAuxFairCm.group N M n count) grps).read bs = some (ls, rem))
    {q : GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients}
    (hMem : some q ∈ ls) : q.1.1 ≤ N ∧ q.1.2 ≤ N := by
  induction grps generalizing bs rem ls with
  | zero =>
    have hEq := Option.some.inj hRead; cases hEq; cases hMem
  | succ k' ih =>
    rw [FreshAuxPaidPoolCm.pool, Reader.execute_bind] at hRead
    cases h1 : (GroupedAuxFairCm.group N M n count).read bs with
    | none => rw [h1] at hRead; cases hRead
    | some p1 =>
      obtain ⟨g1, mid1⟩ := p1
      rw [h1] at hRead; dsimp only at hRead
      rw [Reader.execute_bind] at hRead
      cases h2 : (FreshAuxPaidPoolCm.pool (GroupedAuxFairCm.group N M n count) k').read mid1 with
      | none => rw [h2] at hRead; cases hRead
      | some p2 =>
        obtain ⟨ls', rem''⟩ := p2
        rw [h2] at hRead; dsimp only at hRead
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hRead)
        rcases List.mem_cons.mp hMem with rfl | hTl
        · obtain ⟨_, hAddr, _⟩ := GroupedAuxReachedLawCm.raw_row h1
          exact WideSetupArchiveWidthRateCm.accepted_addresses hM hAddr
        · exact ih h2 hTl

private lemma list_foldr_max_exists {α : Type} (f : ℕ → ℕ → ℕ) (a b : α → ℕ) (N : ℕ)
    (ls : List α) (h : ∀ g ∈ ls, a g ≤ N ∧ b g ≤ N) :
    ∃ Q0 r0, Q0 ≤ N ∧ r0 ≤ N ∧ (ls.map fun g => f (a g) (b g)).foldr max 0 ≤ f Q0 r0 := by
  induction ls with
  | nil => exact ⟨0, 0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | cons g gs' ih =>
    obtain ⟨Q1, r1, hQ1, hR1, hF1⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨hQ0, hR0⟩ := h g List.mem_cons_self
    simp only [List.map_cons, List.foldr_cons]
    by_cases hle : f (a g) (b g) ≤ f Q1 r1
    · exact ⟨Q1, r1, hQ1, hR1, max_le hle hF1⟩
    · exact ⟨a g, b g, hQ0, hR0, max_le le_rfl (hF1.trans (Nat.le_of_not_le hle))⟩

theorem grp_argmax_exists
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (N : ℕ) (pt : Stage1Point rh grh column privateRates k N) :
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    let p := pFam rh grh column privateRates margin k N pt
    ∃ Q0 r0, Q0 ≤ N ∧ r0 ≤ N ∧
      (pt.opened.groupedPool.gs.map fun g =>
        LiveSharedPoolCm.price N (nGrp N)
          (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2) 1
          (BitYBaseCalls.initCost N (nGrp N) (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2))
          (BitYBaseCalls.fee N (nGrp N) (g.elim 0 fun p => p.1.1) (g.elim 0 fun p => p.1.2) + 60)
          (NarrowGroupedArchiveRateCm.physicalRoom N (nGrp N))
          (CofinalGroupedAuxCm.fields p)
          (WideActualFreshSetupGeometryCm.closure N (nGrp N) (CofinalGroupedAuxCm.height p))).foldr max 0 ≤
      LiveSharedPoolCm.price N (nGrp N) Q0 r0 1
        (BitYBaseCalls.initCost N (nGrp N) Q0 r0)
        (BitYBaseCalls.fee N (nGrp N) Q0 r0 + 60)
        (NarrowGroupedArchiveRateCm.physicalRoom N (nGrp N))
        (CofinalGroupedAuxCm.fields p)
        (WideActualFreshSetupGeometryCm.closure N (nGrp N) (CofinalGroupedAuxCm.height p)) := by
  letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
  let p := pFam rh grh column privateRates margin k N pt
  refine list_foldr_max_exists
    (fun Q0 r0 => LiveSharedPoolCm.price N (nGrp N) Q0 r0 1
      (BitYBaseCalls.initCost N (nGrp N) Q0 r0)
      (BitYBaseCalls.fee N (nGrp N) Q0 r0 + 60)
      (NarrowGroupedArchiveRateCm.physicalRoom N (nGrp N))
      (CofinalGroupedAuxCm.fields p)
      (WideActualFreshSetupGeometryCm.closure N (nGrp N) (CofinalGroupedAuxCm.height p)))
    (fun g => g.elim 0 fun p => p.1.1) (fun g => g.elim 0 fun p => p.1.2) N
    pt.opened.groupedPool.gs ?_
  rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
  letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
  rintro (_ | q) hg
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · exact pool_group_mem_le (mGrp_le_self (u * v) pos) opened.groupedPool.hGroupedPool hg

end Wave3GConcreteGoldenStage1Cm
