/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage1MainCm
public import PrivateThenSetupCm
import all GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
import all BitSeedSelection
import all AddressPoolCm
public import FreshAuxAfterMainCm
import all Wave3GConcreteGoldenStage1PoolsCm

@[expose] public section

/-! Golden Witness Part 1 — Unified Stage-1 Opening Theorem.
Re-exports all Stage-1 declarations from `Wave3GConcreteGoldenStage1BaseCm` and
`Wave3GConcreteGoldenStage1PoolsCm` in `namespace Wave3GConcreteGoldenStage1Cm`,
and proves `stage1_golden_opening` with `#print axioms` verification. -/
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
open PrivateThenSetupCm (privateLink setupLink)
open GroupedAuxAfterMainCm (front aux)
open private stopped from GroupedAuxAfterMainCm
open CofinalGroupedAndWideCm (oldLink wide)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart privateStart firstRest groupedRest preludeRest)
open private mainTime_eq from BitSeedSelection
open private flag stop from AddressPoolCm
open FreshAuxAfterMainCm (restore)
open private preparePrice_mono_bound liveSharedPool_idle_room_bound from Wave3GConcreteGoldenStage1PoolsCm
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
  groupedStepCap LiveSharedPoolCm.price



/-! ##### Bundle 3: Wide Setup (`Rate (15 / 8)`) + Compact-Port Preservation -/

theorem stage1_wide_bundle
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    (colEq : value column.base = room.common)
    (hWideBudgets :
      let X := Stage1Point rh grh column privateRates k
      let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
      Stage1ProbeBudgets (X := X)
        (fun N pt => CofinalWideNumericCm.probeWidth
          (splitQuery column privateRates margin N (pt.huv ▸ pt.pos)))
        (fun N _ => nWide (B column) N)
        (fun _ _ => 0)
        (fun N pt =>
          letI : Fact (2 < pt.u) := pt.hu
          letI : Fact (2 < pt.v) := pt.hv
          letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
          letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
          pt.huv ▸ pt.opened.wide.PWide)
        ok
        (fun N pt =>
          letI : Fact (2 < pt.u) := pt.hu
          letI : Fact (2 < pt.v) := pt.hv
          letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
          letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
          [.row (pt.huv ▸ pt.opened.wide.leafWide)])) :
    let X := Stage1Point rh grh column privateRates k
    ∃ (wWideSetup : Cost X)
      (cWideFn : ∀ N, X N → List Bool)
      (outWideFn : ∀ N, X N → Store CofinalGroupedAndWideCm.Wide Cell)
      (wideTapeFn : ∀ N, X N → Store FreshAuxProbeMountCm.Tape Cell)
      (wideRawFn : ∀ N, X N → T),
      Rate (15 / 8) wWideSetup ∧
      ∀ᶠ N : ℕ in atTop, ∀ pt : X N,
        letI : Fact (2 < pt.u) := pt.hu
        letI : Fact (2 < pt.v) := pt.hv
        letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
        let q := qFam rh grh column privateRates margin k N pt
        let j := ScheduledNativeClockCm.packedIndex k N
        let f := ScheduledNativeClockCm.cutoff k N
        pt.opened.groupedProbe.afterGroupedProbe = cWideFn N pt ++ pt.opened.wide.afterWideProbe ∧
        CofinalWideSetupCm.block.Exec (CofinalWideSetupCm.initial q j f)
          (outWideFn N pt) (cWideFn N pt) (wWideSetup N pt) ∧
        outWideFn N pt FreshAuxAfterMainCm.auxSaved = tape (ProbePlanNumbersCm.saved q) ∧
        outWideFn N pt WideDirectContextWireCm.geometryAt =
          tape (FreshSetupPacketCm.payload N (CofinalWideNumericCm.level q) (CofinalWideNumericCm.height q) 1
            (WideEnumeratedSetupReceiptCm.closure (CofinalWideNumericCm.level q)
              (WideLiteralFreshSeedCm.actual N (CofinalWideNumericCm.level q) (CofinalWideNumericCm.height q)))) ∧
        outWideFn N pt (FreshAuxAfterMainCm.auxPublic .x) = Compact.bin N ∧
        outWideFn N pt (FreshAuxAfterMainCm.auxPublic .j) = Compact.bin j ∧
        outWideFn N pt (FreshAuxAfterMainCm.auxPublic .f) = Compact.bin f ∧
        (∀ i, outWideFn N pt (CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i)) = wideTapeFn N pt i) ∧
        OutcomeR (pt.u * pt.v) (Strong (nWide (B column) (pt.u * pt.v)))
          (.row pt.opened.wide.leafWide) (wideRawFn N pt) ∧
        wideTapeFn N pt (.inl (.inr none)) = FieldArchiveDecodeCm.archive ([wideRawFn N pt].map fun y => .pair y .nil) ∧
        (∀ i, wideTapeFn N pt (.inl (.inl (.inl i))) =
          ScanReader.state pt.opened.wide.wordWide
            (Wave3GCompactProbeMount.encoded pt.opened.wide.PWide
              (some pt.opened.wide.bookWide)) false i) ∧
        wideTapeFn N pt (.inl (.inl (.inr (some false)))) =
          tape (CompactSourceArchivePlanCm.savedHeader (pt.u * pt.v)
            (nWide (B column) (pt.u * pt.v)) 0 0
            (WideActualFreshSetupGeometryCm.closure (pt.u * pt.v)
              (nWide (B column) (pt.u * pt.v)) (MWide (B column) (pt.u * pt.v)))) := by
  intro X
  let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
  let qF := qFam rh grh column privateRates margin k
  have hqN := qFam_N rh grh column privateRates margin k
  have hWideGeom := hWideGeom_eq rh grh column privateRates margin k
  have hMainFixed : ∀ N (pt : X N),
      PlannedCompactSetupCm.schedulePlan (qF N pt) =
        CofinalSplitPrivateColumnPlanCm.literal column privateRates margin :=
    fun N pt => splitQuery_mainFixed column privateRates margin N (pt.huv ▸ pt.pos)
  let jFam : Cost X := fun N _ => ScheduledNativeClockCm.packedIndex k N
  let fFam : Cost X := fun N _ => ScheduledNativeClockCm.cutoff k N
  let wWideStream : ∀ N, X N → Stream := fun _ pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    streamOfList pt.opened.groupedProbe.afterGroupedProbe
  let builtWide : ∀ N, X N → T := fun N pt =>
    WideLiteralFreshSeedCm.actual N (CofinalWideNumericCm.level (qF N pt)) (CofinalWideNumericCm.height (qF N pt))
  have hWideRecEx : ∀ N (pt : X N),
      letI : Fact (2 < pt.u) := pt.hu
      letI : Fact (2 < pt.v) := pt.hv
      letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
      letI : NeZero N := ⟨(pt.huv ▸ pt.pos).ne'⟩
      let h := CofinalWideNumericCm.height (qF N pt)
      let u := WideActualFreshSetupGeometryCm.closure N (CofinalWideNumericCm.level (qF N pt)) h
      let hHdr := tape (ScanReader.buffer (FreshAddressTapeCm.header N h) [])
      let cfg := tape (AddressPoolCm.seed N (CofinalWideNumericCm.level (qF N pt)) u)
      let Q := pt.opened.wide.QWide
      let r := pt.opened.wide.rWide
      ∃ (coins : List Bool) (raw : T) (wWork : ℕ),
        pt.opened.groupedProbe.afterGroupedProbe = coins ++ pt.opened.wide.afterWidePool ∧
        OutcomeR N (Strong (CofinalWideNumericCm.level (qF N pt)))
          (.row ((hWideGeom N pt).1.symm ▸ (pt.huv ▸ pt.opened.wide.leafWide))) raw ∧
        width raw ≤ NarrowGroupedArchiveRateCm.physicalRoom N (CofinalWideNumericCm.level (qF N pt)) ∧
        FreshAuxPoolCm.Trace hHdr cfg 1 [] (FieldArchiveDecodeCm.archive ([raw].map fun y => .pair y .nil))
          (wWideStream N pt) coins wWork ∧
        wWork ≤ groupedStepCap N h (CofinalWideNumericCm.level (qF N pt)) 1 u +
          LiveSharedPoolCm.price N (CofinalWideNumericCm.level (qF N pt)) Q r 1
            (BitYBaseCalls.initCost N (CofinalWideNumericCm.level (qF N pt)) Q r)
            (BitYBaseCalls.fee N (CofinalWideNumericCm.level (qF N pt)) Q r + 60)
            (NarrowGroupedArchiveRateCm.physicalRoom N (CofinalWideNumericCm.level (qF N pt))) 1 u := by
    intro N pt
    rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
    letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
    let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
    have hWG := hWideGeom (u * v) pt'
    let h := CofinalWideNumericCm.height (qF (u * v) pt')
    let uC := T.pair (.lam BitYBaseCalls.initBody)
      (FreshSeedMountCm.config (CofinalWideNumericCm.level (qF (u * v) pt'))
        (WideLiteralFreshSeedCm.actual (u * v) (CofinalWideNumericCm.level (qF (u * v) pt')) h))
    have hBuilt := (WideLiteralFreshSeedCm.build (u * v) (CofinalWideNumericCm.level (qF (u * v) pt')) h).1
    obtain ⟨hInit, middle, base, hQcall, hRcall, hBcall⟩ :=
      FreshSeedMountCm.callbacks hBuilt opened.wide.QWide opened.wide.rWide
    have hAddr := opened.wide.hWideAddr
    have hSlot := opened.wide.hWideSlotRun
    rw [← hWG.2] at hAddr
    have hMWle : h ≤ u * v := by
      dsimp only [h]; rw [hWG.2]; exact hMWideLe_aux column (u * v)
    have hQR := WideSetupArchiveWidthRateCm.accepted_addresses hMWle hAddr
    have hRoomMono := NarrowGroupedArchiveRateCm.room_mono
      (n := CofinalWideNumericCm.level (qF (u * v) pt')) hQR.1 hQR.2
    have hSlot' : SharedRootDrawCm.slotRun (N := u * v)
        (baseForm (u * v) (CofinalWideNumericCm.level (qF (u * v) pt')))
        opened.wide.QWide opened.wide.rWide opened.wide.midWide =
        some (.row (hWG.1.symm ▸ opened.wide.leafWide), opened.wide.afterWidePool) :=
      transport_degree hWG.1.symm opened.wide.PWide opened.wide.leafWide
        (fun d _ lf => SharedRootDrawCm.slotRun (N := u * v) (baseForm (u * v) d)
          opened.wide.QWide opened.wide.rWide opened.wide.midWide =
          some (.row lf, opened.wide.afterWidePool)) hSlot
    obtain ⟨addrCoins, hSpA, hAddrShort, hMounted⟩ :=
      AddressPoolCm.mounted_address (CofinalWideNumericCm.level (qF (u * v) pt')) 1 uC hAddr
    have hFit : SharedSlotTapeCm.ReplyFits (u * v) (CofinalWideNumericCm.level (qF (u * v) pt'))
        opened.wide.QWide opened.wide.rWide 1
        (BitYBaseCalls.initCost (u * v) (CofinalWideNumericCm.level (qF (u * v) pt')) opened.wide.QWide opened.wide.rWide)
        (BitYBaseCalls.fee (u * v) (CofinalWideNumericCm.level (qF (u * v) pt')) opened.wide.QWide opened.wide.rWide + 60) uC
        (NarrowGroupedArchiveRateCm.physicalRoom (u * v) (CofinalWideNumericCm.level (qF (u * v) pt'))) :=
      fun w h' actual ran => (WideSetupReplyBoundCm.replyFits hQcall hRcall hBcall w h' actual ran).trans hRoomMono
    have hPool1 : SharedRootDrawCm.poolRun (N := u * v)
        (baseForm (u * v) (CofinalWideNumericCm.level (qF (u * v) pt')))
        opened.wide.QWide opened.wide.rWide 1 opened.wide.midWide =
        some ([.row (hWG.1.symm ▸ opened.wide.leafWide)], opened.wide.afterWidePool) := by
      unfold SharedRootDrawCm.poolRun
      rw [hSlot']; rfl
    obtain ⟨usedCoins, rawList, hSpP, hRelList, hWidths, hFieldRun⟩ :=
      NarrowGroupArchiveWidthCm.pool_exec hInit hQcall hRcall hBcall hFit [] hPool1
    let n := CofinalWideNumericCm.level (qF (u * v) pt')
    cases hRL : rawList with
    | nil => rw [hRL] at hRelList; cases hRelList
    | cons raw restRaw =>
      rw [hRL] at hRelList hWidths hFieldRun
      cases hRelList with
      | cons hRec hRestNil =>
        cases restRaw with
        | cons _ _ => cases hRestNil
        | nil =>
          have hFits : (LiveSharedPoolCm.entry raw).length ≤ NarrowGroupedArchiveRateCm.physicalRoom (u * v) n :=
            hWidths raw List.mem_cons_self
          have hRawW : width raw ≤ NarrowGroupedArchiveRateCm.physicalRoom (u * v) n := by
            simp only [LiveSharedPoolCm.entry, TreeIO.tape_len, TreeIO.pair_width, TreeIO.nil_width] at hFits
            omega
          have hExec : AddressPoolCm.block.Exec
              (AddressPoolCm.bank (ScanReader.waiting (FreshAddressTapeCm.header (u * v) h) [])
                (AddressPoolCm.seed (u * v) n uC) 1 [])
              (LiveSharedPoolCm.idle (SharedSlotTapeCm.header (u * v) n opened.wide.QWide opened.wide.rWide uC) 0
                (LiveSharedPoolCm.entry raw))
              (addrCoins ++ usedCoins)
              (FreshAddressTapeCm.price (u * v) h + 1 +
                AddressPoolCm.preparePrice (FreshAddressTapeCm.answer (Outcome.row (opened.wide.QWide, opened.wide.rWide) : Outcome (u * v) (ℕ × ℕ)))
                  (AddressPoolCm.seed (u * v) n uC)
                  (ScanReader.buffer (SharedSlotTapeCm.header (u * v) n opened.wide.QWide opened.wide.rWide uC) [])
                  true addrCoins + 1 +
                (3 + 1 + LiveSharedPoolCm.price (u * v) n opened.wide.QWide opened.wide.rWide 1
                  (BitYBaseCalls.initCost (u * v) n opened.wide.QWide opened.wide.rWide)
                  (BitYBaseCalls.fee (u * v) n opened.wide.QWide opened.wide.rWide + 60)
                  (NarrowGroupedArchiveRateCm.physicalRoom (u * v) n) 1 uC + 2)) := by
            let mid := AddressPoolCm.bank (Pair.setup [] [] [] (Compact.bin 1))
              (ScanReader.buffer (SharedSlotTapeCm.header (u * v) n opened.wide.QWide opened.wide.rWide uC) []) 1 []
            let blank := LiveSharedPoolCm.idle (SharedSlotTapeCm.header (u * v) n opened.wide.QWide opened.wide.rWide uC) 1 []
            have wipe := Block.clear_exec (.inl .second : LiveSharedPoolCm.Tape) (m := mid) (s := blank)
              (a := Compact.bin 1) rfl rfl (by
                rintro (port | (_ | b)) other
                · cases port <;> first | rfl | exact (other rfl).elim
                · rfl
                · cases b <;> rfl)
            have hFieldRun' : LiveSharedPoolCm.block.Exec blank
                (LiveSharedPoolCm.idle (SharedSlotTapeCm.header (u * v) n opened.wide.QWide opened.wide.rWide uC) 0
                  (LiveSharedPoolCm.entry raw)) usedCoins
                (LiveSharedPoolCm.price (u * v) n opened.wide.QWide opened.wide.rWide 1
                  (BitYBaseCalls.initCost (u * v) n opened.wide.QWide opened.wide.rWide)
                  (BitYBaseCalls.fee (u * v) n opened.wide.QWide opened.wide.rWide + 60)
                  (NarrowGroupedArchiveRateCm.physicalRoom (u * v) n) 1 uC) := by
              have hA : LiveSharedPoolCm.archiveRows [raw] [] = LiveSharedPoolCm.entry raw := by
                simp only [LiveSharedPoolCm.archiveRows, List.reverse_singleton, List.flatMap_cons,
                  List.flatMap_nil, List.append_nil]
              rw [← hA]
              exact hFieldRun
            have ahead := wipe.draw.seq hFieldRun'
            rw [List.nil_append] at ahead
            exact hMounted.seq (Draw.Block.choose_yes (D := stop) (cond := flag) rfl ahead)
          have hSplit : opened.groupedProbe.afterGroupedProbe = (addrCoins ++ usedCoins) ++ opened.wide.afterWidePool :=
            hSpA.trans (by rw [hSpP, ← List.append_assoc])
          have hPrep := preparePrice_mono_bound (N := u * v) (n := n) (M := h) uC
            (.row (opened.wide.QWide, opened.wide.rWide)) addrCoins hAddrShort
            (fun Q' r' hEq => by cases hEq; exact hQR)
          let roomB := width (ScanReader.buffer (SharedSlotTapeCm.header (u * v) n opened.wide.QWide opened.wide.rWide uC) []) +
            NarrowGroupedArchiveRateCm.physicalRoom (u * v) n + 2
          have hRoomFits : ∀ i,
              (LiveSharedPoolCm.idle (SharedSlotTapeCm.header (u * v) n opened.wide.QWide opened.wide.rWide uC) 0
                (LiveSharedPoolCm.entry raw) i).length ≤ roomB := by
            intro i
            have h1 := liveSharedPool_idle_room_bound (N := u * v) (n := n)
              (Q := opened.wide.QWide) (r := opened.wide.rWide) uC [raw] i
            simp only [LiveSharedPoolCm.archiveRows, List.reverse_singleton, List.flatMap_cons,
              List.flatMap_nil, List.append_nil] at h1
            exact h1.trans (by omega)
          have hCov : Draw.Covers (wWideStream (u * v) pt') 0 (addrCoins ++ usedCoins) :=
            covers_prefix_of_append (by rw [← hSplit]; exact covers_streamOfList _)
          have hTr : FreshAuxPoolCm.Trace
              (tape (ScanReader.buffer (FreshAddressTapeCm.header (u * v) h) []))
              (tape (AddressPoolCm.seed (u * v) n uC))
              1 [] (LiveSharedPoolCm.entry raw ++ []) (wWideStream (u * v) pt') (addrCoins ++ usedCoins ++ []) _ :=
            FreshAuxPoolCm.Trace.step hExec hRoomFits hCov (FreshAuxPoolCm.Trace.stop _ _)
          simp only [List.append_nil] at hTr
          have hArchEq : LiveSharedPoolCm.entry raw = FieldArchiveDecodeCm.archive ([raw].map fun y => .pair y .nil) := by
            simp [LiveSharedPoolCm.entry, FieldArchiveDecodeCm.archive]
          rw [hArchEq] at hTr
          refine ⟨addrCoins ++ usedCoins, raw, _, hSplit, hRec, hRawW, hTr, ?_⟩
          unfold groupedStepCap GroupedAuxPoolCm.loadFee FreshAuxPoolCm.loadFee FreshAuxPoolCm.saveFee
          simp only [List.length_replicate, Nat.one_mul]
          have hPrep1 : AddressPoolCm.preparePrice
              (FreshAddressTapeCm.answer (Outcome.row (opened.wide.QWide, opened.wide.rWide) : Outcome (u * v) (ℕ × ℕ)))
              (AddressPoolCm.seed (u * v) n uC)
              (ScanReader.buffer (SharedSlotTapeCm.header (u * v) n opened.wide.QWide opened.wide.rWide uC) [])
              true addrCoins ≤ _ := hPrep.1
          have hPrep2 : width (ScanReader.buffer (SharedSlotTapeCm.header (u * v) n opened.wide.QWide opened.wide.rWide uC) []) ≤ _ := hPrep.2
          have hSaveArch : (LiveSharedPoolCm.idle
              (SharedSlotTapeCm.header (u * v) n opened.wide.QWide opened.wide.rWide uC) 0
              (FieldArchiveDecodeCm.archive ([raw].map fun y => .pair y .nil))
              FreshAuxPoolCm.archive).length ≤ NarrowGroupedArchiveRateCm.physicalRoom (u * v) n := by
            change (FieldArchiveDecodeCm.archive ([raw].map fun y => .pair y .nil)).length ≤ _
            rw [← hArchEq]; exact hFits
          dsimp only [roomB]
          have huEq : uC = WideActualFreshSetupGeometryCm.closure (u * v) n h := rfl
          rw [huEq] at hPrep1 hPrep2 hSaveArch ⊢
          dsimp only [n, h, pt'] at hPrep1 hPrep2 hSaveArch ⊢
          omega
  let wideCoins : ∀ N, X N → List Bool := fun N pt => (hWideRecEx N pt).choose
  let wideRaw : ∀ N, X N → T := fun N pt => (hWideRecEx N pt).choose_spec.choose
  let wideFieldWork : Cost X := fun N pt => (hWideRecEx N pt).choose_spec.choose_spec.choose
  let QWide : Cost X := fun _ pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    pt.opened.wide.QWide
  let rWide : Cost X := fun _ pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    pt.opened.wide.rWide
  have hWideDegPos : (0 : ℝ) < RetimedWideGeometryCm.degreeRate (B column) := by
    unfold RetimedWideGeometryCm.degreeRate
    have hBpos : (0 : ℝ) < (B column : ℝ) := by
      change (0 : ℝ) < (value column.base : ℝ); rw [colEq]
      linarith [Coppersmith.b_copp_pos, room.narrowLower, room.wider]
    have hBle : (B column : ℝ) ≤ 24 / 25 := by
      change (value column.base : ℝ) ≤ 24 / 25; rw [colEq]; exact room.commonCap
    linarith
  have hWideDegRate : Rate 0 (fun N pt => CofinalWideNumericCm.level (qF N pt)) := by
    apply Rate.bits.mono
    filter_upwards [NativeProbeActualMetadata.degree_half_eventually hWideDegPos.le] with N hHalf pt
    rw [(hWideGeom N pt).1]
    unfold nWide
    have h3 : 3 ≤ ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N :=
      (ActualFieldDegree.rounding _).2.1
    omega
  have hWideHtRate : Rate 0 (fun N pt => (CofinalWideNumericCm.height (qF N pt)).size) :=
    Rate.bits.mono (Eventually.of_forall fun N pt => by
      rw [(hWideGeom N pt).2]; exact Nat.size_le_size (hMWideLe_aux column N))
  have hWideURate : Rate 0 (fun N pt =>
      width (WideActualFreshSetupGeometryCm.closure N (CofinalWideNumericCm.level (qF N pt))
        (CofinalWideNumericCm.height (qF N pt)))) := by
    have hP := WideActualFreshSetupGeometryCm.rate hWideDegRate hWideHtRate
    exact hP.mono (Eventually.of_forall fun N pt =>
      closure_width_le_payload N (CofinalWideNumericCm.level (qF N pt))
        (CofinalWideNumericCm.height (qF N pt)) _)
  have hWideRoomRate : Rate 0 (fun N pt => NarrowGroupedArchiveRateCm.physicalRoom N (CofinalWideNumericCm.level (qF N pt))) :=
    NarrowGroupedArchiveRateCm.room_rate _ hWideDegRate
  have hWideCellsRate : Rate (13 / 100) (fun N pt => width (AcceptedFieldArchiveCm.cells [wideRaw N pt])) := by
    apply ((hWideRoomRate.add (Rate.c 10)).widen (by norm_num : (0 : ℝ) ≤ 13 / 100)).mono
    exact Eventually.of_forall fun N pt => by
      have hW : width (wideRaw N pt) ≤ NarrowGroupedArchiveRateCm.physicalRoom N (CofinalWideNumericCm.level (qF N pt)) :=
        (hWideRecEx N pt).choose_spec.choose_spec.choose_spec.2.2.1
      change width (.pair (.pair (wideRaw N pt) .nil) .nil) ≤ _
      simp only [TreeIO.pair_width, TreeIO.nil_width]; omega
  have hWideFieldWorkRate : Rate (15 / 8) wideFieldWork := by
    have hWideMle : ∀ᶠ N : ℕ in atTop, ∀ pt : X N, CofinalWideNumericCm.height (qF N pt) ≤ N :=
      Eventually.of_forall fun N pt => by rw [(hWideGeom N pt).2]; exact hMWideLe_aux column N
    have hQWideLe : ∀ᶠ N : ℕ in atTop, ∀ pt : X N, QWide N pt ≤ N :=
      Eventually.of_forall fun N pt => by
        rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
        exact (WideSetupArchiveWidthRateCm.accepted_addresses (hMWideLe_aux column (u * v)) opened.wide.hWideAddr).1
    have hrWideLe : ∀ᶠ N : ℕ in atTop, ∀ pt : X N, rWide N pt ≤ N :=
      Eventually.of_forall fun N pt => by
        rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
        exact (WideSetupArchiveWidthRateCm.accepted_addresses (hMWideLe_aux column (u * v)) opened.wide.hWideAddr).2
    have hPoolQR := liveSharedPool_price_rate _ QWide rWide _ (fun _ _ => 1) _
      hWideDegRate hQWideLe hrWideLe hWideRoomRate hWideURate ((Rate.c 1).widen (by norm_num))
    have hStepCapW : Rate (13 / 100) (fun N pt =>
        groupedStepCap N (CofinalWideNumericCm.height (qF N pt)) (CofinalWideNumericCm.level (qF N pt)) 1
          (WideActualFreshSetupGeometryCm.closure N (CofinalWideNumericCm.level (qF N pt))
            (CofinalWideNumericCm.height (qF N pt)))) :=
      groupedStepCap_rate _ _ (fun _ _ => 1) hWideMle hWideDegRate ((Rate.c 1).widen (by norm_num))
    apply ((hStepCapW.add hPoolQR).widen (by norm_num : (13 / 100 : ℝ) ≤ 15 / 8)).mono
    exact Eventually.of_forall fun N pt => (hWideRecEx N pt).choose_spec.choose_spec.choose_spec.2.2.2.2
  let PWideFam : ∀ N (pt : X N), FieldSlot 0 → Proposal N (CofinalWideNumericCm.level (qF N pt)) :=
    fun N pt =>
      letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
      letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
      let p0 : FieldSlot 0 → Proposal N (nWide (B column) N) := pt.huv ▸ pt.opened.wide.PWide
      castFamily (hWideGeom N pt).1.symm p0
  let outsWideFam : ∀ N (pt : X N), List (Outcome N (Accepted (CofinalWideNumericCm.level (qF N pt)))) :=
    fun N pt =>
      letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
      letI : NeZero (pt.u * pt.v) := ⟨pt.pos.ne'⟩
      [.row ((hWideGeom N pt).1.symm ▸ (pt.huv ▸ pt.opened.wide.leafWide))]
  obtain ⟨wWideSetup, hWWideSetupRate, hWideExecEv⟩ :=
    Wave3GConcreteAuxWideSetupBoundsCm.wide_setup_rate_bounded
      qF hqN (CofinalSplitPrivateColumnPlanCm.literal column privateRates margin) hMainFixed
      jFam fFam wWideStream outsWideFam (fun N pt => [wideRaw N pt])
      PWideFam (fun N pt i => (PWideFam N pt i).form) (fun _ _ _ => rfl)
      (fun N pt i => numbers (PWideFam N pt i) (LateUniformProbeFamily.width N)) (fun _ _ _ => rfl)
      (fun _ _ => ok) hWideBudgets.L hWideBudgets.V hWideBudgets.B hWideBudgets.H
      wideCoins wideFieldWork hWideFieldWorkRate hWideBudgets.hL hWideBudgets.hB hWideBudgets.hH
      hWideCellsRate
      (Eventually.of_forall fun N pt => (hWideRecEx N pt).choose_spec.choose_spec.choose_spec.2.2.2.1)
      (Eventually.of_forall fun N pt =>
        List.Forall₂.cons (hWideRecEx N pt).choose_spec.choose_spec.choose_spec.2.1 List.Forall₂.nil)
      (Eventually.of_forall fun _ _ => le_rfl)
      (Eventually.of_forall fun N pt => by
        simp only [outsWideFam, AcceptedFieldArchiveCm.accepted, List.filterMap_cons,
          List.filterMap_nil, List.length_singleton])
      (by
        filter_upwards [hWideBudgets.hTables] with N hT pt
        rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
        let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        exact transport_degree (hWideGeom (u * v) pt').1.symm opened.wide.PWide opened.wide.leafWide
          (fun d P lf => ∀ payload,
            RL (BitYSetup.PricedRow d (BitYProbeCount.access (d + 3) + 20))
              (AcceptedFieldArchiveCm.accepted ([Outcome.row lf] : List (Outcome (u * v) (Accepted d)))) payload →
            Resident P (fun i => (P i).form) (fun _ => rfl)
              (fun i => numbers (P i) (LateUniformProbeFamily.width (u * v))) (fun _ => rfl) ok
              (CofinalWideNumericCm.probeWidth (qF (u * v) pt'))
              (SharedProbeTablesCm.degrees (u * v) d payload)
              (SharedProbeTablesCm.proposals (u * v) d payload)
              (SharedProbeTablesCm.coeffs (u * v) d payload)
              (SharedProbeTablesCm.sizes (u * v) d payload)
              (hWideBudgets.L (u * v) pt') (hWideBudgets.V (u * v) pt'))
          (hT pt'))
      (by
        filter_upwards [hWideBudgets.hFees] with N hF pt
        rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
        let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        exact transport_degree (hWideGeom (u * v) pt').1.symm opened.wide.PWide opened.wide.leafWide
          (fun d P _ => ∀ i,
            BitYProbeCount.fieldPrice (u * v) d (CofinalWideNumericCm.probeWidth (qF (u * v) pt'))
              (P i).form (numbers (P i) (LateUniformProbeFamily.width (u * v))) 220 (hWideBudgets.V (u * v) pt') ≤
            hWideBudgets.B (u * v) pt')
          (hF pt'))
      (by
        filter_upwards [hWideBudgets.hSource] with N hS pt
        rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
        let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        exact transport_degree (hWideGeom (u * v) pt').1.symm opened.wide.PWide opened.wide.leafWide
          (fun _ P _ => ∀ i,
            BitProbePaidCursor.fieldCap (CofinalWideNumericCm.probeWidth (qF (u * v) pt')) (u * v)
              (P i).form (numbers (P i) (LateUniformProbeFamily.width (u * v))) ≤ hWideBudgets.H (u * v) pt')
          (hS pt'))
      (Eventually.of_forall fun N pt => by
        rcases pt with ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        letI := hu; letI := hv; letI : NeZero (u * v) := ⟨pos.ne'⟩
        let pt' : X (u * v) := ⟨u, v, hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
        exact transport_degree (hWideGeom (u * v) pt').1.symm opened.wide.PWide opened.wide.leafWide
          (fun _ P _ => ∀ i t, ((P i).form t).natAbs ≤ u * v) (fun i t => opened.wide.hPWideCoeff i t))
  let wideEvProp (N : ℕ) (pt : X N) : Prop :=
    ∃ (outWide : Store WideEnumeratedSetupReceiptCm.Wide Cell)
      (s : Store FreshAuxProbeMountCm.Tape Cell)
      (book : Option (LateUniformProbeFamily.Tuple (PWideFam N pt))) (tail : List Bool),
      CofinalWideSetupCm.block.Exec (CofinalWideSetupCm.initial (qF N pt) (jFam N pt) (fFam N pt))
        outWide (wideCoins N pt ++ BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel N) (Fair.drop (wideCoins N pt).length (wWideStream N pt)))
        (wWideSetup N pt) ∧
      Draw.Covers (wWideStream N pt) 0 (wideCoins N pt ++ BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel N) (Fair.drop (wideCoins N pt).length (wWideStream N pt))) ∧
      BitYBaseCalls.Coefficients N (CofinalWideNumericCm.level (qF N pt)) (builtWide N pt) ∧
      outWide FreshAuxAfterMainCm.auxSaved = tape (ProbePlanNumbersCm.saved (qF N pt)) ∧
      outWide WideDirectContextWireCm.geometryAt =
        tape (FreshSetupPacketCm.payload N (CofinalWideNumericCm.level (qF N pt))
          (CofinalWideNumericCm.height (qF N pt)) 1
          (WideEnumeratedSetupReceiptCm.closure (CofinalWideNumericCm.level (qF N pt)) (builtWide N pt))) ∧
      (∀ i, outWide (CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i)) = s i) ∧
      s (.inl (.inr none)) = FieldArchiveDecodeCm.archive ([wideRaw N pt].map fun y => .pair y .nil) ∧
      (FreshProbeTapeCm.reader (PWideFam N pt) ok).read
        (BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel N) (Fair.drop (wideCoins N pt).length (wWideStream N pt))) =
        some (book, tail) ∧
      (∀ i, s (.inl (.inl (.inl i))) =
        ScanReader.state (BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel N) (Fair.drop (wideCoins N pt).length (wWideStream N pt)))
          (Wave3GCompactProbeMount.encoded (PWideFam N pt) book) false i) ∧
      s (.inl (.inl (.inr (some false)))) =
        tape (ScanReader.buffer (SharedSlotTapeCm.header N (CofinalWideNumericCm.level (qF N pt)) 0 0
          (WideActualFreshSetupGeometryCm.closure N (CofinalWideNumericCm.level (qF N pt))
            (CofinalWideNumericCm.height (qF N pt)))) [])
  let outWideFn : ∀ N, X N → Store CofinalGroupedAndWideCm.Wide Cell := fun N pt =>
    if h : wideEvProp N pt then h.choose else fun _ => []
  let wideTapeFn : ∀ N, X N → Store FreshAuxProbeMountCm.Tape Cell := fun N pt =>
    if h : wideEvProp N pt then h.choose_spec.choose else fun _ => []
  let cWideFn : ∀ N, X N → List Bool := fun N pt =>
    letI : Fact (2 < pt.u) := pt.hu; letI : Fact (2 < pt.v) := pt.hv
    wideCoins N pt ++ pt.opened.wide.wordWide
  have hWideEnough := FixedCompactProbeBudgetCm.enough
    (Wave3GConcreteAuxWideSetupBoundsCm.cap_rate_62 ((Rate.c 0).widen (by norm_num))
      hWideBudgets.hL hWideBudgets.hB hWideBudgets.hH)
  refine ⟨wWideSetup, cWideFn, outWideFn, wideTapeFn, wideRaw, hWWideSetupRate, ?_⟩
  filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    NativeProbeActualMetadata.degree_half_eventually hWideDegPos.le,
    hWideExecEv, hWideBudgets.hTables, hWideBudgets.hFees, hWideBudgets.hSource, hWideEnough] with
    N h64 hHalf hWE hTab hFe hSrc hEn
  intro pt
  rcases pt with ⟨u', v', hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
  letI := hu; letI := hv; letI : NeZero (u' * v') := ⟨pos.ne'⟩
  let pt' : X (u' * v') := ⟨u', v', hu, hv, rfl, pos, odd, bef, fr, hSc, x, hA, afterA, opened⟩
  have hWP : wideEvProp (u' * v') pt' := hWE pt'
  have hOutW : outWideFn (u' * v') pt' = hWP.choose := dif_pos hWP
  have hTapeW : wideTapeFn (u' * v') pt' = hWP.choose_spec.choose := dif_pos hWP
  have ⟨hWExec, hWCov, _, hWideSavW, hWideGeomW, hWidePortW, hWideArchW, hWideReadW, hWideScanW, hWideHdrW⟩ :=
    hWP.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨hWordWideLen, hWidePoolSplit⟩ := exactBits_split (probeFuel (u' * v'))
    opened.wide.afterWidePool opened.wide.wordWide opened.wide.afterWideProbe opened.wide.hWideExact
  have hPBWideEq : BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel (u' * v'))
      (Fair.drop (wideCoins (u' * v') pt').length (wWideStream (u' * v') pt')) = opened.wide.wordWide := by
    have hSp : opened.groupedProbe.afterGroupedProbe = wideCoins (u' * v') pt' ++ opened.wide.wordWide ++
        opened.wide.afterWideProbe := by
      rw [List.append_assoc, ← hWidePoolSplit]
      exact (hWideRecEx (u' * v') pt').choose_spec.choose_spec.choose_spec.1
    have hLen : FixedCompactProbeBudgetCm.fuel (u' * v') = opened.wide.wordWide.length := by
      rw [hWordWideLen]
    change BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel (u' * v'))
      (Fair.drop (wideCoins (u' * v') pt').length (streamOfList opened.groupedProbe.afterGroupedProbe)) =
      opened.wide.wordWide
    exact (congrArg (fun bs => BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel (u' * v'))
      (Fair.drop (wideCoins (u' * v') pt').length (streamOfList bs))) hSp).trans
      (by rw [hLen]; exact readPrefix_streamOfList (wideCoins (u' * v') pt') opened.wide.wordWide opened.wide.afterWideProbe)
  -- Compact `.x, .j, .f` preservation via `cofinal_wide_compact_eq`
  have hCompactW :
      outWideFn (u' * v') pt' (FreshAuxAfterMainCm.auxPublic .x) = Compact.bin (u' * v') ∧
      outWideFn (u' * v') pt' (FreshAuxAfterMainCm.auxPublic .j) = Compact.bin (jFam (u' * v') pt') ∧
      outWideFn (u' * v') pt' (FreshAuxAfterMainCm.auxPublic .f) = Compact.bin (fFam (u' * v') pt') := by
    have hWExec' : CofinalWideSetupCm.block.Exec
        (CofinalWideSetupCm.initial (qF (u' * v') pt') (jFam (u' * v') pt') (fFam (u' * v') pt'))
        (outWideFn (u' * v') pt')
        (wideCoins (u' * v') pt' ++ BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel (u' * v'))
          (Fair.drop (wideCoins (u' * v') pt').length (wWideStream (u' * v') pt')))
        (wWideSetup (u' * v') pt') := by
      rw [hOutW]; exact hWExec
    let n := CofinalWideNumericCm.level (qF (u' * v') pt')
    let h := CofinalWideNumericCm.height (qF (u' * v') pt')
    let A := CofinalWideNumericCm.probeWidth (qF (u' * v') pt')
    let fuel := FixedCompactProbeBudgetCm.fuel (u' * v')
    let built := builtWide (u' * v') pt'
    let u := WideActualFreshSetupGeometryCm.closure (u' * v') n h
    let header := tape (ScanReader.buffer (FreshAddressTapeCm.header (u' * v') h) [])
    let seed := AddressPoolCm.seed (u' * v') n u
    let retained := FieldArchiveDecodeCm.archive ([wideRaw (u' * v') pt'].map fun y => .pair y .nil)
    let suffix := Fair.drop (wideCoins (u' * v') pt').length (wWideStream (u' * v') pt')
    have hWG := hWideGeom (u' * v') pt'
    have hDeg2 : 2 * (n + 2) ≤ (u' * v').size := by
      dsimp only [n]; rw [hWG.1]
      have h3 : 3 ≤ ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) (u' * v') :=
        (ActualFieldDegree.rounding _).2.1
      unfold nWide; omega
    have hTab' : ∀ payload, RL (BitYSetup.PricedRow n (BitYProbeCount.access (n + 3) + 20))
        (AcceptedFieldArchiveCm.accepted (outsWideFam (u' * v') pt')) payload →
        Resident (PWideFam (u' * v') pt') (fun i => (PWideFam (u' * v') pt' i).form) (fun _ => rfl)
          (fun i => numbers (PWideFam (u' * v') pt' i) (LateUniformProbeFamily.width (u' * v'))) (fun _ => rfl) ok A
          (SharedProbeTablesCm.degrees (u' * v') n payload) (SharedProbeTablesCm.proposals (u' * v') n payload)
          (SharedProbeTablesCm.coeffs (u' * v') n payload) (SharedProbeTablesCm.sizes (u' * v') n payload)
          (hWideBudgets.L (u' * v') pt') (hWideBudgets.V (u' * v') pt') :=
      transport_degree hWG.1.symm opened.wide.PWide opened.wide.leafWide
        (fun d P lf => ∀ payload,
          RL (BitYSetup.PricedRow d (BitYProbeCount.access (d + 3) + 20))
            (AcceptedFieldArchiveCm.accepted ([Outcome.row lf] : List (Outcome (u' * v') (Accepted d)))) payload →
          Resident P (fun i => (P i).form) (fun _ => rfl)
            (fun i => numbers (P i) (LateUniformProbeFamily.width (u' * v'))) (fun _ => rfl) ok A
            (SharedProbeTablesCm.degrees (u' * v') d payload) (SharedProbeTablesCm.proposals (u' * v') d payload)
            (SharedProbeTablesCm.coeffs (u' * v') d payload) (SharedProbeTablesCm.sizes (u' * v') d payload)
            (hWideBudgets.L (u' * v') pt') (hWideBudgets.V (u' * v') pt'))
        (hTab pt')
    have hFe' : ∀ i, BitYProbeCount.fieldPrice (u' * v') n A (PWideFam (u' * v') pt' i).form
        (numbers (PWideFam (u' * v') pt' i) (LateUniformProbeFamily.width (u' * v'))) 220 (hWideBudgets.V (u' * v') pt') ≤
        hWideBudgets.B (u' * v') pt' :=
      transport_degree hWG.1.symm opened.wide.PWide opened.wide.leafWide
        (fun d P _ => ∀ i,
          BitYProbeCount.fieldPrice (u' * v') d A (P i).form
            (numbers (P i) (LateUniformProbeFamily.width (u' * v'))) 220 (hWideBudgets.V (u' * v') pt') ≤
          hWideBudgets.B (u' * v') pt')
        (hFe pt')
    have hSrc' : ∀ i, BitProbePaidCursor.fieldCap A (u' * v') (PWideFam (u' * v') pt' i).form
        (numbers (PWideFam (u' * v') pt' i) (LateUniformProbeFamily.width (u' * v'))) ≤ hWideBudgets.H (u' * v') pt' :=
      transport_degree hWG.1.symm opened.wide.PWide opened.wide.leafWide
        (fun _ P _ => ∀ i,
          BitProbePaidCursor.fieldCap A (u' * v') (P i).form
            (numbers (P i) (LateUniformProbeFamily.width (u' * v'))) ≤ hWideBudgets.H (u' * v') pt')
        (hSrc pt')
    have hCoeffW : ∀ i t, ((PWideFam (u' * v') pt' i).form t).natAbs ≤ u' * v' :=
      transport_degree hWG.1.symm opened.wide.PWide opened.wide.leafWide
        (fun _ P _ => ∀ i t, ((P i).form t).natAbs ≤ u' * v')
        (fun i t => opened.wide.hPWideCoeff i t)
    obtain ⟨bkW, tlW, _, hPrbCovW, hCompW⟩ :=
      Wave3GConcreteAuxWideSetupBoundsCm.wide_fixed_probe_archive_bounded
        (PWideFam (u' * v') pt') (fun i => (PWideFam (u' * v') pt' i).form) (fun _ => rfl)
        (fun i => numbers (PWideFam (u' * v') pt' i) (LateUniformProbeFamily.width (u' * v'))) (fun _ => rfl) ok A
        suffix [.bit true]
        (List.Forall₂.cons (hWideRecEx (u' * v') pt').choose_spec.choose_spec.choose_spec.2.1 List.Forall₂.nil)
        le_rfl
        (by simp [outsWideFam, AcceptedFieldArchiveCm.accepted])
        hTab' hFe' hSrc' h64 hDeg2 hCoeffW fuel (hEn pt')
    have hPrbExecW := WideProbeSavedRowCm.probe header retained (ProbeBookEntryCm.inputPrefix (u' * v') n A)
      [.bit true] seed fuel hCompW
    rw [← WideProbeSavedRowCm.fieldState header (ProbeBookEntryCm.inputPrefix (u' * v') n A) [.bit true]
      retained seed fuel] at hPrbExecW
    have hRetNE : retained ≠ [] := by
      intro hemp
      have hl := congrArg List.length hemp
      simp only [retained, List.map_cons, List.map_nil, FieldArchiveDecodeCm.archive,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, TreeIO.tape_len,
        TreeIO.pair_width, TreeIO.nil_width, List.length_nil] at hl
      omega
    obtain ⟨hAuxExecW, hAuxCovW, _⟩ := FreshAuxProbeMountCm.continued
      (SetupFromGeometryCm.readyBank (u' * v') n h 1 A fuel built) rfl rfl rfl rfl
      (hWideRecEx (u' * v') pt').choose_spec.choose_spec.choose_spec.2.2.2.1 hRetNE hPrbExecW hPrbCovW
    exact cofinal_wide_compact_eq (qF (u' * v') pt') (jFam (u' * v') pt') (fFam (u' * v') pt') hWExec' hWCov hAuxExecW hAuxCovW
  have hSplitW : opened.groupedProbe.afterGroupedProbe = cWideFn (u' * v') pt' ++ opened.wide.afterWideProbe := by
    change opened.groupedProbe.afterGroupedProbe = wideCoins (u' * v') pt' ++ opened.wide.wordWide ++ opened.wide.afterWideProbe
    rw [List.append_assoc, ← hWidePoolSplit]
    exact (hWideRecEx (u' * v') pt').choose_spec.choose_spec.choose_spec.1
  have hRecW : OutcomeR (u' * v') (Strong (nWide (B column) (u' * v'))) (.row opened.wide.leafWide) (wideRaw (u' * v') pt') := by
    have hRec := (hWideRecEx (u' * v') pt').choose_spec.choose_spec.choose_spec.2.1
    have hTmp : ∀ d (hd : d = nWide (B column) (u' * v')),
        OutcomeR (u' * v') (Strong d) (.row (hd.symm ▸ opened.wide.leafWide)) (wideRaw (u' * v') pt') →
        OutcomeR (u' * v') (Strong (nWide (B column) (u' * v'))) (.row opened.wide.leafWide) (wideRaw (u' * v') pt') := by
      rintro _ rfl h; exact h
    exact hTmp _ (hWideGeom (u' * v') pt').1 hRec
  refine ⟨hSplitW, ?_, ?_, ?_, hCompactW.1, hCompactW.2.1, hCompactW.2.2, ?_, hRecW, ?_, ?_, ?_⟩
  · rw [hOutW]
    change CofinalWideSetupCm.block.Exec _ hWP.choose (wideCoins (u' * v') pt' ++ opened.wide.wordWide) _
    rw [← hPBWideEq]
    exact hWExec
  · rw [hOutW]; exact hWideSavW
  · rw [hOutW]; exact hWideGeomW
  · intro i; rw [hOutW, hTapeW]; exact hWidePortW i
  · rw [hTapeW]; exact hWideArchW
  · intro i
    rw [hTapeW]
    have hRd1 : (FreshProbeTapeCm.reader (PWideFam (u' * v') pt') ok).read opened.wide.wordWide =
        some (hWP.choose_spec.choose_spec.choose, hWP.choose_spec.choose_spec.choose_spec.choose) :=
      (congrArg (FreshProbeTapeCm.reader (PWideFam (u' * v') pt') ok).read hPBWideEq).symm.trans hWideReadW
    have hRd2 : (FreshProbeTapeCm.reader (PWideFam (u' * v') pt') ok).read opened.wide.wordWide =
        some (some (castTuple (hWideGeom (u' * v') pt').1.symm opened.wide.PWide opened.wide.bookWide), opened.wide.tailProbeWide) :=
      castTuple_read (hWideGeom (u' * v') pt').1.symm opened.wide.PWide opened.wide.bookWide ok _ _ opened.wide.hWideProbeRead
    have hBkW : hWP.choose_spec.choose_spec.choose =
        some (castTuple (hWideGeom (u' * v') pt').1.symm opened.wide.PWide opened.wide.bookWide) :=
      congrArg Prod.fst (Option.some.inj (hRd1.symm.trans hRd2))
    refine (hWideScanW i).trans ?_
    rw [hBkW, hPBWideEq]
    have hEncEq : ∀ d (hd : d = nWide (B column) (u' * v')),
        Wave3GCompactProbeMount.encoded (castFamily hd.symm opened.wide.PWide)
          (some (castTuple hd.symm opened.wide.PWide opened.wide.bookWide)) =
        Wave3GCompactProbeMount.encoded opened.wide.PWide (some opened.wide.bookWide) := by
      rintro _ rfl; rfl
    exact congrArg (fun enc => ScanReader.state opened.wide.wordWide enc false i)
      (hEncEq _ (hWideGeom (u' * v') pt').1)
  · rw [hTapeW]
    have hWG := hWideGeom (u' * v') pt'
    change hWP.choose_spec.choose (.inl (.inl (.inr (some false)))) =
      tape (ScanReader.buffer (SharedSlotTapeCm.header (u' * v') (nWide (B column) (u' * v')) 0 0
        (WideActualFreshSetupGeometryCm.closure (u' * v') (nWide (B column) (u' * v'))
          (MWide (B column) (u' * v')))) [])
    rw [← hWG.1, ← hWG.2]
    exact hWideHdrW


end Wave3GConcreteGoldenStage1Cm
