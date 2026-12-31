/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage1PoolsCm
public import PrivateThenSetupCm
import all GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
import all AddressPoolCm
import all PlannedCompactSetupCm
import all FreshSetupEntryCm
import all FreshSetupPhaseCm
import all CofinalFreshAuxCm
import all FreshAuxSetupFromGeometryCm
import all SharedSlotTapeCm
import all CofinalMainSignedSchedulerCm
import all PrivateThenSetupCm
import all CofinalGroupedAndWideCm
import all AuxiliaryFromPlanCm
import all CofinalMainResidentReadCm
import all LiveSharedPoolCm
import all CompactProbeArchiveCm
import all ExactAuxProbeInputCm
import all FreshSetupPacketCm
import all PrivateEarlyDispatchCm
import all ProbeSourceMountCm
import all WideActualFreshSetupGeometryCm
import all MainCofinalTailNoiseMountCm
import all WideLiteralFreshSeedCm
import all RetimedMainPlannedSetupCm
import all SetupPacketSplitCm
import all AfterNumericSetupCm
import all ExactAuxPlanMountCm
import all ExactPlannedCompactSetupCm
import all FreshAuxProbeMountCm

@[expose] public section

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
open private flag stop from AddressPoolCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 178000

attribute [local irreducible] AddressPoolCm.layout CofinalSplitPrivateColumnPlanCm.literal

section CanonicalExecHelpers

open private entry probes setup from PlannedCompactSetupCm
open private setupLink from FreshSetupEntryCm
open private addressLink probeLink live skip from FreshSetupPhaseCm

private theorem setup_subrun_eq {N j cut n h A fl : ℕ} {planTree : T}
    {pub2 : Store Compact.Stack Cell} {ph2 : Store FreshSetupPhaseCm.Tape Cell}
    {mid used saved : List Cell} {fin : Store ProbeSourceMountCm.Port Cell} {work : ℕ}
    (hplan : planTree = SetupFromGeometryCm.packet N n h 1)
    (exec : SetupFromGeometryCm.block.Exec
      (FreshSetupEntryCm.bank (FreshSetupBootCm.configured N j cut (SetupFromGeometryCm.packet N n h 1))
        (FreshSetupEntryCm.blank (ProbeBookEntryCm.inputPrefix N n A) fl) [] [])
      (FreshSetupEntryCm.bank pub2 ph2 mid used) work) :
    (setup.subcall SetupFromGeometryCm.block).Exec
      (PlannedCompactSetupCm.store (FreshSetupEntryCm.bank (FreshSetupBootCm.configured N j cut planTree)
        (FreshSetupEntryCm.blank (ProbeBookEntryCm.inputPrefix N n A) fl) [] []) saved fin)
      (PlannedCompactSetupCm.store (FreshSetupEntryCm.bank pub2 ph2 mid used) saved fin) work := by
  subst hplan
  exact setup.subrun exec (fun _ => rfl) (fun _ => rfl) (by
    rintro (_ | (u' | p)) fail
    · cases fail
    · cases u'; rfl
    · cases p <;> rfl)

private theorem seedReplace_readyBank (pub : Store Compact.Stack Cell) (N n h fields A fl : ℕ)
    (B : ℚ) (built : T) (mid used saved : List Cell) (fin : Store ProbeSourceMountCm.Port Cell) :
    let u := T.pair (.lam BitYBaseCalls.initBody) (FreshSeedMountCm.config n built)
    MainCofinalNoiseMountCm.seedReplace
      (PlannedCompactSetupCm.store
        (FreshSetupEntryCm.bank pub (SetupFromGeometryCm.readyBank N n h fields A fl built) mid used) saved fin)
      (Wave3GPrivateTenMainInputs.sigma N B) N n u =
    PlannedCompactSetupCm.store
      (FreshSetupEntryCm.bank pub (RetimedMainExactSetupCm.readyBank N n h fields A fl B built) mid used) saved fin := by
  intro u
  funext i
  unfold MainCofinalNoiseMountCm.seedReplace MainCofinalNoiseMountCm.replace
  by_cases hi : i = MainCofinalNoiseMountCm.phasePort RetimedMainNoiseInstallCm.seedPort
  · rw [ite_eq_left hi, hi]
    dsimp only [PlannedCompactSetupCm.store, FreshSetupEntryCm.bank, RetimedMainExactSetupCm.readyBank,
      FreshSetupPhaseCm.bank, AddressPoolCm.bank, MainCofinalNoiseMountCm.phasePort,
      RetimedMainNoiseInstallCm.seedPort]
    rfl
  · rw [ite_eq_right hi]
    rcases i with (((i | ((p | (_ | (_ | _))) | (_ | (_ | _)))) | (_ | _)) | (_ | z))
    case inr.inr =>
      cases z <;> simp only [PlannedCompactSetupCm.store]
    all_goals
      first
      | exact (hi rfl).elim
      | simp only [PlannedCompactSetupCm.store, FreshSetupEntryCm.bank, SetupFromGeometryCm.readyBank,
          RetimedMainExactSetupCm.readyBank, FreshSetupPhaseCm.bank, AddressPoolCm.bank]

theorem retimed_main_canonical_exec (q : ProbePlanNumbersCm.Query) [NeZero q.N]
    (padding a b : ℕ) (positive : 0 < b) (B : ℚ) (floor : B = ScheduledThresholdCm.coefficient a b)
    (restPlan : T) (rates : q.tail.right.left = .pair (num a) (.pair (num b) restPlan))
    (oneField : RetimedMainCofinalResumeCm.fields q = 1)
    {Q r W L V probeBudget H : ℕ} (w : Stream)
    (P : FieldSlot 0 → Proposal q.N (RetimedMainCofinalResumeCm.degree q))
    (ok : Correct)
    (big : 64 ≤ q.N.size) (dimension : 2 * (RetimedMainCofinalResumeCm.degree q + 2) ≤ q.N.size)
    (coeff : ∀ i j, ((P i).form j).natAbs ≤ q.N)
    {bits rest tail : List Bool} {leaf : Accepted (RetimedMainCofinalResumeCm.degree q)}
    (fit : ∀ built, BitYBaseCalls.Coefficients q.N (RetimedMainCofinalResumeCm.degree q) built →
      RetimedMainNoiseSlotCm.ReplyFits (RetimedMainExactSetupCm.sigma q.N B) q.N
        (RetimedMainCofinalResumeCm.degree q) Q r 1
        (BitYBaseCalls.initCost q.N (RetimedMainCofinalResumeCm.degree q) Q r)
        (BitYBaseCalls.fee q.N (RetimedMainCofinalResumeCm.degree q) Q r + 60)
        (.pair (.lam BitYBaseCalls.initBody)
          (FreshSeedMountCm.config (RetimedMainCofinalResumeCm.degree q) built)) W)
    (cover : Draw.Covers w 0 bits)
    (address : (FreshAddressTapeCm.reader q.N (RetimedMainCofinalResumeCm.height q)).read bits =
      some (.row (Q, r), rest))
    (slotHit : (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma q.N B) q.N
      (RetimedMainCofinalResumeCm.degree q) Q r).read rest = some (.row leaf, tail))
    (tables : ∀ payload,
      RL (BitYSetup.PricedRow (RetimedMainCofinalResumeCm.degree q)
          (BitYProbeCount.access (RetimedMainCofinalResumeCm.degree q + 3) + 20))
        [leaf] payload →
      Resident P (fun i => (P i).form) (fun _ => rfl)
        (fun i => numbers (P i) (LateUniformProbeFamily.width q.N)) (fun _ => rfl) ok
        (RetimedMainCofinalResumeCm.probes q)
        (SharedProbeTablesCm.degrees q.N (RetimedMainCofinalResumeCm.degree q) payload)
        (SharedProbeTablesCm.proposals q.N (RetimedMainCofinalResumeCm.degree q) payload)
        (SharedProbeTablesCm.coeffs q.N (RetimedMainCofinalResumeCm.degree q) payload)
        (SharedProbeTablesCm.sizes q.N (RetimedMainCofinalResumeCm.degree q) payload) L V)
    (fees : ∀ i, BitYProbeCount.fieldPrice q.N (RetimedMainCofinalResumeCm.degree q)
      (RetimedMainCofinalResumeCm.probes q) (P i).form
      (numbers (P i) (LateUniformProbeFamily.width q.N)) 220 V ≤ probeBudget)
    (source : ∀ i, BitProbePaidCursor.fieldCap (RetimedMainCofinalResumeCm.probes q) q.N
      (P i).form (numbers (P i) (LateUniformProbeFamily.width q.N)) ≤ H)
    (enough : Wave3GCompactProbeMount.cap q.N 0 L probeBudget H ≤
      RetimedMainCofinalResumeCm.fuel q) :
    let k := PlannedCompactSetupCm.index q padding
    let j := ScheduledNativeClockCm.packedIndex k q.N
    let cut := ScheduledNativeClockCm.cutoff k q.N
    let n := RetimedMainCofinalResumeCm.degree q
    let h := RetimedMainCofinalResumeCm.height q
    let built := WideLiteralFreshSeedCm.actual q.N n h
    let u := T.pair (.lam BitYBaseCalls.initBody) (FreshSeedMountCm.config n built)
    let publicDone := FreshSetupBootCm.configured q.N j cut (FreshSetupPacketCm.payload q.N n h 1 u) false
    let mid := tape (.pair (ScanReader.buffer (FreshAddressTapeCm.header q.N h) [])
      (AddressPoolCm.seed q.N n u))
    ∃ (used probeBits : List Bool) (book : Option (LateUniformProbeFamily.Tuple P))
      (probeTail : List Bool) (y : T) (work : ℕ),
      BitYBaseCalls.Coefficients q.N n built ∧
      bits = used ++ tail ∧
      probeBits = BitZFair.readPrefix (RetimedMainCofinalResumeCm.fuel q) (Fair.drop used.length w) ∧
      (FreshProbeTapeCm.reader P ok).read probeBits = some (book, probeTail) ∧
      OutcomeR q.N (Strong n) (.row leaf) y ∧
      width y ≤ W ∧
      Draw.Covers w 0 (used ++ probeBits) ∧
      let phase := FreshSetupPhaseCm.output
        (RetimedMainNoiseSlotCm.header (RetimedMainExactSetupCm.sigma q.N B) q.N n Q r u)
        (ScanReader.state probeBits (Wave3GCompactProbeMount.encoded P book) false)
        (LiveSharedPoolCm.archiveRows [y] [])
      RetimedMainPlannedSetupCm.block.Exec (ScheduledCompactSetupCm.begin q padding)
        (PlannedCompactSetupCm.store
          (FreshSetupEntryCm.bank publicDone phase mid (Compact.bin 1))
          (ProbeSourceMountCm.saved q) (ProbeSourceMountCm.finish q))
        (used ++ probeBits) work := by
  intro k j cut n h built u publicDone mid
  let A := RetimedMainCofinalResumeCm.probes q
  let fl := RetimedMainCofinalResumeCm.fuel q
  let prep := ProbeBookEntryCm.inputPrefix q.N n A
  let publicState := FreshSetupBootCm.configured q.N j cut
    (Stage3NumericMountCm.plan (ProbePlanNumbersCm.geometry q))
  let saved := ProbeSourceMountCm.saved q
  let emptyTape : Store ProbeSourceMountCm.Port Cell := fun _ => []
  let decoded := PlannedCompactSetupCm.store
    (FreshSetupEntryCm.bank publicState (FreshSetupEntryCm.blank [] 0) [] []) saved emptyTape
  let mounted := PlannedCompactSetupCm.store
    (FreshSetupEntryCm.bank publicState (FreshSetupEntryCm.blank prep fl) [] []) saved
    (ProbeSourceMountCm.finish q)
  obtain ⟨_, first⟩ := EnumeratedFreshNumericCm.exec q.N q.positive q.knobs
    (ProbePlanNumbersCm.rest q) padding cut cut
  have installed := entry.subrun first (m := ScheduledCompactSetupCm.begin q padding) (s := decoded)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
    (by
      rintro (((_ | (_ | b')) | extra) | (_ | dst)) fail
      · cases fail
      · rfl
      · cases b' with | none => rfl | some b' => cases b' <;> rfl
      · cases extra <;> rfl
      · cases fail
      · cases dst <;> rfl)
  obtain ⟨_, probeNums⟩ := ProbeSourceMountCm.exec q
  have ready := probes.subrun probeNums (m := decoded) (s := mounted)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (((p | (a' | (_ | b'))) | extra) | (u' | dst)) i
      · cases p <;> rfl
      · rfl
      · rfl
      · cases b' <;> cases i
      · cases extra <;> rfl
      · cases u'; cases i
      · cases dst <;> first | rfl | cases i)
  obtain ⟨basis, initialized⟩ := WideCanonicalSetupFromGeometryCm.exec q.N j cut n h 1 A fl
  let previous := PlannedCompactSetupCm.store
    (FreshSetupEntryCm.bank publicDone (SetupFromGeometryCm.readyBank q.N n h 1 A fl built) mid (Compact.bin 1))
    saved (ProbeSourceMountCm.finish q)
  let wide := RetimedMainExactSetupCm.readyBank q.N n h 1 A fl B built
  let widened := PlannedCompactSetupCm.store
    (FreshSetupEntryCm.bank publicDone wide mid (Compact.bin 1)) saved (ProbeSourceMountCm.finish q)
  have planEq : Stage3NumericMountCm.plan (ProbePlanNumbersCm.geometry q) =
      SetupFromGeometryCm.packet q.N n h 1 := by
    unfold Stage3NumericMountCm.plan SetupFromGeometryCm.packet
    have hf : Stage3NumericMountCm.fields (ProbePlanNumbersCm.geometry q) = 1 := oneField
    rw [hf]; rfl
  have boot' := setup_subrun_eq (saved := saved) (fin := ProbeSourceMountCm.finish q) planEq initialized
  have hba : SetupFromGeometryCm.block = AfterNumericSetupCm.block := rfl
  rw [hba] at boot'
  obtain ⟨_, changed⟩ := MainCofinalTailNoiseMountCm.run q B n u previous a b positive floor restPlan
    rates rfl rfl rfl rfl rfl
  have outEq : MainCofinalNoiseMountCm.seedReplace previous (Wave3GPrivateTenMainInputs.sigma q.N B) q.N n u =
      widened :=
    seedReplace_readyBank publicDone q.N n h 1 A fl B built mid (Compact.bin 1) saved (ProbeSourceMountCm.finish q)
  rw [outEq] at changed
  -- 1-slot retimed Main pool + probe execution with explicit `width y ≤ W`
  obtain ⟨hInit, middleCb, baseCb, hQcall, hRcall, hBcall⟩ := FreshSeedMountCm.callbacks basis Q r
  have hFit1 := fit built basis
  obtain ⟨addrCoins, hSpA, _, _⟩ := AddressPoolCm.mounted_address n 1 u address
  have hSlotRun : RetimedMainNoiseSlotCm.slotRun (N := q.N) (RetimedMainExactSetupCm.sigma q.N B)
      (baseForm q.N n) Q r rest = some (.row leaf, tail) := by
    simpa only [RetimedMainNoiseSlotCm.reader_read] using slotHit
  obtain ⟨slotCoins, y, hSpS, _, hRecY, hFitsY, hSlotExec⟩ :=
    RetimedMainNoiseSlotCm.slot_exec hInit hQcall hRcall hBcall hFit1 hSlotRun
  have hYW : width y ≤ W := by
    have h1 : (LiveSharedPoolCm.entry y).length ≤ W := by
      simpa only [LiveSharedPoolCm.entry, TreeIO.tape_len] using hFitsY
    simp only [LiveSharedPoolCm.entry, TreeIO.tape_len, TreeIO.pair_width, TreeIO.nil_width] at h1
    omega
  obtain ⟨wPool, hPoolExec⟩ : ∃ wPool, LiveSharedPoolCm.block.Exec
      (LiveSharedPoolCm.idle (RetimedMainNoiseSlotCm.header (RetimedMainExactSetupCm.sigma q.N B) q.N n Q r u) 1 [])
      (LiveSharedPoolCm.idle (RetimedMainNoiseSlotCm.header (RetimedMainExactSetupCm.sigma q.N B) q.N n Q r u) 0
        (LiveSharedPoolCm.entry y)) slotCoins wPool := by
    have once := LiveSharedPoolCm.lap_exec
      (RetimedMainNoiseSlotCm.header (RetimedMainExactSetupCm.sigma q.N B) q.N n Q r u) y 0 slotCoins [] hSlotExec
    rw [List.append_nil] at once
    have ready1 : LiveSharedPoolCm.idle (RetimedMainNoiseSlotCm.header (RetimedMainExactSetupCm.sigma q.N B) q.N n Q r u)
        (0 + 1) [] (.inr none) ≠ [] := by
      simp [LiveSharedPoolCm.idle, LiveSharedPoolCm.stored, Arena.tally]
    exact ⟨_, by unfold LiveSharedPoolCm.block; exact (once.travel ready1).exit rfl⟩
  -- Combine address + 1-slot retimed pool into `AddressPoolCm.block`
  obtain ⟨wAddrPool, hAddrPool⟩ : ∃ wAP, AddressPoolCm.block.Exec
      (AddressPoolCm.bank (ScanReader.waiting (FreshAddressTapeCm.header q.N h) [])
        (RetimedMainNoiseAddressCm.seed (RetimedMainExactSetupCm.sigma q.N B) q.N n u) 1 [])
      (LiveSharedPoolCm.idle (RetimedMainNoiseSlotCm.header (RetimedMainExactSetupCm.sigma q.N B) q.N n Q r u) 0
        (LiveSharedPoolCm.archiveRows [y] [])) (addrCoins ++ slotCoins) wAP := by
    obtain ⟨aC3, hSp3, _, hM3⟩ := RetimedMainNoiseAddressCm.mounted_address
      (RetimedMainExactSetupCm.sigma q.N B) n 1 u address
    let mid3 := AddressPoolCm.bank (Pair.setup [] [] [] (Compact.bin 1))
      (ScanReader.buffer (RetimedMainNoiseSlotCm.header (RetimedMainExactSetupCm.sigma q.N B) q.N n Q r u) []) 1 []
    let blank3 := LiveSharedPoolCm.idle (RetimedMainNoiseSlotCm.header (RetimedMainExactSetupCm.sigma q.N B) q.N n Q r u) 1 []
    have wipe3 := Block.clear_exec (.inl .second : LiveSharedPoolCm.Tape) (m := mid3) (s := blank3)
      (a := Compact.bin 1) rfl rfl (by
        rintro (port | (_ | b')) other
        · cases port <;> first | rfl | exact (other rfl).elim
        · rfl
        · cases b' <;> rfl)
    have hArch1 : LiveSharedPoolCm.entry y = LiveSharedPoolCm.archiveRows [y] [] := by
      simp [LiveSharedPoolCm.archiveRows]
    have ahead3 := wipe3.draw.seq (by rwa [hArch1] at hPoolExec)
    rw [List.nil_append] at ahead3
    have hEqA : aC3 = addrCoins := List.append_cancel_right (hSp3.symm.trans hSpA)
    rw [hEqA] at hM3
    exact ⟨_, hM3.seq (Draw.Block.choose_yes (D := stop) (cond := flag) rfl ahead3)⟩
  let usedBits := addrCoins ++ slotCoins
  have hSplitBits : bits = usedBits ++ tail := by rw [hSpA, hSpS, List.append_assoc]
  have hCovUsed : Draw.Covers w 0 usedBits := covers_prefix_of_append (hSplitBits ▸ cover)
  let hdr := RetimedMainNoiseSlotCm.header (RetimedMainExactSetupCm.sigma q.N B) q.N n Q r u
  let initArch := LiveSharedPoolCm.archiveRows [y] []
  let readySlot := LiveSharedPoolCm.idle hdr 0 initArch
  have hFirstPhase := addressLink.drawRun hAddrPool (m := wide)
    (s := FreshSetupPhaseCm.bank readySlot prep fl) (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | b')) inactive
      · cases inactive
      · rfl
      · cases b' <;> rfl)
  let suffix := Fair.drop usedBits.length w
  let probeBits := BitZFair.readPrefix fl suffix
  have hRelRev : List.Forall₂ (OutcomeR q.N (Strong n)) ([Outcome.row leaf] : List _).reverse [y].reverse :=
    List.Forall₂.cons hRecY List.Forall₂.nil
  obtain ⟨book, probeTail, _, hProbeRead, hCovProbe, hProbeRun⟩ :=
    MainFixedProbeArchiveCm.run P (fun i => (P i).form) (fun _ => rfl)
      (fun i => numbers (P i) (LateUniformProbeFamily.width q.N)) (fun _ => rfl) ok A suffix
      hRelRev (by simp : [y].reverse.length ≤ 1)
      (by simp [AcceptedFieldArchiveCm.accepted]) tables fees source big dimension coeff fl enough
  have hArchEq : FieldArchiveDecodeCm.archive ([y].reverse.map fun z => .pair z .nil) = initArch := by
    simp [FieldArchiveDecodeCm.archive, initArch, LiveSharedPoolCm.archiveRows, LiveSharedPoolCm.entry]
  rw [hArchEq] at hProbeRun
  let retained := FreshSetupPhaseCm.bank readySlot prep fl initArch
  have hSave := Block.copy_exec (m := FreshSetupPhaseCm.bank readySlot prep fl) (s := retained)
    (a := initArch) (.inl (.inr (some true)) : FreshSetupPhaseCm.Tape) (.inr none) (by decide)
    rfl rfl rfl (by
      rintro (_ | (_ | b')) other
      · rfl
      · exact (other rfl).elim
      · cases b' <;> rfl)
  let phaseOut := FreshSetupPhaseCm.output hdr
    (ScanReader.state probeBits (Wave3GCompactProbeMount.encoded P book) false) initArch
  have hLater := probeLink.drawRun hProbeRun (m := retained) (s := phaseOut)
    (by rintro ((i | b') | x); rfl; cases b' <;> rfl; cases x; rfl)
    (by rintro ((i | b') | x); rfl; cases b' <;> rfl; cases x; rfl)
    (by
      rintro ((i | (_ | b')) | (_ | ext)) inactive
      · cases inactive
      · rfl
      · cases b' <;> first | rfl | cases inactive
      · rfl
      · cases ext <;> cases inactive)
  have hProbes := hSave.draw.seq hLater
  rw [List.nil_append] at hProbes
  have hPhaseExec := hFirstPhase.seq (Draw.Block.choose_yes (D := skip) (cond := live) rfl hProbes)
  have hOpened := setupLink.drawRun hPhaseExec
    (m := FreshSetupEntryCm.bank publicDone wide mid (Compact.bin 1))
    (s := FreshSetupEntryCm.bank publicDone phaseOut mid (Compact.bin 1))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((_ | _) | b') fail
      · rfl
      · cases fail
      · cases b' <;> rfl)
  have hSequel := setup.drawRun hOpened (m := widened)
    (s := PlannedCompactSetupCm.store
      (FreshSetupEntryCm.bank publicDone phaseOut mid (Compact.bin 1)) saved (ProbeSourceMountCm.finish q))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (u' | p)) fail
      · cases fail
      · cases u'; rfl
      · cases p <;> rfl)
  have hFull := (((installed.seq ready).seq boot').seq changed).draw.seq hSequel
  rw [List.nil_append] at hFull
  have hCovBoth : Draw.Covers w 0 (usedBits ++ probeBits) := by
    apply Draw.covers_append.mpr
    refine ⟨hCovUsed, ?_⟩
    simpa only [Nat.zero_add, Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp hCovProbe
  exact ⟨usedBits, probeBits, book, probeTail, y, _, basis, hSplitBits, rfl, hProbeRead,
    hRecY, hYW, hCovBoth, hFull⟩

end CanonicalExecHelpers

section WideCompactHelper

open private setup from CofinalFreshAuxCm
open private boot aux from FreshAuxSetupFromGeometryCm

theorem cofinal_wide_compact_eq (q : ProbePlanNumbersCm.Query) (j f : ℕ)
    {outWide : Store CofinalGroupedAndWideCm.Wide Cell} {coins bits : List Bool} {work paid : ℕ}
    {w : Stream} {s : Store FreshAuxProbeMountCm.Tape Cell}
    (hWideExec : CofinalWideSetupCm.block.Exec (CofinalWideSetupCm.initial q j f) outWide coins work)
    (hWideCov : Draw.Covers w 0 coins)
    (hAux : FreshAuxProbeMountCm.block.Exec
      (FreshAuxProbeMountCm.start (SetupFromGeometryCm.readyBank q.N (CofinalWideNumericCm.level q)
        (CofinalWideNumericCm.height q) 1 (CofinalWideNumericCm.probeWidth q)
        (CofinalWideNumericCm.fuel q)
        (WideLiteralFreshSeedCm.actual q.N (CofinalWideNumericCm.level q) (CofinalWideNumericCm.height q))))
      s bits paid)
    (hAuxCov : Draw.Covers w 0 bits) :
    outWide (FreshAuxAfterMainCm.auxPublic .x) = Compact.bin q.N ∧
    outWide (FreshAuxAfterMainCm.auxPublic .j) = Compact.bin j ∧
    outWide (FreshAuxAfterMainCm.auxPublic .f) = Compact.bin f := by
  let n := CofinalWideNumericCm.level q
  let h := CofinalWideNumericCm.height q
  let A := CofinalWideNumericCm.probeWidth q
  let fl := CofinalWideNumericCm.fuel q
  let built := WideLiteralFreshSeedCm.actual q.N n h
  let u := WideActualFreshSetupGeometryCm.closure q.N n h
  let data := FreshSetupPacketCm.payload q.N n h 1 u
  let publicState := FreshSetupBootCm.configured q.N j f data false
  let mid := tape (.pair (ScanReader.buffer (FreshAddressTapeCm.header q.N h) []) (AddressPoolCm.seed q.N n u))
  let armed := FreshAuxSetupFromGeometryCm.store
    (FreshSetupEntryCm.bank publicState (SetupFromGeometryCm.readyBank q.N n h 1 A fl built) mid (Compact.bin 1))
    (fun _ => [])
  let final := FreshAuxSetupFromGeometryCm.store
    (FreshSetupEntryCm.bank publicState (fun i => s (.inl i)) mid (Compact.bin 1))
    (fun i => s (.inr i))
  obtain ⟨_, hFormed⟩ := WideCanonicalSetupFromGeometryCm.exec q.N j f n h 1 A fl
  have hPrep := boot.subrun hFormed (m := FreshAuxSetupFromGeometryCm.initial q.N j f n h 1 A fl)
    (s := armed) (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h' <;> first | rfl | cases h')
  have hLive := aux.drawRun hAux (m := armed) (s := final)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
    (by rintro (((_ | _) | i) | _) h' <;> first | rfl | (cases i <;> rfl) | cases h')
  have hSub : FreshAuxSetupFromGeometryCm.block.Exec
      (FreshAuxSetupFromGeometryCm.initial q.N j f n h 1 A fl) final bits
      (WideCanonicalSetupFromGeometryCm.price q.N n h 1 + 1 + paid) := by
    simpa only [FreshAuxSetupFromGeometryCm.block, List.nil_append] using hPrep.draw.seq hLive
  obtain ⟨wNum, hNum⟩ := CofinalWideSetupCm.numerals q j f
  have hMnt := drawSub setup CofinalFreshAuxCm.port (fun _ => rfl) hSub
    (CofinalWideSetupCm.connected q j f)
  have hCan : CofinalWideSetupCm.block.Exec (CofinalWideSetupCm.initial q j f)
      (overlay setup (CofinalWideSetupCm.ready q j f) final) bits
      (wNum + 1 + (WideCanonicalSetupFromGeometryCm.price q.N n h 1 + 1 + paid)) := by
    simpa only [CofinalWideSetupCm.block, List.nil_append] using hNum.draw.seq hMnt
  obtain ⟨hEq, _⟩ := draw_exec_unique hWideExec hCan hWideCov hAuxCov
  rw [hEq]
  refine ⟨?_, ?_, ?_⟩
  · exact overlay_at setup (CofinalWideSetupCm.ready q j f) final (i := .inl (.inl (.inl .x))) rfl
  · exact overlay_at setup (CofinalWideSetupCm.ready q j f) final (i := .inl (.inl (.inl .j))) rfl
  · exact overlay_at setup (CofinalWideSetupCm.ready q j f) final (i := .inl (.inl (.inl .f))) rfl

end WideCompactHelper


end Wave3GConcreteGoldenStage1Cm
