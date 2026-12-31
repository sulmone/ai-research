/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStage1BridgeCm
public import Wave3GConcreteGoldenStage4ExecPackCm_draft
public import Batteries.Tactic.OpenPrivate
public import Wave3GConcreteGoldenStage1BaseCm
import all Wave3GConcreteGoldenStage1BaseCm
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
public import AddressPoolCm
import all AddressPoolCm
public import FreshAuxAfterMainCm
public import SharedSlotTapeCm
import all SharedSlotTapeCm
public import PlannedCompactSetupCm
import all PlannedCompactSetupCm
public import FreshSetupEntryCm
import all FreshSetupEntryCm
public import FreshSetupPhaseCm
import all FreshSetupPhaseCm
public import CofinalGroupedAuxCm
import all CofinalGroupedAuxCm
public import CofinalFreshAuxCm
import all CofinalFreshAuxCm
public import CompactSourcePlanCm
import all CompactSourcePlanCm
import all LiveSharedPoolCm
import all ExactAuxJobCodecCm
import all CofinalMainSignedSchedulerCm
import all PrivateThenSetupCm
import all FreshAuxAfterMainCm
import all CofinalGroupedAndWideCm
import all RetimedMainPlannedSetupCm
import all GroupedAuxAfterMainCm
import all AuxiliaryFromPlanCm
import all CofinalLiveFieldFamilyCm
import all CofinalMainResidentReadCm
import all CofinalWinningMixedCm

public section

/-! Exact literal characterization of Stage-1 rows, `projectedPayload`, `aKey.key`,
`qSplit`, `pStock`, and `firstJob :: restJobs` on ANY
`st1 : Wave3GConcreteGoldenStage1BridgeCm.Stage1BridgeData ...` — without modifying
`Stage1BridgeCm.lean` or any `a1_patches/*.lean` file.

By prefix-free determinism of `Draw.Block.Exec` (`draw_exec_unique`) across
`firstRest`, `groupedRest`, and `preludeRest`, deterministic `Block.Exec`
(`block_exec_unique`) across `FieldArchiveDecodeCm.block` and
`CofinalMainResidentFeedCm.block`, and `TreeIO.tape` / `BitYLocal.num_inj`
injectivity, every field of `st1` exposed to Stages 2–4 reduces to an explicit
literal formula depending ONLY on
`(column, privateRates, margin, k, u, v, pos, setupOut.main.leafMain,
  setupOut.main.PMain, setupOut.main.bookMain, setupOut.wide.leafWide,
  setupOut.groupedPool.a0Grp, setupOut.groupedPool.aTailGrp)`. -/
noncomputable section
namespace Wave3GConcreteGoldenStage1LiteralCm

open Filter Real IntegerInputScales BitTape BitXCode BitYCost BitYBackend
open BitTape.TreeIO (tape state width)
open BitTape.Private.Entry (Setting)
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
open KalaiCompositeRow (Classes classEquiv)
open CofinalIdealWinningFloorCm (Seeded)
open Wave3GPrivateTenCenteredVisit (raw)
open ExpandedRadixRecoveryCm (overlay overlay_at overlay_off injection_off drawSub)
open CofinalOversampleProductionObservedCm (source privateOut)
open Wave3GConcreteOpeningWiringCm (nMain MMain nGrp MGrp nWide MWide auxCount auxGroups
  probeFuel rMainPool rMainProbe rGroupedPool rGroupedProbe rWidePool rWideProbe
  groupOutcomes SetupScales SetupOpened)
open Wave3GConcreteAdmittedUnpackCm (ConcreteSetup)
open Wave3GConcreteGoldenStage1Cm (splitQuery stockAuxPlan Stage1Point
  streamOfList covers_streamOfList covers_prefix_of_append
  stage1ProbeBudgets_of_poly_A Stage1ProbeBudgets
  retimedMainRoom retimedMain_replyFits retimedMainRoom_rate
  splitGroupedStart splitGroupedPrepared splitGroupedPrepare_exec
  splitAuxDecodeHyp_of_splitPlan draw_exec_unique
  splitQuery_mainRates splitQuery_mainFixed splitQuery_index splitQuery_saved
  stockAuxPlan_input castFamily castFamilyND castTuple castTupleND
  castTuple_read castTupleND_read transport_degree
  qFam pFam qFam_N pFam_N hMainDeg_eq hMainHeight_eq hMainFields_eq
  hGrpHeight_eq hGrpFields_eq hWideGeom_eq exactBits_split readPrefix_streamOfList
  hMMainLe_aux hMWideLe_aux mGrp_le_self archiveRows_eq_archive
  afterPriv_eq_bank setupLink_get_afterPriv afterFirst_eq_bank afterGrouped_eq_bank
  beforeMain_eq_residentBank splitGrouped_same_start descending_nonempty
  cofinal_wide_compact_eq sigma_size_rate_stage1)
open Wave3GConcreteGoldenStage1BridgeCm (Stage1BridgeData stage1_outcomeR_row_of_accepted)
open Wave3GConcreteGoldenStage2InstCm (treeIO_tape_inj)
open Wave3GConcreteGoldenStage4ExecPackCm (projectedPayload project_call_exact block_exec_unique)
open private groupedAuxSetupFromGeometry_opened_compact from Wave3GConcreteGoldenStage1BaseCm
open PrivateThenSetupCm (privateLink setupLink)
open GroupedAuxAfterMainCm (front aux)
open CofinalGroupedAndWideCm (oldLink wide)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart preludeStart groupedStart firstStart firstRest groupedRest preludeRest)
open private flag live stop from AddressPoolCm
open FreshAuxAfterMainCm (restore)
open private drawBody finishBody from SharedSlotTapeCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 178000
set_option linter.style.haveILetI false

/-! ## Section 1. Explicit `literalMainKey` and Codec / Archive Injectivity Lemmas -/

/-- Exact base closure `T` produced by `FreshSeedMountCm.callbacks` on the canonical
literal seed `WideLiteralFreshSeedCm.actual N (nMain N) (MMain N)` at `(Q, r)`. -/
@[expose] def literalMainBase (N Q r : ℕ) : T :=
  let hB := (WideLiteralFreshSeedCm.build N (nMain N) (MMain N)).1
  (FreshSeedMountCm.callbacks hB Q r).2.choose_spec.choose

/-- Exact `Setting.data` tree for the Main field on `N` and `leafMain`, depending ONLY on
`(k, N, leafMain)`. -/
@[expose] def literalMainData (k N : ℕ) (leafMain : Accepted (nMain N)) : T :=
  let n := nMain N
  let Q := leafMain.Q
  let r := leafMain.r
  let bad := MainSettledSettingCm.discriminant N leafMain
  let base := literalMainBase N Q r
  let guardIn := T.pair (num 1) (.pair (num n) (.pair (num Q)
    (.pair (num r) (.pair base (BitYSetup.Field.Guard.tree leafMain.coefficients)))))
  T.pair (num N) (.pair (num Q) (.pair (num r) (.pair (num n)
    (.pair (integer bad) (.pair guardIn (.pair (BitYNumber.topTree k N) (BitYNumber.schedTree k N)))))))

/-- Exact `st1.aKey.key` tree installed at the end of Stage 1, depending ONLY on
`(column, privateRates, margin, k, N, pos, leafMain, PMain, bookMain)`. -/
def literalMainKey (column privateRates : Parameters) (margin : ℚ) (k N : ℕ) (pos : 0 < N)
    (leafMain : Accepted (nMain N))
    (PMain : FieldSlot 0 → Proposal N (nMain N))
    (bookMain : LateUniformProbeFamily.Tuple PMain) : T :=
  let q := splitQuery column privateRates margin N pos
  let sLvl := MainCofinalLevelMountCm.query q
    column.base.numerator column.base.denominator column.base.positive column.baseBound
  let c := MainRetimedMarkedReserveCm.plan N (MainLevelTapeNumbersCm.B sLvl)
  let drives := CofinalMainCorrectedKeyCm.selectors q
    column.base.numerator column.base.denominator column.base.positive column.baseBound
  let probes := MainSettledProbeCountCm.countPacket
    (MainSettledProbeCountCm.raw PMain bookMain)
    (MainSettledProbeCountCm.count PMain)
  MainSettledSettingCm.carry
    (literalMainData k N leafMain)
    (MainActualResidentDispatchCm.numerals c drives.1 drives.2)
    (MainResidentFloorDispatchCm.stored c probes)

private theorem installed_key_eq_of_base
    (column privateRates : Parameters) (margin : ℚ) (k N : ℕ) (pos : 0 < N)
    (leafMain : Accepted (nMain N))
    (PMain : FieldSlot 0 → Proposal N (nMain N))
    (bookMain : LateUniformProbeFamily.Tuple PMain)
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (base : T) {Kcap Bcap : ℕ}
    (hBcall : ∀ i, Call base (num i.val)
      (integer (baseForm N (nMain N) leafMain.Q leafMain.r i)) Kcap)
    (hCB : ∀ i, (BitYSetup.Field.Guard.read leafMain.coefficients i).natAbs.size ≤ Bcap) :
    let q := splitQuery column privateRates margin N pos
    let probes := MainSettledProbeCountCm.countPacket
      (MainSettledProbeCountCm.raw PMain bookMain)
      (MainSettledProbeCountCm.count PMain)
    let a : Setting k q.N := MainSettledSettingCm.setting rh cg
      (MainSettledSettingCm.source N leafMain base Kcap Bcap hBcall hCB)
      (MainSettledSettingCm.discriminant N leafMain) .nil probes
    let sLvl := MainCofinalLevelMountCm.query q
      column.base.numerator column.base.denominator column.base.positive column.baseBound
    let c := MainRetimedMarkedReserveCm.plan N (MainLevelTapeNumbersCm.B sLvl)
    let drives := CofinalMainCorrectedKeyCm.selectors q
      column.base.numerator column.base.denominator column.base.positive column.baseBound
    let guardIn := T.pair (num 1) (.pair (num (nMain N)) (.pair (num leafMain.Q)
      (.pair (num leafMain.r) (.pair base (BitYSetup.Field.Guard.tree leafMain.coefficients)))))
    let data := T.pair (num N) (.pair (num leafMain.Q) (.pair (num leafMain.r) (.pair (num (nMain N))
      (.pair (integer (MainSettledSettingCm.discriminant N leafMain))
        (.pair guardIn (.pair (BitYNumber.topTree k N) (BitYNumber.schedTree k N)))))))
    (CofinalMainCorrectedKeyCm.installed q
      column.base.numerator column.base.denominator column.base.positive column.baseBound a probes).key =
    MainSettledSettingCm.carry data
      (MainActualResidentDispatchCm.numerals c drives.1 drives.2)
      (MainResidentFloorDispatchCm.stored c probes) := rfl

/-- Exact literal syntax tree returned by `WideLiteralSetupArchiveCm.answer` for any
slot outcome `Outcome N (Accepted n)`. -/
@[expose] def literalOutcomeTree {N n : ℕ} : Outcome N (Accepted n) → T
  | .failed => BitYSetup.Field.Guard.failed
  | .factor d _ => BitYSetup.Field.Guard.factor d
  | .row a => WideLiteralSetupArchiveCm.rowTree a.Q a.r a.coefficients a.field

theorem answer_eq_literalOutcomeTree {N n : ℕ} [NeZero N]
    (base : ℕ → ℕ → FieldIncidences.Form (n + 2)) (Q r : ℕ) (xs : List (Option ℤ)) :
    WideLiteralSetupArchiveCm.answer Q r xs (BitNumericalFieldSetup.run (N := N) Q r (base Q r) xs) =
      literalOutcomeTree (SharedRootDrawCm.result (N := N) base Q r xs) := by
  rw [SharedRootDrawCm.result, ← BitNumericalFieldSetup.finish_eq]
  dsimp only [BitNumericalFieldSetup.finish]
  cases BitNumericalFieldSetup.run (N := N) Q r (base Q r) xs <;> rfl

theorem outcomeR_literalOutcomeTree (N : ℕ) {n : ℕ} (o : Outcome N (Accepted n)) :
    OutcomeR N (Strong n) o (literalOutcomeTree o) := by
  cases o with
  | failed => exact ⟨rfl, trivial⟩
  | factor d _ => exact ⟨rfl, rfl, rfl, trivial⟩
  | row a => exact stage1_outcomeR_row_of_accepted N a

theorem rowTree_cast_accepted {n₁ n₂ : ℕ} (h : n₁ = n₂) (lf : Accepted n₁) :
    WideLiteralSetupArchiveCm.rowTree (h ▸ lf).Q (h ▸ lf).r (h ▸ lf).coefficients (h ▸ lf).field =
      WideLiteralSetupArchiveCm.rowTree lf.Q lf.r lf.coefficients lf.field := by
  subst h; rfl

theorem listTree_pair_nil_inj :
    ∀ {xs ys : List T},
      FieldArchiveDecodeCm.listTree (xs.map fun y => .pair y .nil) =
        FieldArchiveDecodeCm.listTree (ys.map fun y => .pair y .nil) →
      xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    obtain ⟨hxy, htl⟩ := T.pair.inj h
    obtain ⟨rfl, _⟩ := T.pair.inj hxy
    exact congrArg (x :: ·) (listTree_pair_nil_inj htl)

/-- `FieldArchiveDecodeCm.archive` on `.pair y .nil`-wrapped row lists is injective. -/
theorem archive_pair_nil_inj {xs ys : List T}
    (h : FieldArchiveDecodeCm.archive (xs.map fun y => .pair y .nil) =
      FieldArchiveDecodeCm.archive (ys.map fun y => .pair y .nil)) :
    xs = ys := by
  have hRun₁ := FieldArchiveDecodeCm.run (xs.map fun y => .pair y .nil)
  have hRun₂ := FieldArchiveDecodeCm.run (ys.map fun y => .pair y .nil)
  rw [← h] at hRun₂
  have hBankEq := block_exec_unique FieldArchiveDecodeCm.block hRun₁ hRun₂
  have hOutEq : tape (FieldArchiveDecodeCm.listTree (xs.map fun y => .pair y .nil)) =
      tape (FieldArchiveDecodeCm.listTree (ys.map fun y => .pair y .nil)) :=
    congrFun hBankEq .output
  exact listTree_pair_nil_inj (treeIO_tape_inj hOutEq)

/-- `projectedPayload outs rows` depends only on `rows` whenever `outs` is `OutcomeR`-typed
against `rows`. -/
theorem projectedPayload_eq_of_typed_same_rows {N n : ℕ}
    {outs₁ outs₂ : List (Outcome N (Accepted n))} {rows : List T}
    (h₁ : List.Forall₂ (OutcomeR N (Strong n)) outs₁ rows)
    (h₂ : List.Forall₂ (OutcomeR N (Strong n)) outs₂ rows) :
    projectedPayload outs₁ rows = projectedPayload outs₂ rows := by
  have c₁ := (project_call_exact h₁ le_rfl).1
  have c₂ := (project_call_exact h₂ le_rfl).1
  obtain ⟨b₁, e₁, p₁, r₁⟩ := c₁
  obtain ⟨b₂, e₂, p₂, r₂⟩ := c₂
  obtain ⟨rfl, rfl⟩ := T.pair.inj (p₁.symm.trans p₂)
  exact (T.pair.inj (BitYProbeCount.evaluation_unique r₁.value r₂.value)).2

/-- On literal outcome trees, `projectedPayload` evaluates to `BitYPrivate.listTree` over
`AcceptedFieldArchiveCm.accepted outs`. -/
theorem projectedPayload_map_literalOutcomeTree {N n : ℕ}
    (outs : List (Outcome N (Accepted n))) :
    projectedPayload outs (outs.map literalOutcomeTree) =
      BitYPrivate.listTree
        (fun a => (WideLiteralSetupArchiveCm.rowTree a.Q a.r a.coefficients a.field).right.left)
        (AcceptedFieldArchiveCm.accepted outs) := by
  induction outs with
  | nil => rfl
  | cons o tl ih =>
    cases o with
    | failed => exact ih
    | factor _ _ => exact ih
    | row a => exact congrArg (T.pair _) ih

/-- Injectivity of `ProbePlanNumbersCm.saved` on `ProbePlanNumbersCm.Query`. -/
theorem saved_query_inj {q₁ q₂ : ProbePlanNumbersCm.Query}
    (h : ProbePlanNumbersCm.saved q₁ = ProbePlanNumbersCm.saved q₂) :
    q₁ = q₂ := by
  obtain ⟨hN0, hPlan⟩ := T.pair.inj h
  have hN : q₁.N = q₂.N := BitYLocal.num_inj hN0
  obtain ⟨hK, hRest⟩ := T.pair.inj hPlan
  obtain ⟨hdN, hK1⟩ := T.pair.inj hK
  obtain ⟨hdD, hK2⟩ := T.pair.inj hK1
  obtain ⟨hcN, hcD⟩ := T.pair.inj hK2
  obtain ⟨hab, hTail⟩ := T.pair.inj hRest
  obtain ⟨ha, hb⟩ := T.pair.inj hab
  have hKnobs : q₁.knobs = q₂.knobs := by
    rcases q₁ with ⟨N₁, pos₁, ⟨dn₁, dd₁, cn₁, cd₁, p1₁, p2₁, p3₁, p4₁⟩, a₁, b₁, d₁, bd₁, tl₁⟩
    rcases q₂ with ⟨N₂, pos₂, ⟨dn₂, dd₂, cn₂, cd₂, p1₂, p2₂, p3₂, p4₂⟩, a₂, b₂, d₂, bd₂, tl₂⟩
    dsimp only at hdN hdD hcN hcD ⊢
    have e1 := BitYLocal.num_inj hdN
    have e2 := BitYLocal.num_inj hdD
    have e3 := BitYLocal.num_inj hcN
    have e4 := BitYLocal.num_inj hcD
    subst e1; subst e2; subst e3; subst e4
    rfl
  rcases q₁ with ⟨N₁, pos₁, k₁, a₁, b₁, d₁, bd₁, tl₁⟩
  rcases q₂ with ⟨N₂, pos₂, k₂, a₂, b₂, d₂, bd₂, tl₂⟩
  dsimp only at hN hKnobs ha hb hTail
  have ea := BitYLocal.num_inj ha
  have eb := BitYLocal.num_inj hb
  subst hN; subst hKnobs; subst ea; subst eb; subst hTail
  rfl

private theorem coeff_tree_inj {c₁ c₂ : ScaleBandJobCm.Coefficient}
    (h : c₁.tree = c₂.tree) : c₁ = c₂ := by
  obtain ⟨hn, hd⟩ := T.pair.inj h
  rcases c₁ with ⟨n₁, d₁, p₁, b₁⟩
  rcases c₂ with ⟨n₂, d₂, p₂, b₂⟩
  have en := BitYLocal.num_inj hn
  have ed := BitYLocal.num_inj hd
  subst en; subst ed; rfl

private theorem bit_tree_inj {b₁ b₂ : Bool} (h : T.bit b₁ = T.bit b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> first | rfl | cases h

private theorem spec_tree_inj {s₁ s₂ : ScaleBandJobCm.Spec}
    (h : s₁.tree = s₂.tree) : s₁ = s₂ := by
  obtain ⟨h1, r1⟩ := T.pair.inj h
  obtain ⟨h2, r2⟩ := T.pair.inj r1
  obtain ⟨h3, r3⟩ := T.pair.inj r2
  obtain ⟨h4, hFast⟩ := T.pair.inj r3
  obtain ⟨htL, htU⟩ := T.pair.inj h1
  obtain ⟨hsS, hbS⟩ := T.pair.inj h2
  obtain ⟨hrat, hbase⟩ := T.pair.inj h3
  obtain ⟨haL, haU⟩ := T.pair.inj h4
  rcases s₁ with ⟨tl₁, tu₁, ss₁, bs₁, rt₁, al₁, au₁, ba₁, fa₁⟩
  rcases s₂ with ⟨tl₂, tu₂, ss₂, bs₂, rt₂, al₂, au₂, ba₂, fa₂⟩
  have e1 := coeff_tree_inj htL
  have e2 := coeff_tree_inj htU
  have e3 := coeff_tree_inj hsS
  have e4 := coeff_tree_inj hbS
  have e5 := coeff_tree_inj hrat
  have e6 := coeff_tree_inj hbase
  have e7 := coeff_tree_inj haL
  have e8 := coeff_tree_inj haU
  have e9 := bit_tree_inj hFast
  subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
  rfl

/-- Injectivity of `ScaleBandPlanCm.specs` on `List ScaleBandJobCm.Spec`. -/
theorem specs_inj :
    ∀ {xs ys : List ScaleBandJobCm.Spec},
      ScaleBandPlanCm.specs xs = ScaleBandPlanCm.specs ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    obtain ⟨hxy, htl⟩ := T.pair.inj h
    rw [spec_tree_inj hxy, specs_inj htl]

/-- From `(CofinalAuxInputCm.output p₁).left = (CofinalAuxInputCm.output p₂).left`, both plans
have the same modulus `N`, the same band list `bands`, and identical compiled runtime jobs. -/
theorem jobs_eq_of_aux_output_left_eq {p₁ p₂ : CofinalAuxInputCm.Plan}
    (h : (CofinalAuxInputCm.output p₁).left = (CofinalAuxInputCm.output p₂).left) :
    p₁.N = p₂.N ∧
    p₁.bands = p₂.bands ∧
    ExactAuxJobListCm.jobs p₁.numeric p₁.bands =
      ExactAuxJobListCm.jobs p₂.numeric p₂.bands := by
  obtain ⟨hPkt, hSpecs⟩ := T.pair.inj h
  have hN : p₁.N = p₂.N := BitYLocal.num_inj (T.pair.inj hPkt).1
  have hBands : p₁.bands = p₂.bands := specs_inj hSpecs
  refine ⟨hN, hBands, ?_⟩
  have hJobEq : ExactAuxJobCodecCm.job p₁.numeric = ExactAuxJobCodecCm.job p₂.numeric := by
    funext sp
    unfold ExactAuxJobCodecCm.job ExactAuxJobCodecCm.alphabet ExactAuxDegreeMountCm.height
    change (⟨Wave3GExactAuxAlphabet.alphabetWord p₁.N sp.targetLower.numerator sp.targetLower.denominator,
      Wave3GExactAuxAlphabet.alphabetWord p₁.N sp.targetUpper.numerator sp.targetUpper.denominator,
      ⟨0, BitSeedSelection.IntegerSchedule.height p₁.N (Wave3GExactAuxDegree.degree p₁.N),
        Wave3GExactAuxAlphabet.alphabetWord p₁.N sp.sourceSpan.numerator sp.sourceSpan.denominator,
        Wave3GExactAuxAlphabet.alphabetWord p₁.N sp.bulkSpan.numerator sp.bulkSpan.denominator,
        Wave3GExactAuxAlphabet.alphabetWord p₁.N sp.rational.numerator sp.rational.denominator,
        Wave3GExactAuxAlphabet.alphabetWord p₁.N sp.algebraicLower.numerator sp.algebraicLower.denominator,
        Wave3GExactAuxAlphabet.alphabetWord p₁.N sp.algebraicUpper.numerator sp.algebraicUpper.denominator,
        sp.base.cutoff p₁.N, sp.fast⟩⟩ : CorrectedRuntimeBandQueueCm.Job) = _
    rw [hN]; rfl
  unfold ExactAuxJobListCm.jobs
  rw [hJobEq, hBands]

/-! ## Section 2. Literal Slot & Pool Execution Lemmas -/

/-- Strengthened `RetimedMainNoiseSlotCm.ready` pinning the output tree literally to
`.pair (literalOutcomeTree a) .nil`. -/
theorem retimedMain_ready_literal (σ N n Q r A D K W : ℕ) [NeZero N] {u m v : T}
    (left : Call u (num Q) m A) (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (fit : RetimedMainNoiseSlotCm.ReplyFits σ N n Q r A D K u W) :
    Private.Observe.Ready (RetimedMainNoiseSlotCm.reader σ N n Q r)
      RetimedMainNoiseSlotCm.program (RetimedMainNoiseSlotCm.header σ N n Q r u)
      (RetimedMainNoiseSlotCm.visit σ N n Q r A D K) (RetimedMainNoiseSlotCm.slotBits σ N n) W
      (fun a out => out = .pair (literalOutcomeTree a) .nil ∧ width out ≤ W) := by
  intro w bounded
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
    have hCall : Call RetimedMainNoiseSlotCm.program
        (.pair (RetimedMainNoiseSlotCm.header σ N n Q r u) (.bits w)) .nil
        (RetimedMainNoiseSlotCm.visit σ N n Q r A D K) :=
      Call.body ((Within.app Within.lam tick (Within.arg.no Within.literal)).mono
        (by unfold RetimedMainNoiseSlotCm.visit; omega))
    refine ⟨.nil, hCall, fit w bounded .nil hCall, ?_⟩
    rw [RetimedMainNoiseSlotCm.reader_read]
    simp [RetimedMainNoiseSlotCm.slotRun, drawn]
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
    rw [answer_eq_literalOutcomeTree] at finished
    let outTree := T.pair (literalOutcomeTree (SharedRootDrawCm.result (N := N) (baseForm N n) Q r xs)) .nil
    have endRun : Within finishBody ρ' outTree _ :=
      Within.arg.yes (finished.mk Within.literal)
    have hCall : Call RetimedMainNoiseSlotCm.program
        (.pair (RetimedMainNoiseSlotCm.header σ N n Q r u) (.bits w)) outTree
        (RetimedMainNoiseSlotCm.visit σ N n Q r A D K) :=
      Call.body ((Within.app Within.lam tick endRun).mono
        (by unfold RetimedMainNoiseSlotCm.visit allBits; omega))
    refine ⟨outTree, hCall, fit w bounded outTree hCall, ?_⟩
    rw [RetimedMainNoiseSlotCm.reader_read]
    simp only [RetimedMainNoiseSlotCm.slotRun, drawn, Option.map_some]
    exact ⟨by nofun, rfl, fit w bounded outTree hCall⟩

theorem retimedMain_slot_exec_literal {σ N n Q r A D K W : ℕ} [NeZero N] {u m v : T}
    (left : Call u (num Q) m A) (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (fit : RetimedMainNoiseSlotCm.ReplyFits σ N n Q r A D K u W)
    {bits tail : List Bool} {a : Outcome N (Accepted n)}
    (hit : RetimedMainNoiseSlotCm.slotRun σ (baseForm N n) Q r bits = some (a, tail)) :
    ∃ used, bits = used ++ tail ∧ used.length ≤ RetimedMainNoiseSlotCm.slotBits σ N n ∧
      width (.pair (literalOutcomeTree a) .nil) ≤ W ∧
      RetimedMainNoiseSlotCm.block.Exec
        (ScanReader.waiting (RetimedMainNoiseSlotCm.header σ N n Q r u) [])
        (ScanReader.state used (.pair (literalOutcomeTree a) .nil) false) used
        (RetimedMainNoiseSlotCm.price σ N n Q r A D K W u) := by
  obtain ⟨used, exactWord, read, _⟩ :=
    Observe.trace ((RetimedMainNoiseSlotCm.reader_read σ N n Q r bits).trans hit)
  obtain ⟨_, draws, _⟩ := RetimedMainNoiseSlotCm.slot_reached hit
  obtain ⟨⟨head, split, stop⟩, _, _⟩ := BitYGaussian.vector_out draws
  have same := List.append_cancel_right (exactWord.symm.trans split)
  subst head
  obtain ⟨out, ⟨rfl, size⟩, run⟩ := Private.Observe.run
    (retimedMain_ready_literal σ N n Q r A D K W left right calls fit) read stop
  exact ⟨used, exactWord, stop, size, run⟩

/-- Strengthened `SharedSlotTapeCm.ready` pinning the output tree literally to
`.pair (literalOutcomeTree a) .nil`. -/
theorem sharedSlot_ready_literal (N n Q r A D K W : ℕ) [NeZero N] {u m v : T}
    (left : Call u (num Q) m A) (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (fit : SharedSlotTapeCm.ReplyFits N n Q r A D K u W) :
    Private.Observe.Ready (SharedSlotTapeCm.reader N n Q r)
      SharedSlotTapeCm.program (SharedSlotTapeCm.header N n Q r u)
      (SharedSlotTapeCm.visit N n Q r A D K) (SharedRootDrawCm.slotBits N n) W
      (fun a out => out = .pair (literalOutcomeTree a) .nil ∧ width out ≤ W) := by
  intro w bounded
  let ρ := TreeIO.frame SharedSlotTapeCm.body
    (.pair (SharedSlotTapeCm.header N n Q r u) (.bits w)) .nil
  have a : Within .arg ρ (.pair (SharedSlotTapeCm.header N n Q r u) (.bits w)) 2 := .arg
  have setup := (Within.literal (y := BitYGaussian.vector)).mk a.left.left
  have input := a.left.right.left.mk a.right
  have tick := Within.app setup input
    (BitYGaussian.vector_count (SharedRootDrawCm.noise N) N.size (n + 2) w)
  change Within drawBody ρ _ _ at tick
  cases drawn : RoughDyadicCoefficientCursor.run (SharedRootDrawCm.noise N) N.size (n + 2) w with
  | none =>
    rw [drawn] at tick
    have hCall : Call SharedSlotTapeCm.program
        (.pair (SharedSlotTapeCm.header N n Q r u) (.bits w)) .nil
        (SharedSlotTapeCm.visit N n Q r A D K) :=
      Call.body ((Within.app Within.lam tick (Within.arg.no Within.literal)).mono
        (by unfold SharedSlotTapeCm.visit; omega))
    refine ⟨.nil, hCall, fit w bounded .nil hCall, ?_⟩
    rw [SharedRootDrawCm.slot_read]
    simp [SharedRootDrawCm.slotRun, drawn]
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
      (Nat.le_add_right _ (FiniteGaussianCost.radius (SharedRootDrawCm.noise N) N.size).size)
    have radius : (FiniteGaussianCost.radius (SharedRootDrawCm.noise N) N.size).size ≤
        allBits N n Q r (SharedRootDrawCm.noise N) :=
      Nat.le_add_left _ _
    have finished := WideLiteralSetupArchiveCm.finalize h.left h.right.left Within.literal
      h.right.right.left h.right.right.right decoded left right calls baseFits drawn radius
    rw [answer_eq_literalOutcomeTree] at finished
    let outTree := T.pair (literalOutcomeTree (SharedRootDrawCm.result (N := N) (baseForm N n) Q r xs)) .nil
    have endRun : Within finishBody ρ' outTree _ :=
      Within.arg.yes (finished.mk Within.literal)
    have hCall : Call SharedSlotTapeCm.program
        (.pair (SharedSlotTapeCm.header N n Q r u) (.bits w)) outTree
        (SharedSlotTapeCm.visit N n Q r A D K) :=
      Call.body ((Within.app Within.lam tick endRun).mono
        (by unfold SharedSlotTapeCm.visit allBits; omega))
    refine ⟨outTree, hCall, fit w bounded outTree hCall, ?_⟩
    rw [SharedRootDrawCm.slot_read]
    simp only [SharedRootDrawCm.slotRun, drawn, Option.map_some]
    exact ⟨by nofun, rfl, fit w bounded outTree hCall⟩

theorem sharedSlot_slot_exec_literal {N n Q r A D K W : ℕ} [NeZero N] {u m v : T}
    (left : Call u (num Q) m A) (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (fit : SharedSlotTapeCm.ReplyFits N n Q r A D K u W)
    {bits tail : List Bool} {a : Outcome N (Accepted n)}
    (hit : SharedRootDrawCm.slotRun (baseForm N n) Q r bits = some (a, tail)) :
    ∃ used, bits = used ++ tail ∧ used.length ≤ SharedRootDrawCm.slotBits N n ∧
      width (.pair (literalOutcomeTree a) .nil) ≤ W ∧
      SharedSlotTapeCm.block.Exec
        (ScanReader.waiting (SharedSlotTapeCm.header N n Q r u) [])
        (ScanReader.state used (.pair (literalOutcomeTree a) .nil) false) used
        (SharedSlotTapeCm.price N n Q r A D K W u) := by
  obtain ⟨used, exactWord, read, _⟩ :=
    Observe.trace ((SharedRootDrawCm.slot_read _ _ _ _).trans hit)
  obtain ⟨_, draws, _⟩ := SharedRootDrawCm.slot_reached hit
  obtain ⟨⟨head, split, stop⟩, _, _⟩ := BitYGaussian.vector_out draws
  have same := List.append_cancel_right (exactWord.symm.trans split)
  subst head
  obtain ⟨out, ⟨rfl, size⟩, run⟩ := Private.Observe.run
    (sharedSlot_ready_literal N n Q r A D K W left right calls fit) read stop
  exact ⟨used, exactWord, stop, size, run⟩

private theorem pool_travel_literal {N n Q r A D K W fields : ℕ} [NeZero N] {u m v : T}
    (left : Call u (num Q) m A) (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (fit : SharedSlotTapeCm.ReplyFits N n Q r A D K u W) (archive : List Cell)
    {bits tail : List Bool} {outs : List (Outcome N (Accepted n))}
    (hit : SharedRootDrawCm.poolRun (baseForm N n) Q r fields bits = some (outs, tail)) :
    ∃ used, bits = used ++ tail ∧
      List.Forall₂ (OutcomeR N (Strong n)) outs (outs.map literalOutcomeTree) ∧
      (∀ y ∈ outs.map literalOutcomeTree, (LiveSharedPoolCm.entry y).length ≤ W) ∧
      let h := SharedSlotTapeCm.header N n Q r u
      LiveSharedPoolCm.lap.Travel (.inr none) (LiveSharedPoolCm.idle h fields archive)
        (LiveSharedPoolCm.idle h 0 (LiveSharedPoolCm.archiveRows (outs.map literalOutcomeTree) archive))
        used (fields * LiveSharedPoolCm.lapLimit h W (SharedRootDrawCm.slotBits N n)
          (SharedSlotTapeCm.price N n Q r A D K W u)) := by
  induction fields generalizing archive outs bits with
  | zero =>
    cases hit
    refine ⟨[], rfl, .nil, by simp, ?_⟩
    simp only [List.map_nil, LiveSharedPoolCm.archiveRows, List.reverse_nil, List.flatMap_nil,
      List.nil_append, Nat.zero_mul]
    exact Draw.Runs.refl _ _
  | succ fields ih =>
    simp only [SharedRootDrawCm.poolRun] at hit
    cases first : SharedRootDrawCm.slotRun (N := N) (baseForm N n) Q r bits with
    | none => simp [first] at hit
    | some result =>
      obtain ⟨o, rest⟩ := result
      cases remaining : SharedRootDrawCm.poolRun (N := N) (baseForm N n) Q r fields rest with
      | none => simp [first, remaining] at hit
      | some results =>
        obtain ⟨os, last⟩ := results
        simp only [first, remaining, Option.bind_some, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hit
        obtain ⟨rfl, rfl⟩ := hit
        let h := SharedSlotTapeCm.header N n Q r u
        let y := literalOutcomeTree o
        obtain ⟨head, split, taken, fits, read⟩ :=
          sharedSlot_slot_exec_literal left right calls fit first
        obtain ⟨other, splitRest, records, widths, finished⟩ :=
          ih (LiveSharedPoolCm.entry y ++ archive) remaining
        have firstLap := LiveSharedPoolCm.lap_exec h y fields head archive read
        have ready : LiveSharedPoolCm.idle h (fields + 1) archive (.inr none) ≠ [] := by
          simp [LiveSharedPoolCm.idle, LiveSharedPoolCm.stored, Arena.tally]
        have carry := (firstLap.travel (i := .inr none) ready).trans finished
        have paid : LiveSharedPoolCm.stageFee h y head (SharedSlotTapeCm.price N n Q r A D K W u) + 2 ≤
            LiveSharedPoolCm.lapLimit h W (SharedRootDrawCm.slotBits N n)
              (SharedSlotTapeCm.price N n Q r A D K W u) := by
          have encoded : (LiveSharedPoolCm.entry y).length ≤ W := by
            simpa only [LiveSharedPoolCm.entry, TreeIO.tape_len] using fits
          have exactBits : (BitTape.bits head.reverse).length = head.length := by simp [BitTape.bits]
          unfold LiveSharedPoolCm.stageFee LiveSharedPoolCm.lapLimit
          omega
        have joined : LiveSharedPoolCm.archiveRows (os.map literalOutcomeTree)
            (LiveSharedPoolCm.entry y ++ archive) =
            LiveSharedPoolCm.archiveRows ((o :: os).map literalOutcomeTree) archive := by
          simp [LiveSharedPoolCm.archiveRows, y, List.append_assoc]
        rw [joined] at carry
        have retained : ∀ a ∈ (o :: os).map literalOutcomeTree, (LiveSharedPoolCm.entry a).length ≤ W := by
          intro a inside
          rcases List.mem_cons.mp inside with here | later
          · subst a; simpa only [LiveSharedPoolCm.entry, TreeIO.tape_len] using fits
          · exact widths a later
        refine ⟨head ++ other, by rw [split, splitRest, List.append_assoc],
          .cons (outcomeR_literalOutcomeTree N o) records, retained, ?_⟩
        dsimp only [h] at carry paid
        apply carry.mono
        rw [Nat.succ_mul]
        omega

theorem pool_exec_literal {N n Q r A D K W fields : ℕ} [NeZero N] {u m v : T}
    (left : Call u (num Q) m A) (right : Call m (num r) v D)
    (calls : ∀ i, Call v (num i.val) (integer (baseForm N n Q r i)) K)
    (fit : SharedSlotTapeCm.ReplyFits N n Q r A D K u W) (archive : List Cell)
    {bits tail : List Bool} {outs : List (Outcome N (Accepted n))}
    (hit : SharedRootDrawCm.poolRun (baseForm N n) Q r fields bits = some (outs, tail)) :
    ∃ used, bits = used ++ tail ∧
      List.Forall₂ (OutcomeR N (Strong n)) outs (outs.map literalOutcomeTree) ∧
      (∀ y ∈ outs.map literalOutcomeTree, (LiveSharedPoolCm.entry y).length ≤ W) ∧
      let h := SharedSlotTapeCm.header N n Q r u
      LiveSharedPoolCm.block.Exec (LiveSharedPoolCm.idle h fields archive)
        (LiveSharedPoolCm.idle h 0 (LiveSharedPoolCm.archiveRows (outs.map literalOutcomeTree) archive))
        used (LiveSharedPoolCm.price N n Q r A D K W fields u) := by
  obtain ⟨used, split, records, widths, run⟩ := pool_travel_literal left right calls fit archive hit
  exact ⟨used, split, records, widths, run.exit rfl⟩

/-! ## Section 3. Pointwise Canonical Literal Executors (Main, GroupedAux, Wide, Feed) -/

section CanonicalLiteralExecutors

attribute [local irreducible] AddressPoolCm.layout CofinalSplitPrivateColumnPlanCm.literal
  WideEnumeratedCofinalPlanCm.plan WideLiteralFreshSeedCm.actual
  Wave3GCompactProbeMount.encoded FreshAddressTapeCm.header SharedSlotTapeCm.header
  RetimedMainNoiseSlotCm.header AddressPoolCm.seed
  LiveSharedPoolCm.price Wave3GExactAuxDegree.degree CofinalAuxInputCm.output

open private entry probes setup from PlannedCompactSetupCm
open private setupLink from FreshSetupEntryCm
open private addressLink probeLink live skip from FreshSetupPhaseCm

private theorem main_setup_subrun_eq {N j cut n h A fl : ℕ} {planTree : T}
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

private theorem main_seedReplace_readyBank (pub : Store Compact.Stack Cell) (N n h fields A fl : ℕ)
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

/-- Literal `RetimedMainPlannedSetupCm.block.Exec` producing the exact literal `rowTree` on
the Main archive port! -/
theorem retimed_main_literal_exec (q : ProbePlanNumbersCm.Query) [NeZero q.N]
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
    let y := WideLiteralSetupArchiveCm.rowTree leaf.Q leaf.r leaf.coefficients leaf.field
    ∃ (used probeBits : List Bool) (book : Option (LateUniformProbeFamily.Tuple P))
      (probeTail : List Bool) (work : ℕ),
      bits = used ++ tail ∧
      probeBits = BitZFair.readPrefix (RetimedMainCofinalResumeCm.fuel q) (Fair.drop used.length w) ∧
      (FreshProbeTapeCm.reader P ok).read probeBits = some (book, probeTail) ∧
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
  intro k j cut n h built u publicDone mid y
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
  let wideStore := RetimedMainExactSetupCm.readyBank q.N n h 1 A fl B built
  let widened := PlannedCompactSetupCm.store
    (FreshSetupEntryCm.bank publicDone wideStore mid (Compact.bin 1)) saved (ProbeSourceMountCm.finish q)
  have planEq : Stage3NumericMountCm.plan (ProbePlanNumbersCm.geometry q) =
      SetupFromGeometryCm.packet q.N n h 1 := by
    unfold Stage3NumericMountCm.plan SetupFromGeometryCm.packet
    have hf : Stage3NumericMountCm.fields (ProbePlanNumbersCm.geometry q) = 1 := oneField
    rw [hf]; rfl
  have boot' := main_setup_subrun_eq (saved := saved) (fin := ProbeSourceMountCm.finish q) planEq initialized
  have hba : SetupFromGeometryCm.block = AfterNumericSetupCm.block := rfl
  rw [hba] at boot'
  obtain ⟨_, changed⟩ := MainCofinalTailNoiseMountCm.run q B n u previous a b positive floor restPlan
    rates rfl rfl rfl rfl rfl
  have outEq : MainCofinalNoiseMountCm.seedReplace previous (Wave3GPrivateTenMainInputs.sigma q.N B) q.N n u =
      widened :=
    main_seedReplace_readyBank publicDone q.N n h 1 A fl B built mid (Compact.bin 1) saved (ProbeSourceMountCm.finish q)
  rw [outEq] at changed
  obtain ⟨_, middleCb, baseCb, hQcall, hRcall, hBcall⟩ := FreshSeedMountCm.callbacks basis Q r
  have hFit1 := fit built basis
  obtain ⟨addrCoins, hSpA, _, _⟩ := AddressPoolCm.mounted_address n 1 u address
  have hSlotRun : RetimedMainNoiseSlotCm.slotRun (N := q.N) (RetimedMainExactSetupCm.sigma q.N B)
      (baseForm q.N n) Q r rest = some (.row leaf, tail) := by
    simpa only [RetimedMainNoiseSlotCm.reader_read] using slotHit
  obtain ⟨slotCoins, hSpS, _, _, hSlotExec⟩ :=
    retimedMain_slot_exec_literal hQcall hRcall hBcall hFit1 hSlotRun
  have hRecY : OutcomeR q.N (Strong n) (.row leaf) y := stage1_outcomeR_row_of_accepted q.N leaf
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
  obtain ⟨_, hAddrPool⟩ : ∃ wAP, AddressPoolCm.block.Exec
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
  have hFirstPhase := addressLink.drawRun hAddrPool (m := wideStore)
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
    (m := FreshSetupEntryCm.bank publicDone wideStore mid (Compact.bin 1))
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
  exact ⟨usedBits, probeBits, book, probeTail, _, hSplitBits, rfl, hProbeRead, hCovBoth, hFull⟩

private theorem addressPool_stop_room {N n : ℕ} (u : T) (count : ℕ) (o : Outcome N (ℕ × ℕ)) :
    ∀ i : FreshAuxPoolCm.Slot,
      (AddressPoolCm.bank (fun _ => []) (AddressPoolCm.prepared n u o).1 count [] i).length ≤
        width (AddressPoolCm.prepared n u o).1 + count + 1 := by
  intro i
  rcases i with (p | (_ | b))
  · simp [AddressPoolCm.bank]
  · simp [AddressPoolCm.bank, Arena.tally]; omega
  · cases b
    · simp only [AddressPoolCm.bank, TreeIO.tape_len]; omega
    · simp [AddressPoolCm.bank]

theorem liveSharedPool_idle_room {N n Q r : ℕ} (u : T) (replies : List T) :
    ∀ i : FreshAuxPoolCm.Slot,
      (LiveSharedPoolCm.idle (SharedSlotTapeCm.header N n Q r u) 0
          (LiveSharedPoolCm.archiveRows replies []) i).length ≤
        width (ScanReader.buffer (SharedSlotTapeCm.header N n Q r u) []) +
        (LiveSharedPoolCm.archiveRows replies []).length + 1 := by
  intro i
  rcases i with (p | (_ | b))
  · cases p <;> simp [LiveSharedPoolCm.idle, LiveSharedPoolCm.stored]
  · simp [LiveSharedPoolCm.idle, LiveSharedPoolCm.stored, Arena.tally]
  · cases b
    · simp only [LiveSharedPoolCm.idle, LiveSharedPoolCm.stored, TreeIO.tape_len]; omega
    · simp only [LiveSharedPoolCm.idle, LiveSharedPoolCm.stored]; omega

/-- Single grouped-draw receipt whose `rows` are literally `rec.outcomes.map literalOutcomeTree`. -/
theorem grouped_one_receipt_literal {N M n count : ℕ} [NeZero N] {built : T}
    (hBuilt : BitYBaseCalls.Coefficients N n built) (hM : M ≤ N)
    {bits tail : List Bool}
    {g : Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients)}
    (hRead : (GroupedAuxFairCm.group N M n count).read bits = some (g, tail)) :
    let u := T.pair (.lam BitYBaseCalls.initBody) (FreshSeedMountCm.config n built)
    let hHdr := tape (ScanReader.buffer (FreshAddressTapeCm.header N M) [])
    let cfg := tape (AddressPoolCm.seed N n u)
    ∃ rec : NarrowGroupedStripChronologyCm.Receipt N M n count hHdr cfg,
      rec.outcomes = groupOutcomes N n g ∧
      rec.rows = (groupOutcomes N n g).map literalOutcomeTree ∧
      bits = rec.coins ++ tail ∧
      rec.rows.length ≤ count := by
  intro u hHdr cfg
  cases g with
  | none =>
    rw [GroupedAuxFairCm.group, Reader.execute_bind] at hRead
    cases hAddr : (FreshAddressTapeCm.reader N M).read bits with
    | none => simp [hAddr] at hRead
    | some pair =>
      obtain ⟨o, rest⟩ := pair
      rw [hAddr] at hRead
      have hNoRow : (AddressPoolCm.prepared n u o).2 = false ∧ rest = tail := by
        cases o with
        | failed =>
          simp only [Reader.read, Option.some.injEq, Prod.mk.injEq, true_and] at hRead
          exact ⟨rfl, hRead⟩
        | factor d safe =>
          simp only [Reader.read, Option.some.injEq, Prod.mk.injEq, true_and] at hRead
          exact ⟨rfl, hRead⟩
        | row a =>
          simp only [Reader.execute_bind] at hRead
          cases hP : (FreshAuxPaidPoolCm.pool (GroupedAuxFairCm.words N n) count).read rest with
          | none => simp [hP] at hRead
          | some p2 => rw [hP] at hRead; simp [Reader.read] at hRead
      obtain ⟨hFalse, rfl⟩ := hNoRow
      obtain ⟨used, hSplit, _, hStop⟩ := AddressPoolCm.stop_exec n count u hAddr hFalse
      rw [← GroupedAuxPoolCm.addressed] at hStop
      let out := AddressPoolCm.bank (fun _ => []) (AddressPoolCm.prepared n u o).1 count []
      let room := width (AddressPoolCm.prepared n u o).1 + count + 1
      let receipt : NarrowGroupedStripChronologyCm.Receipt N M n count hHdr cfg :=
        ⟨[], [], .empty rfl, .nil, out, used, _, hStop, rfl, room, addressPool_stop_room u count o⟩
      exact ⟨receipt, rfl, rfl, hSplit, Nat.zero_le _⟩
  | some p =>
    obtain ⟨⟨Q, r⟩, xs⟩ := p
    obtain ⟨rest, hAddr, hDraws⟩ := GroupedAuxReachedLawCm.raw_row hRead
    have hQR := WideSetupArchiveWidthRateCm.accepted_addresses hM hAddr
    have hPool := GroupedAuxReachedLawCm.pool Q r count hDraws
    obtain ⟨_, middle, base, hQcall, hRcall, hBcall⟩ := FreshSeedMountCm.callbacks hBuilt Q r
    have hFit0 := WideSetupReplyBoundCm.replyFits hQcall hRcall hBcall
    have hRoomMono := NarrowGroupedArchiveRateCm.room_mono (n := n) hQR.1 hQR.2
    have hFit : SharedSlotTapeCm.ReplyFits N n Q r 1 (BitYBaseCalls.initCost N n Q r)
        (BitYBaseCalls.fee N n Q r + 60) u (NarrowGroupedArchiveRateCm.physicalRoom N n) :=
      fun w hw actual ran => (hFit0 w hw actual ran).trans hRoomMono
    obtain ⟨addrCoins, hSpA, _, hMounted⟩ := AddressPoolCm.mounted_address n count u hAddr
    obtain ⟨poolCoins, hSpP, hRel, _, hFieldRun⟩ :=
      pool_exec_literal hQcall hRcall hBcall hFit [] hPool
    let outs := xs.map (SharedRootDrawCm.result (N := N) (baseForm N n) Q r)
    let replies := outs.map literalOutcomeTree
    have hExec : AddressPoolCm.block.Exec
        (GroupedAuxPoolCm.activated hHdr cfg count)
        (LiveSharedPoolCm.idle (SharedSlotTapeCm.header N n Q r u) 0
          (LiveSharedPoolCm.archiveRows replies []))
        (addrCoins ++ poolCoins)
        (FreshAddressTapeCm.price N M + 1 +
          AddressPoolCm.preparePrice (FreshAddressTapeCm.answer (Outcome.row (Q, r) : Outcome N (ℕ × ℕ)))
            (AddressPoolCm.seed N n u) (ScanReader.buffer (SharedSlotTapeCm.header N n Q r u) []) true addrCoins + 1 +
          (3 + 1 + LiveSharedPoolCm.price N n Q r 1 (BitYBaseCalls.initCost N n Q r)
            (BitYBaseCalls.fee N n Q r + 60) (NarrowGroupedArchiveRateCm.physicalRoom N n) count u + 2)) := by
      let mid := AddressPoolCm.bank (Pair.setup [] [] [] (Compact.bin 1))
        (ScanReader.buffer (SharedSlotTapeCm.header N n Q r u) []) count []
      let blank := LiveSharedPoolCm.idle (SharedSlotTapeCm.header N n Q r u) count []
      have wipe := Block.clear_exec (.inl .second : LiveSharedPoolCm.Tape) (m := mid) (s := blank)
        (a := Compact.bin 1) rfl rfl (by
          rintro (port | (_ | b)) other
          · cases port <;> first | rfl | exact (other rfl).elim
          · rfl
          · cases b <;> rfl)
      have ahead := wipe.draw.seq hFieldRun
      rw [List.nil_append] at ahead
      have next := Draw.Block.choose_yes (D := stop) (cond := flag) rfl ahead
      rw [GroupedAuxPoolCm.addressed]
      exact hMounted.seq next
    have hSplit : bits = (addrCoins ++ poolCoins) ++ tail := by
      rw [hSpA, hSpP, List.append_assoc]
    have hLenEq : replies.length = count :=
      hRel.length_eq.symm.trans (SharedRootDrawCm.pool_consumed hPool).2
    let out := LiveSharedPoolCm.idle (SharedSlotTapeCm.header N n Q r u) 0
      (LiveSharedPoolCm.archiveRows replies [])
    let room := width (ScanReader.buffer (SharedSlotTapeCm.header N n Q r u) []) +
      (LiveSharedPoolCm.archiveRows replies []).length + 1
    let receipt : NarrowGroupedStripChronologyCm.Receipt N M n count hHdr cfg :=
      ⟨outs, replies, .live hRead, hRel, out, addrCoins ++ poolCoins, _, hExec, rfl, room,
        liveSharedPool_idle_room u replies⟩
    exact ⟨receipt, rfl, rfl, hSplit, hLenEq.le⟩

theorem grouped_pool_receipts_literal {N M n count grps : ℕ} [NeZero N] {built : T}
    (hBuilt : BitYBaseCalls.Coefficients N n built) (hM : M ≤ N)
    {bits tail : List Bool}
    {gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))}
    (hPool : (FreshAuxPaidPoolCm.pool (GroupedAuxFairCm.group N M n count) grps).read bits =
      some (gs, tail)) :
    let u := T.pair (.lam BitYBaseCalls.initBody) (FreshSeedMountCm.config n built)
    let hHdr := tape (ScanReader.buffer (FreshAddressTapeCm.header N M) [])
    let cfg := tape (AddressPoolCm.seed N n u)
    ∃ xs : List (NarrowGroupedStripChronologyCm.Receipt N M n count hHdr cfg),
      xs.length = grps ∧
      xs.flatMap NarrowGroupedStripChronologyCm.Receipt.outcomes =
        gs.flatMap (groupOutcomes N n) ∧
      xs.flatMap NarrowGroupedStripChronologyCm.Receipt.rows =
        (gs.flatMap (groupOutcomes N n)).map literalOutcomeTree ∧
      bits = xs.flatMap NarrowGroupedStripChronologyCm.Receipt.coins ++ tail ∧
      (xs.flatMap NarrowGroupedStripChronologyCm.Receipt.rows).length ≤ grps * count := by
  intro u hHdr cfg
  induction grps generalizing bits gs with
  | zero =>
    have hEq : ([], bits) = (gs, tail) := Option.some.inj hPool
    cases hEq
    exact ⟨[], rfl, rfl, rfl, rfl, Nat.zero_le _⟩
  | succ k ih =>
    rw [FreshAuxPaidPoolCm.pool, Reader.execute_bind] at hPool
    cases h1 : (GroupedAuxFairCm.group N M n count).read bits with
    | none => simp [h1] at hPool
    | some p1 =>
      obtain ⟨g0, mid⟩ := p1
      rw [h1] at hPool
      simp only [Reader.execute_bind] at hPool
      cases h2 : (FreshAuxPaidPoolCm.pool (GroupedAuxFairCm.group N M n count) k).read mid with
      | none => simp [h2] at hPool
      | some p2 =>
        obtain ⟨gs', rem⟩ := p2
        rw [h2] at hPool
        simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hPool
        obtain ⟨rfl, rfl⟩ := hPool
        obtain ⟨rec0, hOut0, hRows0, hSp0, hLen0⟩ := grouped_one_receipt_literal hBuilt hM h1
        obtain ⟨xs', hL', hOut', hRows', hSp', hRL'⟩ := ih h2
        refine ⟨rec0 :: xs', by simp [hL'], ?_, ?_, ?_, ?_⟩
        · simp only [List.flatMap_cons, hOut0, hOut']
        · simp only [List.flatMap_cons, List.map_append, hRows0, hRows']
        · rw [List.flatMap_cons, List.append_assoc, ← hSp', ← hSp0]
        · simp only [List.flatMap_cons, List.length_append, Nat.succ_mul]
          omega

open private run from CofinalGroupedAuxCm in
/-- Pointwise literal `CofinalGroupedAuxCm.block.Exec` on `splitGroupedStart`. -/
theorem split_grouped_literal_exec
    (savedTree : T) (p : CofinalGroupedAuxCm.Plan) (N : ℕ) [NeZero N]
    (sameN : p.N = N) (j f : ℕ) (w : Stream)
    {decWork : ℕ}
    (hDec : (TreeIO.body CofinalAuxInputCm.program).Exec
      (state savedTree true) (state (CofinalAuxInputCm.output p) true) decWork)
    {m : ℕ}
    (outs : List (Outcome N (Accepted (CofinalGroupedAuxCm.n p))))
    (rows : List T)
    (P : FieldSlot m → Proposal N (CofinalGroupedAuxCm.n p))
    (ok : Correct)
    {L V B H' fieldWork : ℕ} (fieldCoins : List Bool)
    (hBig64 : 64 ≤ N.size)
    (hDeg2 : 2 * (CofinalGroupedAuxCm.n p + 2) ≤ N.size)
    (hTr :
      let n := CofinalGroupedAuxCm.n p
      let h := CofinalGroupedAuxCm.height p
      let grps := GroupedAuxNumeralsCm.groups N
      let cnt := CofinalGroupedAuxCm.fields p
      let header := tape (ScanReader.buffer (FreshAddressTapeCm.header N h) [])
      let seed := AddressPoolCm.seed N n (WideActualFreshSetupGeometryCm.closure N n h)
      let retained := FieldArchiveDecodeCm.archive (rows.map fun y => .pair y .nil)
      GroupedAuxPoolCm.Trace header (tape seed) cnt grps [] retained w fieldCoins fieldWork)
    (hVal : List.Forall₂ (OutcomeR N (Strong (CofinalGroupedAuxCm.n p))) outs rows)
    (hL1 : rows.length ≤ GroupedAuxNumeralsCm.groups N * CofinalGroupedAuxCm.fields p)
    (hNE : (AcceptedFieldArchiveCm.accepted outs).length = m + 1)
    (hTab : ∀ payload,
      RL (BitYSetup.PricedRow (CofinalGroupedAuxCm.n p)
          (BitYProbeCount.access (CofinalGroupedAuxCm.n p + 3) + 20))
        (AcceptedFieldArchiveCm.accepted outs) payload →
      Resident P (fun i => (P i).form) (fun _ => rfl)
        (fun i => numbers (P i) (LateUniformProbeFamily.width N)) (fun _ => rfl) ok
        (CofinalGroupedAuxCm.cutoff p)
        (SharedProbeTablesCm.degrees N (CofinalGroupedAuxCm.n p) payload)
        (SharedProbeTablesCm.proposals N (CofinalGroupedAuxCm.n p) payload)
        (SharedProbeTablesCm.coeffs N (CofinalGroupedAuxCm.n p) payload)
        (SharedProbeTablesCm.sizes N (CofinalGroupedAuxCm.n p) payload) L V)
    (hFe : ∀ i, BitYProbeCount.fieldPrice N (CofinalGroupedAuxCm.n p) (CofinalGroupedAuxCm.cutoff p)
      (P i).form (numbers (P i) (LateUniformProbeFamily.width N)) 220 V ≤ B)
    (hSrc : ∀ i, BitProbePaidCursor.fieldCap (CofinalGroupedAuxCm.cutoff p) N (P i).form
      (numbers (P i) (LateUniformProbeFamily.width N)) ≤ H')
    (hCo : ∀ i t, ((P i).form t).natAbs ≤ N)
    (hEn : Wave3GCompactProbeMount.cap N m L B H' ≤ FixedCompactProbeBudgetCm.fuel N) :
    let word := BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel N)
      (Fair.drop fieldCoins.length w)
    ∃ (out : Store CofinalGroupedAuxCm.Carrier Cell)
      (s : Store GroupedAuxProbeMountCm.Tape Cell) (fee : ℕ),
      CofinalGroupedAuxCm.block.Exec (splitGroupedStart savedTree p j f) out
        (fieldCoins ++ word) fee ∧
      out (.inl (.inl (.inl (.inl .saved)))) = tape savedTree ∧
      out (.inl (.inl (.inl (.inl .bands)))) = tape (CofinalAuxInputCm.output p).left ∧
      out (.inl (FreshAuxAfterMainCm.auxPublic .x)) = Compact.bin N ∧
      out (.inl (FreshAuxAfterMainCm.auxPublic .j)) = Compact.bin j ∧
      out (.inl (FreshAuxAfterMainCm.auxPublic .f)) = Compact.bin f ∧
      (∀ i, out (CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort i)) = s i) ∧
      s (GroupedAuxProbeMountCm.basePort (.inr none)) =
        FieldArchiveDecodeCm.archive (rows.map fun y => .pair y .nil) := by
  intro word
  let n := CofinalGroupedAuxCm.n p
  let h := CofinalGroupedAuxCm.height p
  let A := CofinalGroupedAuxCm.cutoff p
  let cnt := CofinalGroupedAuxCm.fields p
  let grps := GroupedAuxNumeralsCm.groups N
  let fuel := FixedCompactProbeBudgetCm.fuel N
  let built := WideLiteralFreshSeedCm.actual N n h
  let u := WideActualFreshSetupGeometryCm.closure N n h
  let header := tape (ScanReader.buffer (FreshAddressTapeCm.header N h) [])
  let seed := AddressPoolCm.seed N n u
  let retained := FieldArchiveDecodeCm.archive (rows.map fun y => .pair y .nil)
  let suffix := Fair.drop fieldCoins.length w
  obtain ⟨_, _, _, hProbeCov, hCompactExec⟩ :=
    Wave3GConcreteAuxWideSetupBoundsCm.wide_fixed_probe_archive_bounded
      P (fun i => (P i).form) (fun _ => rfl)
      (fun i => numbers (P i) (LateUniformProbeFamily.width N)) (fun _ => rfl) ok A
      suffix [.bit true] hVal hL1 hNE hTab hFe hSrc hBig64 hDeg2 hCo fuel hEn
  have hProbeExec := WideProbeSavedRowCm.probe header retained (ProbeBookEntryCm.inputPrefix N n A)
    [.bit true] seed fuel hCompactExec
  have hRetNonempty : retained ≠ [] := by
    have hne : rows ≠ [] := by
      intro hnil
      have h1 := hVal.length_eq
      rw [hnil, List.length_nil] at h1
      have h2 : outs = [] := List.eq_nil_of_length_eq_zero h1
      rw [h2] at hNE
      simp [AcceptedFieldArchiveCm.accepted] at hNE
    cases hrow : rows with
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
    (SetupFromGeometryCm.readyBank N n h grps A fuel built) rfl rfl rfl rfl hTr hRetNonempty
    hProbeExec hProbeCov
  obtain ⟨next', hGrpExec, _, _, hGrpX, hGrpJ, hGrpF, hBook⟩ :=
    groupedAuxSetupFromGeometry_opened_compact
      N j f n h grps cnt A fuel w hAuxExec hAuxCov
  have hPre := splitGroupedPrepare_exec savedTree p j f hDec
  let ready := splitGroupedPrepared savedTree p j f
  let final := overlay run ready next'
  have hConn : ∀ i, GroupedAuxSetupFromGeometryCm.initial N j f n h grps cnt A fuel i =
      ready (CofinalGroupedAuxCm.openPort i) := by
    have hc : ∀ i, GroupedAuxSetupFromGeometryCm.initial p.N j f (CofinalGroupedAuxCm.n p)
        (CofinalGroupedAuxCm.height p) (GroupedAuxNumeralsCm.groups p.N)
        (CofinalGroupedAuxCm.fields p) (CofinalGroupedAuxCm.cutoff p)
        (CofinalGroupedAuxCm.fuel p) i =
        splitGroupedPrepared savedTree p j f (CofinalGroupedAuxCm.openPort i) := by
      rintro (((c | (s | (_ | b))) | mid') | (_ | u'))
      · cases c <;> rfl
      · rfl
      · rfl
      · cases b <;> rfl
      · cases mid' <;> rfl
      · rfl
      · cases u'; rfl
    simpa only [sameN, n, h, A, cnt, grps, fuel, CofinalGroupedAuxCm.fuel, CofinalFreshAuxCm.fuel,
      ExactAuxProbeInputCm.fuel] using hc
  have hMounted := drawSub run CofinalGroupedAuxCm.openPort (fun _ => rfl) hGrpExec hConn
  have hWhole := hPre.draw.seq hMounted
  rw [List.nil_append] at hWhole
  have hOffSaved : run.fromSlot (.inl (.inl (.inl (.inl .saved)))) = none := by
    apply injection_off
    rintro (((c | (s | (_ | b))) | mid') | (_ | u')) same
    · cases c <;> cases same
    · cases same
    · cases same
    · cases b <;> cases same
    · cases mid' <;> cases same
    · cases same
    · cases same
  have hOffBands : run.fromSlot (.inl (.inl (.inl (.inl .bands)))) = none := by
    apply injection_off
    rintro (((c | (s | (_ | b))) | mid') | (_ | u')) same
    · cases c <;> cases same
    · cases same
    · cases same
    · cases b <;> cases same
    · cases mid' <;> cases same
    · cases same
    · cases same
  refine ⟨final, _, _, hWhole,
    (overlay_off run ready next' hOffSaved).trans rfl,
    (overlay_off run ready next' hOffBands).trans rfl,
    (overlay_at run ready next' (i := .inl (.inl (.inl .x))) rfl).trans hGrpX,
    (overlay_at run ready next' (i := .inl (.inl (.inl .j))) rfl).trans hGrpJ,
    (overlay_at run ready next' (i := .inl (.inl (.inl .f))) rfl).trans hGrpF,
    fun i => (overlay_at run ready next' (i := GroupedAuxSetupFromGeometryCm.auxPort i) rfl).trans (hBook i),
    (hAuxPres (.inr none)).trans rfl⟩

end CanonicalLiteralExecutors

section WideLiteralExecutor

attribute [local irreducible] AddressPoolCm.layout CofinalSplitPrivateColumnPlanCm.literal
  WideEnumeratedCofinalPlanCm.plan WideLiteralFreshSeedCm.actual BitYBaseCalls.initBody
  Wave3GCompactProbeMount.encoded FreshAddressTapeCm.header SharedSlotTapeCm.header
  AddressPoolCm.seed LiveSharedPoolCm.price Wave3GExactAuxDegree.degree

open private setup from CofinalFreshAuxCm

/-- Pointwise literal `CofinalWideSetupCm.block.Exec` producing the exact literal `rowTree`
on the Wide archive port! -/
theorem wide_literal_exec
    (q : ProbePlanNumbersCm.Query) (N : ℕ) [NeZero N] (sameN : q.N = N)
    (j f : ℕ) (w : Stream)
    (leaf : Accepted (CofinalWideNumericCm.level q))
    (P : FieldSlot 0 → Proposal N (CofinalWideNumericCm.level q))
    (ok : Correct)
    {L V B H' fieldWork : ℕ} (fieldCoins : List Bool)
    (hBig64 : 64 ≤ N.size)
    (hDeg2 : 2 * (CofinalWideNumericCm.level q + 2) ≤ N.size)
    (hTr :
      let n := CofinalWideNumericCm.level q
      let h := CofinalWideNumericCm.height q
      let header := tape (ScanReader.buffer (FreshAddressTapeCm.header N h) [])
      let seed := AddressPoolCm.seed N n (WideActualFreshSetupGeometryCm.closure N n h)
      let raw := WideLiteralSetupArchiveCm.rowTree leaf.Q leaf.r leaf.coefficients leaf.field
      let retained := FieldArchiveDecodeCm.archive ([raw].map fun y => .pair y .nil)
      FreshAuxPoolCm.Trace header (tape seed) 1 [] retained w fieldCoins fieldWork)
    (hTab : ∀ payload,
      RL (BitYSetup.PricedRow (CofinalWideNumericCm.level q)
          (BitYProbeCount.access (CofinalWideNumericCm.level q + 3) + 20))
        [leaf] payload →
      Resident P (fun i => (P i).form) (fun _ => rfl)
        (fun i => numbers (P i) (LateUniformProbeFamily.width N)) (fun _ => rfl) ok
        (CofinalWideNumericCm.probeWidth q)
        (SharedProbeTablesCm.degrees N (CofinalWideNumericCm.level q) payload)
        (SharedProbeTablesCm.proposals N (CofinalWideNumericCm.level q) payload)
        (SharedProbeTablesCm.coeffs N (CofinalWideNumericCm.level q) payload)
        (SharedProbeTablesCm.sizes N (CofinalWideNumericCm.level q) payload) L V)
    (hFe : ∀ i, BitYProbeCount.fieldPrice N (CofinalWideNumericCm.level q)
      (CofinalWideNumericCm.probeWidth q) (P i).form
      (numbers (P i) (LateUniformProbeFamily.width N)) 220 V ≤ B)
    (hSrc : ∀ i, BitProbePaidCursor.fieldCap (CofinalWideNumericCm.probeWidth q) N
      (P i).form (numbers (P i) (LateUniformProbeFamily.width N)) ≤ H')
    (hCo : ∀ i t, ((P i).form t).natAbs ≤ N)
    (hEn : Wave3GCompactProbeMount.cap N 0 L B H' ≤ FixedCompactProbeBudgetCm.fuel N) :
    let raw := WideLiteralSetupArchiveCm.rowTree leaf.Q leaf.r leaf.coefficients leaf.field
    let word := BitZFair.readPrefix (FixedCompactProbeBudgetCm.fuel N)
      (Fair.drop fieldCoins.length w)
    ∃ (outWide : Store CofinalGroupedAndWideCm.Wide Cell)
      (s : Store FreshAuxProbeMountCm.Tape Cell) (fee : ℕ),
      CofinalWideSetupCm.block.Exec (CofinalWideSetupCm.initial q j f) outWide
        (fieldCoins ++ word) fee ∧
      outWide FreshAuxAfterMainCm.auxSaved = tape (ProbePlanNumbersCm.saved q) ∧
      outWide (FreshAuxAfterMainCm.auxPublic .x) = Compact.bin N ∧
      outWide (FreshAuxAfterMainCm.auxPublic .j) = Compact.bin j ∧
      outWide (FreshAuxAfterMainCm.auxPublic .f) = Compact.bin f ∧
      (∀ i, outWide (CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i)) = s i) ∧
      s (.inl (.inr none)) = FieldArchiveDecodeCm.archive ([raw].map fun y => .pair y .nil) := by
  intro raw word
  let n := CofinalWideNumericCm.level q
  let h := CofinalWideNumericCm.height q
  let A := CofinalWideNumericCm.probeWidth q
  let fuel := FixedCompactProbeBudgetCm.fuel N
  let built := WideLiteralFreshSeedCm.actual N n h
  let u := WideActualFreshSetupGeometryCm.closure N n h
  let header := tape (ScanReader.buffer (FreshAddressTapeCm.header N h) [])
  let seed := AddressPoolCm.seed N n u
  let retained := FieldArchiveDecodeCm.archive ([raw].map fun y => .pair y .nil)
  let suffix := Fair.drop fieldCoins.length w
  have hVal : List.Forall₂ (OutcomeR N (Strong n)) [.row leaf] [raw] :=
    List.Forall₂.cons (stage1_outcomeR_row_of_accepted N leaf) List.Forall₂.nil
  obtain ⟨_, _, _, hProbeCov, hCompactExec⟩ :=
    Wave3GConcreteAuxWideSetupBoundsCm.wide_fixed_probe_archive_bounded
      P (fun i => (P i).form) (fun _ => rfl)
      (fun i => numbers (P i) (LateUniformProbeFamily.width N)) (fun _ => rfl) ok A
      suffix [.bit true] hVal le_rfl (by simp [AcceptedFieldArchiveCm.accepted])
      hTab hFe hSrc hBig64 hDeg2 hCo fuel hEn
  have hProbeExec := WideProbeSavedRowCm.probe header retained (ProbeBookEntryCm.inputPrefix N n A)
    [.bit true] seed fuel hCompactExec
  have hRetNonempty : retained ≠ [] := by
    intro hemp
    have hl := congrArg List.length hemp
    simp only [retained, List.map_cons, List.map_nil, FieldArchiveDecodeCm.archive,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, TreeIO.tape_len,
      TreeIO.pair_width, TreeIO.nil_width, List.length_nil] at hl
    omega
  rw [← WideProbeSavedRowCm.fieldState header (ProbeBookEntryCm.inputPrefix N n A) [.bit true]
    retained seed fuel] at hProbeExec
  obtain ⟨hAuxExec, hAuxCov, hAuxPres⟩ := FreshAuxProbeMountCm.continued
    (SetupFromGeometryCm.readyBank N n h 1 A fuel built) rfl rfl rfl rfl hTr hRetNonempty
    hProbeExec hProbeCov
  obtain ⟨next, hFreshExec, hFreshCov, _, hBook⟩ :=
    WideCanonicalFreshOpenCm.opened N j f n h A fuel w hAuxExec hAuxCov
  have hPre := Wave3GConcreteAuxWideSetupBoundsCm.widePrepare_exec q j f
  let ready := CofinalWideSetupCm.ready q j f
  let final := overlay setup ready next
  have hConn : ∀ i, FreshAuxSetupFromGeometryCm.initial N j f n h 1 A fuel i =
      ready (CofinalFreshAuxCm.port i) := by
    have hc := CofinalWideSetupCm.connected q j f
    simpa only [sameN, n, h, A, fuel, CofinalWideNumericCm.fuel] using hc
  have hMounted := drawSub setup CofinalFreshAuxCm.port (fun _ => rfl) hFreshExec hConn
  have hWhole := hPre.draw.seq hMounted
  rw [List.nil_append] at hWhole
  have hOff : setup.fromSlot FreshAuxAfterMainCm.auxSaved = none := by
    apply injection_off
    rintro (((c | (t | (_ | b))) | mid) | extra) same
    · cases c <;> cases same
    · cases same
    · cases same
    · cases b <;> cases same
    · cases mid <;> cases same
    · cases same
  have hWholeCov : Draw.Covers w 0 (fieldCoins ++ word) := hFreshCov
  cases sameN
  have hCompactW := cofinal_wide_compact_eq q j f hWhole hWholeCov hAuxExec hAuxCov
  refine ⟨final, _, _, hWhole,
    (overlay_off setup ready next hOff).trans rfl,
    hCompactW.1, hCompactW.2.1, hCompactW.2.2,
    fun i => (overlay_at setup ready next (i := FreshAuxSetupFromGeometryCm.auxPort i) rfl).trans (hBook i),
    (hAuxPres (.inr none)).trans rfl⟩

end WideLiteralExecutor

/-! ## Section 4. Direct Pointwise `aKey.key = literalMainKey` from `st1` -/

section LiteralMainKeyProof

open private pairLink from CompactSourcePlanCm

/-- Given any `st1 : Stage1BridgeData ...` together with
`st1.qSplit = splitQuery ...` and `(CofinalAuxInputCm.output st1.pStock).left = ...`,
executing `CofinalMainResidentFeedCm.block` on `overlay link (mainStart start) (st1.outPreludeOf hA)`
and applying `block_exec_unique` against `(st1.hExecH hA).2.2.2.2.1` pins
`st1.aKey.key = literalMainKey ...` unconditionally! -/
theorem st1_aKey_eq_literalMainKey
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool)
    (setupOut : letI : NeZero (u * v) := ⟨pos.ne'⟩; SetupOpened rh grh column x hA afterA)
    {wFirst wGrouped wPrelude wFeed : ℕ}
    (st1 : Stage1BridgeData rh grh column privateRates margin k odd pos s x hA afterA setupOut
      wFirst wGrouped wPrelude wFeed)
    (headBand : ScaleBandJobCm.Spec) (restBands : List ScaleBandJobCm.Spec)
    (hDesc : column.descending = headBand :: restBands)
    (hQSplitEq : st1.qSplit = splitQuery column privateRates margin (u * v) pos)
    (hPStockLeftEq : (CofinalAuxInputCm.output st1.pStock).left =
      (CofinalAuxInputCm.output (stockAuxPlan column margin (u * v) pos)).left) :
    letI : NeZero (u * v) := ⟨pos.ne'⟩
    st1.aKey.key =
      literalMainKey column privateRates margin k (u * v) pos
        setupOut.main.leafMain setupOut.main.PMain setupOut.main.bookMain := by
  letI : NeZero (u * v) := ⟨pos.ne'⟩
  let N := u * v
  let n := nMain N
  let M := MMain N
  let q := splitQuery column privateRates margin N pos
  let p := stockAuxPlan column margin N pos
  let start := source privateRates k pos
  let outPrelude := st1.outPreludeOf hA
  let m0 := overlay link (mainStart start) outPrelude
  have hm0Eq : m0 = CofinalMainResidentStageCm.residentBank outPrelude [] [] [] [] [] :=
    beforeMain_eq_residentBank start outPrelude
  have hExA := st1.hExecH hA
  -- 1. Extract `leafMain.Q = QMain` and `leafMain.r = rMain` + coefficient/field bit bounds
  have hPool1 : RetimedMainNoisePoolCm.poolRun (N := N)
      (RetimedMainExactSetupCm.sigma N (B column)) (baseForm N n)
      setupOut.main.QMain setupOut.main.rMain 1 setupOut.main.midMain =
      some ([.row setupOut.main.leafMain], setupOut.main.afterMainPool) := by
    unfold RetimedMainNoisePoolCm.poolRun
    have hS := setupOut.main.hMainSlot
    rw [RetimedMainNoiseSlotCm.reader_read] at hS
    rw [hS]; rfl
  obtain ⟨hLeafQ, hLeafR, _⟩ :=
    RetimedMainNoisePoolCm.pool_rows hPool1 setupOut.main.leafMain List.mem_cons_self
  let σ := RetimedMainExactSetupCm.sigma N (B column)
  let Bcap := max N.size (allBits N n setupOut.main.QMain setupOut.main.rMain σ)
  let Kcap := max (BitYBaseCalls.fee N n setupOut.main.QMain setupOut.main.rMain + 60)
    (BitYProbeCount.access (n + 3) + 20)
  have hCB : ∀ i, (BitYSetup.Field.Guard.read setupOut.main.leafMain.coefficients i).natAbs.size ≤ Bcap := by
    intro i
    have hSlotRun : RetimedMainNoiseSlotCm.slotRun (N := N) σ (baseForm N n)
        setupOut.main.QMain setupOut.main.rMain setupOut.main.midMain =
        some (.row setupOut.main.leafMain, setupOut.main.afterMainPool) := by
      simpa only [RetimedMainNoiseSlotCm.reader_read] using setupOut.main.hMainSlot
    obtain ⟨xs, hVec, hFin⟩ := RetimedMainNoiseSlotCm.slot_reached hSlotRun
    have hXsEq : setupOut.main.leafMain.coefficients = xs := by
      rw [SharedRootDrawCm.result, ← BitNumericalFieldSetup.finish_eq] at hFin
      dsimp only [BitNumericalFieldSetup.finish] at hFin
      cases hG : BitNumericalFieldSetup.run (N := N) setupOut.main.QMain setupOut.main.rMain
          (baseForm N n setupOut.main.QMain setupOut.main.rMain) xs with
      | failed => rw [hG] at hFin; cases hFin
      | factor _ _ => rw [hG] at hFin; cases hFin
      | row F =>
        rw [hG] at hFin
        have hEqLf : setupOut.main.leafMain = ⟨setupOut.main.QMain, setupOut.main.rMain, xs, F⟩ :=
          Outcome.row.inj hFin
        rw [hEqLf]
    rw [hXsEq]
    obtain ⟨_, _, hLim⟩ := BitYGaussian.vector_out hVec
    exact ((hLim i).trans (Nat.le_add_left _ _)).trans (le_max_right _ _)
  have hFB : ∀ i, (setupOut.main.leafMain.field i).natAbs.size ≤ Bcap := by
    intro i
    have hC := setupOut.main.hPMainCoeff none i
    rw [setupOut.main.hPMainForm none] at hC
    exact (Nat.size_le_size hC).trans (le_max_left _ _)
  -- 2. Run `MainSettledReadCm.block` + `MainSettledSettingCm.block` on `st`
  let options := MainSettledSettingCm.options k .nil
  let st := CofinalMainResidentReadCm.core
    (CofinalMainResidentStageCm.residentBank outPrelude [] [] [] (tape options) [])
  let seed := WideActualFreshSetupGeometryCm.closure N n M
  have hStArch : st CompactSourcePlanCm.archivePort =
      FieldArchiveDecodeCm.archive (st1.rowsMain.map fun y => .pair y .nil) :=
    (st1.hPhasePortH hA (.inr none)).trans st1.hMainArch
  have hStHdr : st CompactSourcePlanCm.headerPort =
      tape (RetimedMainNoiseResidentCm.header σ N n setupOut.main.QMain setupOut.main.rMain seed) :=
    (st1.hPhasePortH hA (.inl (.inr (some false)))).trans st1.hMainHdr
  have hStBook : st CompactSourcePlanCm.bookPort =
      tape (MainSettledProbeCountCm.raw setupOut.main.PMain setupOut.main.bookMain) :=
    (st1.hPhasePortH hA (.inl (.inl .x))).trans (st1.hMainScanTape .x)
  obtain ⟨firstRow, hExactRow, hReadExec⟩ :=
    RetimedMainNoiseResidentCm.read_run setupOut.main.PMain setupOut.main.bookMain σ st options seed
      st1.hTypedMain le_rfl st1.hAccMain hStArch hStHdr hStBook
  let hBuilt := (WideLiteralFreshSeedCm.build N n M).1
  let cb := FreshSeedMountCm.callbacks hBuilt setupOut.main.leafMain.Q setupOut.main.leafMain.r
  let middle := cb.2.choose
  let base := cb.2.choose_spec.choose
  have hQcall : Call seed (num setupOut.main.leafMain.Q) middle 1 := cb.2.choose_spec.choose_spec.1
  have hRcall : Call middle (num setupOut.main.leafMain.r) base
      (BitYBaseCalls.initCost N n setupOut.main.leafMain.Q setupOut.main.leafMain.r) :=
    cb.2.choose_spec.choose_spec.2.1
  have hBcall : ∀ i, Call base (num i.val)
      (integer (baseForm N n setupOut.main.leafMain.Q setupOut.main.leafMain.r i)) Kcap := by
    intro i
    have h0 := cb.2.choose_spec.choose_spec.2.2 i
    refine h0.mono ?_
    rw [hLeafQ, hLeafR]
    exact le_max_left _ _
  let probes := MainSettledProbeCountCm.countPacket
    (MainSettledProbeCountCm.raw setupOut.main.PMain setupOut.main.bookMain)
    (MainSettledProbeCountCm.count setupOut.main.PMain)
  let cg := Link1AcceptedClosure.production_character_grh grh
  let a : Setting k q.N := MainSettledSettingCm.setting rh cg
    (MainSettledSettingCm.source N setupOut.main.leafMain base Kcap Bcap hBcall hCB)
    (MainSettledSettingCm.discriminant N setupOut.main.leafMain) .nil probes
  have hSetCall := MainSettledSettingCm.counted (k := k) rh cg .nil probes hExactRow
    hQcall hRcall hBcall hCB hFB (le_max_right _ _)
  have hReadPkt := pairLink.subrun (TreeIO.one hSetCall)
    (m := CompactSourcePlanCm.bank st
      (tape (MainSettledSettingCm.readerInput N n k seed firstRow probes .nil)) [] [] [.bit true])
    (s := CompactSourcePlanCm.bank st (tape a.key) [] [] [.bit true])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  have hOpened := hReadExec.seq hReadPkt
  -- 3. Run `CofinalMainResidentStageCm.reached` + `Wave3GConcreteMainSetupBoundsCm.resident_feed_exec`
  let restPlanMain : T := .pair .nil
    (WideEnumeratedContextPlanCm.table (WideEnumeratedCofinalPlanCm.rates column margin)).tree
  have hMainRates : q.tail.right.left =
      .pair (num column.base.numerator) (.pair (num column.base.denominator) restPlanMain) :=
    splitQuery_mainRates column privateRates margin N pos
  have hSavedPlan : outPrelude CofinalMainSignedMountCm.savedPlanPort = tape (ProbePlanNumbersCm.saved q) :=
    hExA.2.2.2.2.2.1.trans (congrArg (fun q' => tape (ProbePlanNumbersCm.saved q')) hQSplitEq)
  have hStage := CofinalMainResidentStageCm.reached outPrelude [] q
    column.base.numerator column.base.denominator column.base.positive column.baseBound
    restPlanMain .nil probes a rfl hMainRates hSavedPlan p.numeric headBand restBands _ hOpened
  let keyCanon := CofinalMainCorrectedKeyCm.installed q
    column.base.numerator column.base.denominator column.base.positive column.baseBound a probes
  let jobsTree := ExactAuxJobListCm.output p.numeric p.bands
  have hBandsEq : p.bands = headBand :: restBands := hDesc
  have hInitEq : CofinalMainOptionsCm.output (CofinalMainResidentFeedCm.readyWith m0 (tape jobsTree)) k =
      CofinalMainResidentStageCm.bank
        (CofinalMainResidentStageCm.residentBank outPrelude [] [] [] (tape options) [])
        (ExactAuxJobListCm.output p.numeric (headBand :: restBands)) := by
    funext pt
    rw [hm0Eq]
    rcases pt with (pt | u')
    · by_cases hres : (.inl pt : CofinalMainResidentFeedCm.Tape) = CofinalMainOptionsCm.result
      · rw [CofinalMainOptionsCm.output, hres, Function.update_self]
        have hpt : pt = .inr (.inr .first) := Sum.inl.inj hres
        subst pt; rfl
      · rw [CofinalMainOptionsCm.output, Function.update_of_ne hres]
        rcases pt with (p1 | (p2 | p3))
        · rfl
        · cases p2 <;> rfl
        · cases p3 with
          | first => exact (hres rfl).elim
          | _ => rfl
    · cases u'
      rw [CofinalMainOptionsCm.output, Function.update_of_ne (by nofun)]
      change tape (ExactAuxJobListCm.output p.numeric p.bands) =
        tape (ExactAuxJobListCm.output p.numeric (headBand :: restBands))
      rw [hBandsEq]
  have hFinalEq :
      CofinalMainResidentStageCm.bank
        (CofinalMainSignedContextCm.start outPrelude keyCanon.key
          (ExactAuxJobCodecCm.job p.numeric headBand).lower
          (ExactAuxJobCodecCm.job p.numeric headBand).upper [])
        (ExactAuxJobListCm.output p.numeric (headBand :: restBands)) =
      CofinalMainResidentFeedCm.readyWith
        (CofinalMainSignedContextCm.start outPrelude keyCanon.key
          (ExactAuxJobCodecCm.job p.numeric headBand).lower
          (ExactAuxJobCodecCm.job p.numeric headBand).upper [])
        (tape jobsTree) := by
    funext pt
    rcases pt with (_ | u')
    · rfl
    · cases u'
      change tape (ExactAuxJobListCm.output p.numeric (headBand :: restBands)) =
        tape (ExactAuxJobListCm.output p.numeric p.bands)
      rw [hBandsEq]
  obtain ⟨_, hStageExec⟩ : ∃ wStage, CofinalMainResidentStageCm.block.Exec
      (CofinalMainOptionsCm.output (CofinalMainResidentFeedCm.readyWith m0 (tape jobsTree)) k)
      (CofinalMainResidentFeedCm.readyWith
        (CofinalMainSignedContextCm.start outPrelude keyCanon.key
          (ExactAuxJobCodecCm.job p.numeric headBand).lower
          (ExactAuxJobCodecCm.job p.numeric headBand).upper [])
        (tape jobsTree)) wStage :=
    ⟨_, by rw [hInitEq, ← hFinalEq]; exact hStage.1⟩
  have hSrcBands : m0 CofinalMainResidentFeedCm.bands = tape (CofinalAuxInputCm.output p).left := by
    rw [hm0Eq]
    exact hExA.2.2.2.2.2.2.1.trans (congrArg tape hPStockLeftEq)
  have hOrigX : CofinalMainResidentFeedCm.readyWith m0 [] (CofinalMainOptionsCm.word .x) =
      Compact.bin N := by
    rw [hm0Eq]
    exact hExA.2.2.2.2.2.2.2.2.2 .x (by decide)
  have hSchedJ : CofinalMainResidentFeedCm.readyWith m0 [] (CofinalMainOptionsCm.word .j) =
      Compact.bin (BitYBatch.pack k (ScheduledNativeClockCm.cutoff k N)) := by
    rw [hm0Eq]
    exact hExA.2.2.2.2.2.2.2.2.2 .j (by decide)
  have hFeedCanon := Wave3GConcreteMainSetupBoundsCm.resident_feed_exec m0
    (CofinalMainSignedContextCm.start outPrelude keyCanon.key
      (ExactAuxJobCodecCm.job p.numeric headBand).lower
      (ExactAuxJobCodecCm.job p.numeric headBand).upper [])
    p N k (ScheduledNativeClockCm.cutoff k N)
    hSrcBands (by rw [hm0Eq]; rfl) (by rw [hm0Eq]; rfl) (by rw [hm0Eq]; rfl)
    hOrigX hSchedJ hStageExec
  rw [CofinalMainResidentFeedCm.clearMainD_start] at hFeedCanon
  -- 4. Equate `st1.aKey.key` with `keyCanon.key = literalMainKey ...` via `block_exec_unique`!
  have hStoreEq := block_exec_unique CofinalMainResidentFeedCm.block hExA.2.2.2.2.1 hFeedCanon
  have hKeyTapeEq : tape st1.aKey.key = tape keyCanon.key :=
    congrFun hStoreEq CofinalMainSignedContextCm.keyPort
  exact (treeIO_tape_inj hKeyTapeEq).trans
    (installed_key_eq_of_base column privateRates margin k N pos
      setupOut.main.leafMain setupOut.main.PMain setupOut.main.bookMain rh cg base hBcall hCB)

end LiteralMainKeyProof

/-! ## Section 5. Master Literal Characterization Theorem (`st1_literal_rows_and_key`) -/

theorem tape_nonempty_lit (t : T) : tape t ≠ [] := by
  intro h
  have hl := (TreeIO.tape_len t).symm.trans (congrArg List.length h)
  rw [List.length_nil] at hl
  cases t with
  | nil => cases hl
  | pair a b => rw [TreeIO.pair_width] at hl; omega

theorem compact_bin_nonempty_lit {m : ℕ} (hm : 0 < m) : Compact.bin m ≠ [] := by
  intro h
  have hl := (Compact.bin_len m).symm.trans (congrArg List.length h)
  rw [List.length_nil, Nat.size_eq_zero] at hl
  omega

theorem covers_prefix_of_split {all pre suf : List Bool}
    (h : all = pre ++ suf) :
    Draw.Covers (streamOfList all) 0 pre := by
  have hEq : Draw.Covers (streamOfList all) 0 all =
      Draw.Covers (streamOfList all) 0 (pre ++ suf) :=
    congrArg (Draw.Covers (streamOfList all) 0) h
  exact covers_prefix_of_append (Eq.mp hEq (covers_streamOfList all))

theorem wide_fromSlot_bands_none_lit :
    wide.fromSlot (.inl (.inl (.inr (.inl (.inl (.inl .bands)))))) = none := by
  apply injection_off; rintro i h
  unfold CofinalGroupedAndWideCm.widePort at h
  cases hE : FreshAuxAfterMainCm.entryPort i <;> rw [hE] at h <;> cases h

theorem wide_fromSlot_grpAux_none_lit (i : GroupedAuxProbeMountCm.Tape) :
    wide.fromSlot (.inl (GroupedAuxAfterMainCm.entryPort
      (CofinalGroupedAuxCm.openPort (GroupedAuxSetupFromGeometryCm.auxPort i)))) = none := by
  apply injection_off; rintro j hEq
  unfold CofinalGroupedAndWideCm.widePort at hEq
  rcases i with (((a | b) | s) | u)
  · cases hEJ : FreshAuxAfterMainCm.entryPort j <;> rw [hEJ] at hEq <;> cases hEq
  · rcases b with (_ | (_ | _)) <;> cases hEJ : FreshAuxAfterMainCm.entryPort j <;> rw [hEJ] at hEq <;> cases hEq
  · cases hEJ : FreshAuxAfterMainCm.entryPort j <;> rw [hEJ] at hEq <;> cases hEq
  · cases u; cases hEJ : FreshAuxAfterMainCm.entryPort j <;> rw [hEJ] at hEq <;> cases hEq


end Wave3GConcreteGoldenStage1LiteralCm

#print axioms Wave3GConcreteGoldenStage1LiteralCm.literalMainBase
#print axioms Wave3GConcreteGoldenStage1LiteralCm.literalMainData
#print axioms Wave3GConcreteGoldenStage1LiteralCm.literalMainKey
#print axioms Wave3GConcreteGoldenStage1LiteralCm.literalOutcomeTree
#print axioms Wave3GConcreteGoldenStage1LiteralCm.answer_eq_literalOutcomeTree
#print axioms Wave3GConcreteGoldenStage1LiteralCm.outcomeR_literalOutcomeTree
#print axioms Wave3GConcreteGoldenStage1LiteralCm.archive_pair_nil_inj
#print axioms Wave3GConcreteGoldenStage1LiteralCm.projectedPayload_eq_of_typed_same_rows
#print axioms Wave3GConcreteGoldenStage1LiteralCm.projectedPayload_map_literalOutcomeTree
#print axioms Wave3GConcreteGoldenStage1LiteralCm.saved_query_inj
#print axioms Wave3GConcreteGoldenStage1LiteralCm.specs_inj
#print axioms Wave3GConcreteGoldenStage1LiteralCm.jobs_eq_of_aux_output_left_eq
#print axioms Wave3GConcreteGoldenStage1LiteralCm.retimedMain_slot_exec_literal
#print axioms Wave3GConcreteGoldenStage1LiteralCm.sharedSlot_slot_exec_literal
#print axioms Wave3GConcreteGoldenStage1LiteralCm.pool_exec_literal
#print axioms Wave3GConcreteGoldenStage1LiteralCm.retimed_main_literal_exec
#print axioms Wave3GConcreteGoldenStage1LiteralCm.grouped_one_receipt_literal
#print axioms Wave3GConcreteGoldenStage1LiteralCm.grouped_pool_receipts_literal
#print axioms Wave3GConcreteGoldenStage1LiteralCm.split_grouped_literal_exec
#print axioms Wave3GConcreteGoldenStage1LiteralCm.wide_literal_exec
#print axioms Wave3GConcreteGoldenStage1LiteralCm.st1_aKey_eq_literalMainKey
