/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenStages23Cm
public import Wave3GConcreteGoldenStage2InstCm
public import Wave3GConcreteGoldenStage3InstCm
public import Wave3GConcreteGoldenStage4InstCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm

@[expose] public section

/-! Concrete Stage-3 Execution Package (`Wave3GConcreteGoldenStage3ExecPackCm`):
1. Concrete `Stage34RawReaders` (matching `Wave3GConcreteGoldenWitnessCm.ConcreteStage34RawReaders`)
   with explicit chronological coin-layout readers after Stage 1 (`pfxWidePool`) and Stage 2
   (`Stage2PrepPost`), plus deterministic coin-slice read lemmas.
2. Concrete `PostStage2Stage3Inputs` constructor from Stage 1 (`outPrelude`, Wide/GroupedAux setup)
   + Stage 2 (`mPrep`, `Stage2PrepPost`), driving `stage3_exec_from_mPrep` and
   `stage3_postNarrow_mixed_exec` up to `CofinalWideFirstMixedCm.mixed.Exec mScan2 mMix wMix`.
3. Concrete `hAuxToCount` (`¬ concreteAuxBad → 32 * units (B privateRates) ≤ reference.count`)
   and non-short / no-miss guarantees via `stage3_concrete_quota_and_no_miss`.
4. Per-fibre `Stage23Executed` replay across all `t : Fibre startClass (endpointClasses startClass draws)`
   via `stage2_fibre_replay` + `stage3_exec_from_mPrep` + `stage3_fibre_invariance`. -/
noncomputable section
namespace Wave3GConcreteGoldenStage3ExecPackCm

open Filter Real BitTape BitXCode BitYBackend BitTape.Packing
open BitTape.Private.Entry (Setting)
open TreeIO (tape width)
open FairStoppedSuffix FairStoppedSuffix.Reader
open ExpandedRadixRecoveryCm (overlay)
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open RationalBandSpecsCm (value)
open KalaiCompositeRow (Classes classEquiv canonical)
open KalaiCompositeAmbient (endpointClasses)
open Wave3GCRTEndpointCertificate (Fibre)
open Wave3GPrivateTenCenteredVisit (raw)
open PrivateVirtualUniform (indicator)
open CofinalIdealWinningFloorCm (Seeded)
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
open PrivateMixedDriverTailCm (Ledger Exit chosen)
open Wave3GConcreteOpeningWiringCm (nMain MMain nWide MWide auxCount setupCoinsCap
  pfxScreens rMainPool rWidePool rWideProbe pfxOfTail pfxWidePool pfxAfterSetup tailAfterSetup)
open Wave3GConcreteGoldenStages23Cm (WidePoolOut cleanExcl admitOnTail Stage23Executed
  goldenWidePool)
open Wave3GConcreteGoldenStage2InstCm (Stage2PrepPost stage2_fibre_replay)
open Wave3GConcreteGoldenStage3InstCm
  (wideRates wideLower wideTop wideColumns wideKeepConcrete wideMountConcrete
   concreteWideGood wideBudgetThird narrowTailBudget narrowBandBudget narrowBandThreshold
   concreteAuxBad PostStage2Stage3Inputs stage3_exec_from_mPrep
   afterNarrowRules afterNarrowRecipes stage3_postNarrow_mixed_exec
   stage3_concrete_quota_and_no_miss stage3_fibre_invariance)
open Wave3GConcreteGoldenStage4InstCm (sparseTailBudget)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (searchStart mainStart mainRest)
open scoped Classical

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

/-! ### Section 0. Round-Trip `List (Record N) ↔ List Bool` Codec (for `concreteWideMidStep`) -/

/-- Prefix-free preorder bit encoding of any `BitXCode.T` tree. -/
def encodeTree : T → List Bool
  | .nil => [false]
  | .pair a b => true :: (encodeTree a ++ encodeTree b)

theorem encodeTree_prefix_inj :
    ∀ (t₁ t₂ : T) (s₁ s₂ : List Bool),
      encodeTree t₁ ++ s₁ = encodeTree t₂ ++ s₂ → t₁ = t₂ ∧ s₁ = s₂
  | .nil, .nil, s₁, s₂, h => by
    simp only [encodeTree, List.cons_append, List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.2⟩
  | .nil, .pair _ _, _, _, h => by
    simp [encodeTree] at h
  | .pair _ _, .nil, _, _, h => by
    simp [encodeTree] at h
  | .pair a₁ b₁, .pair a₂ b₂, s₁, s₂, h => by
    simp only [encodeTree, List.cons_append, List.append_assoc, List.cons.injEq] at h
    obtain ⟨ha, hRest⟩ := encodeTree_prefix_inj a₁ a₂ (encodeTree b₁ ++ s₁) (encodeTree b₂ ++ s₂) h.2
    obtain ⟨hb, hs⟩ := encodeTree_prefix_inj b₁ b₂ s₁ s₂ hRest
    exact ⟨congrArg₂ T.pair ha hb, hs⟩

theorem encodeTree_inj : Function.Injective encodeTree := by
  intro t₁ t₂ h
  have h' : encodeTree t₁ ++ [] = encodeTree t₂ ++ [] := by simp [h]
  exact (encodeTree_prefix_inj t₁ t₂ [] [] h').1

private theorem listTree_inj {α : Type*} {f : α → T} (hf : Function.Injective f) :
    Function.Injective (BitYPrivate.listTree f) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => cases h
  | cons a xs ih =>
    cases ys with
    | nil => cases h
    | cons b ys =>
      change T.pair (f a) (BitYPrivate.listTree f xs) =
        T.pair (f b) (BitYPrivate.listTree f ys) at h
      obtain ⟨h1, h2⟩ := T.pair.inj h
      exact congrArg₂ List.cons (hf h1) (ih h2)

/-- Injective tree encoding of `ℕ × ℕ`. -/
def encodeNatPair (p : ℕ × ℕ) : T := .pair (num p.1) (num p.2)

private theorem encodeNatPair_inj : Function.Injective encodeNatPair := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  obtain ⟨h1, h2⟩ := T.pair.inj h
  exact Prod.ext (BitYLocal.num_inj h1) (BitYLocal.num_inj h2)

/-- Injective tree encoding of `MainInternalRequestLoop.Atom`. -/
def encodeAtom (a : MainInternalRequestLoop.Atom) : T :=
  .pair (.pair (num a.parent) (encodeNatPair a.point))
    (.pair (BitYPrivate.listTree encodeNatPair a.rational)
      (BitYPrivate.listTree encodeNatPair a.algebraic))

private theorem encodeAtom_inj : Function.Injective encodeAtom := by
  rintro ⟨p₁, v₁, r₁, a₁⟩ ⟨p₂, v₂, r₂, a₂⟩ h
  obtain ⟨hL, hR⟩ := T.pair.inj h
  obtain ⟨hp, hv⟩ := T.pair.inj hL
  obtain ⟨hr, ha⟩ := T.pair.inj hR
  have hp' := BitYLocal.num_inj hp
  have hv' := encodeNatPair_inj hv
  have hr' := listTree_inj encodeNatPair_inj hr
  have ha' := listTree_inj encodeNatPair_inj ha
  subst hp' hv' hr' ha'
  rfl

/-- Injective tree encoding of `MainInternalRequestLoop.Word`. -/
def encodeWord (w : MainInternalRequestLoop.Word) : T := BitYPrivate.listTree encodeAtom w

private theorem encodeWord_inj : Function.Injective encodeWord :=
  listTree_inj encodeAtom_inj

/-- Injective tree encoding of `PrivateWordProduct.Records`. -/
def encodeRecords (rs : PrivateWordProduct.Records) : T :=
  BitYPrivate.listTree (fun e => .pair (encodeNatPair e.1) (encodeWord e.2)) rs

private theorem encodeRecords_inj : Function.Injective encodeRecords := by
  apply listTree_inj
  rintro ⟨p₁, w₁⟩ ⟨p₂, w₂⟩ h
  obtain ⟨hp, hw⟩ := T.pair.inj h
  exact Prod.ext (encodeNatPair_inj hp) (encodeWord_inj hw)

/-- Injective tree encoding of `MainInternalChildLoop.Outcome N PrivateWordProduct.Records`. -/
def encodeOutcome {N : ℕ} : MainInternalChildLoop.Outcome N PrivateWordProduct.Records → T
  | .failed => .nil
  | .factor d _ => .pair .nil (num d)
  | .row ws => .pair (.pair .nil .nil) (encodeRecords ws)

private theorem encodeOutcome_inj {N : ℕ} : Function.Injective (@encodeOutcome N) := by
  intro o₁ o₂ h
  cases o₁ with
  | failed =>
    cases o₂ with
    | failed => rfl
    | row _ => simp [encodeOutcome] at h
    | factor _ _ => simp [encodeOutcome] at h
  | row w₁ =>
    cases o₂ with
    | failed => simp [encodeOutcome] at h
    | row w₂ =>
      simp only [encodeOutcome] at h
      exact congrArg MainInternalChildLoop.Outcome.row (encodeRecords_inj (T.pair.inj h).2)
    | factor _ _ =>
      simp only [encodeOutcome] at h
      cases (T.pair.inj h).1
  | factor d₁ _ =>
    cases o₂ with
    | failed => simp [encodeOutcome] at h
    | row _ =>
      simp only [encodeOutcome] at h
      cases (T.pair.inj h).1
    | factor d₂ _ =>
      simp only [encodeOutcome] at h
      have hd := BitYLocal.num_inj (T.pair.inj h).2
      subst hd
      rfl

/-- Injective tree encoding of `CappedPrivateDescendantDemandCm.Record N`. -/
def encodeRecord {N : ℕ} (r : Record N) : T := .pair (num r.1) (encodeOutcome r.2)

private theorem encodeRecord_inj {N : ℕ} : Function.Injective (@encodeRecord N) := by
  rintro ⟨i₁, o₁⟩ ⟨i₂, o₂⟩ h
  obtain ⟨hi, ho⟩ := T.pair.inj h
  exact Prod.ext (BitYLocal.num_inj hi) (encodeOutcome_inj ho)

/-- Injective bit-list encoding of `List (Record N)` (carried in `mm.2.2` by `concreteWideMidStep`). -/
def encodeMainRecords {N : ℕ} (rs : List (Record N)) : List Bool :=
  encodeTree (BitYPrivate.listTree encodeRecord rs)

abbrev encodeRecordsToBits {N : ℕ} (rs : List (Record N)) : List Bool :=
  encodeMainRecords rs

theorem encodeMainRecords_inj {N : ℕ} : Function.Injective (@encodeMainRecords N) :=
  encodeTree_inj.comp (listTree_inj encodeRecord_inj)

theorem encodeRecordsToBits_inj {N : ℕ} : Function.Injective (@encodeRecordsToBits N) :=
  encodeMainRecords_inj

/-- Exact left-inverse decoder `List Bool → List (Record N)` for `encodeMainRecords` /
`encodeRecordsToBits`. -/
def decodeMainRecords (N : ℕ) (bs : List Bool) : List (Record N) :=
  @Function.invFun (List (Record N)) (List Bool) ⟨[]⟩ encodeMainRecords bs

abbrev decodeRecordsFromBits (N : ℕ) (bs : List Bool) : List (Record N) :=
  decodeMainRecords N bs

theorem decodeMainRecords_encode {N : ℕ} (rs : List (Record N)) :
    decodeMainRecords N (encodeMainRecords rs) = rs :=
  Function.leftInverse_invFun encodeMainRecords_inj rs

theorem decodeRecordsFromBits_encode {N : ℕ} (rs : List (Record N)) :
    decodeRecordsFromBits N (encodeRecordsToBits rs) = rs :=
  decodeMainRecords_encode rs

/-- Embed `mainRecs : List (Record N)` into `WidePoolOut`'s third component (`Option (List Bool)`)
for `concreteWideMidStep` without changing `a.1` or `a.2.1`! -/
def embedRecordsInWidePoolOut {N : ℕ} (a : WidePoolOut) (rs : List (Record N)) : WidePoolOut :=
  (a.1, (a.2.1, some (encodeRecordsToBits rs)))

/-- Extract `List (Record N)` back from `mm : WidePoolOut` inside `phys.trimmedMainOf`. -/
def extractRecordsFromWidePoolOut (N : ℕ) (mm : WidePoolOut) : List (Record N) :=
  (mm.2.2.map (decodeRecordsFromBits N)).getD []

theorem extractRecordsFromWidePoolOut_embed {N : ℕ} (a : WidePoolOut) (rs : List (Record N)) :
    extractRecordsFromWidePoolOut N (embedRecordsInWidePoolOut a rs) = rs := by
  simp only [extractRecordsFromWidePoolOut, embedRecordsInWidePoolOut, Option.map_some,
    Option.getD_some, decodeRecordsFromBits_encode]

/-! ### Section 1. Concrete `Stage34RawReaders` & Physical Stage-3/4 Coin-Layout Readers -/

/-- Exact mirror of `Wave3GConcreteGoldenWitnessCm.ConcreteStage34RawReaders`: raw reader bundle
parameterizing the post-setup `.auxiliary` and `.sparse` phase predicates. -/
structure Stage34RawReaders
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (column privateRates : Parameters) where
  loMain : ℕ
  hiMain : ℕ
  rawMidStep : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
    WidePoolOut → Reader WidePoolOut
  mainOf : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
    WidePoolOut → WidePoolOut → List (Record (u * v))
  occurrence : ℕ
  ordinal : ℕ
  rawNextLeaf : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
    WidePoolOut → WidePoolOut → RelaxedDispatchCm.Mount (u * v) →
    List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word) →
    Reader CofinalWideFirstErasureCm.Leaf
  CN : Type
  dfltCN : CN
  rawTailN : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw → Reader CN
  rawRsN : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
    (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CN →
    Fin column.descending.length → Reader Bool
  CS : Type
  dfltCS : CS
  rawTailS : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw → Reader CS
  rawLedgerOf : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
    ((CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × CS) →
    Ledger (u * v)

/-- Concrete physical Stage 2–4 coin-reader components after `pfxAfterSetup` (`Stage2PrepPost`):
- `mainCascadeReader` reads the Stage-2 Main cascade coins (`cMain`) after `rWideProbe` and
  returns the trimmed post-Stage-2 `List (Record (u * v))` demand list.
- `wideQueueReader` reads the Stage-3 `wideRun` coins (`cWide`) after `mainCascadeReader` and
  returns the Wide queue outcomes `List (Outcome (u * v) Word)` (matching `WideReachedQueueBookCm.reader`).
- `narrowBandsReader` reads the `column.descending.length` descending Narrow band miss readers
  (consuming the two-pass Odd-Narrow coins `cNar = narrow.front ++ narrow.tail`) and `narrowLeafOf`
  extracts the erasure leaf `⟨narrowCerts, report, l.count⟩` and post-Narrow `Ledger (u * v)`. -/
structure PhysicalStage34Readers
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) where
  rowCount : ℕ
  /-- Stage-2 Main cascade coin reader starting right after `rWideProbe`. -/
  mainCascadeReader :
    CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
      ((((Option (List Bool) ×
        List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) ×
          Option (List Bool)) × Option FreshAuxReachedLawCm.Raw) × Option (List Bool)) →
      Reader (List (Record (u * v)))
  /-- Trimmed Main demand extracted from the `WidePoolOut` state for Wide-stage erasure. -/
  trimmedMainOf :
    Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → WidePoolOut → List (Record (u * v))
  /-- Stage-3 Wide queue reader starting after `mainCascadeReader`, producing the Wide outcomes
  consumed before the Narrow pass. -/
  wideQueueReader :
    CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
      ((((Option (List Bool) ×
        List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) ×
          Option (List Bool)) × Option FreshAuxReachedLawCm.Raw) × Option (List Bool)) →
      List (Record (u * v)) →
      Reader (List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word))
  /-- Stage-3 per-band descending Narrow miss readers (`Fin column.descending.length`). -/
  narrowBandReaders :
    Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
        (((((Option (List Bool) ×
          List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) ×
            Option (List Bool)) × Option FreshAuxReachedLawCm.Raw) × Option (List Bool)) ×
          List (Record (u * v)) ×
          List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word)) →
      Fin column.descending.length → Reader Bool
  /-- Post-Wide two-pass Narrow coin reader emitting `CofinalWideFirstErasureCm.Leaf`. -/
  narrowLeafReader :
    Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      WidePoolOut → WidePoolOut → RelaxedDispatchCm.Mount (u * v) →
      List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word) →
      Reader CofinalWideFirstErasureCm.Leaf
  /-- Two-pass Odd-Narrow coin reader consuming `cNar = narrow.front ++ narrow.tail` and
  returning a `NarrowSummary` token carrying the post-Narrow state entering Stage 4. -/
  NarrowSummary : Type
  dfltNarrowSummary : NarrowSummary
  narrowSummaryReader :
    CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
      (((((Option (List Bool) ×
        List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) ×
          Option (List Bool)) × Option FreshAuxReachedLawCm.Raw) × Option (List Bool)) ×
        List (Record (u * v)) ×
        List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word)) →
      Reader NarrowSummary
  /-- Extracts the post-Narrow `Ledger (u * v)` entering Stage 4 sparse linear algebra. -/
  ledgerOfSummary :
    Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v) →
      (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) ×
        ((((((Option (List Bool) ×
          List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) ×
            Option (List Bool)) × Option FreshAuxReachedLawCm.Raw) × Option (List Bool)) ×
          List (Record (u * v)) ×
          List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word)) ×
          NarrowSummary) →
      Ledger (u * v)

/-- Output type of `tailAfterSetup` (post-setup Stage-1 auxiliary outputs). -/
abbrev SetupTailOut : Type :=
  ((((Option (List Bool) ×
    List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) ×
      Option (List Bool)) × Option FreshAuxReachedLawCm.Raw) × Option (List Bool))

/-- Output type of the Narrow prefix tail (`tailAfterSetup` + Main cascade + Wide queue). -/
abbrev NarrowTailOut (u v : ℕ) : Type :=
  SetupTailOut ×
    List (Record (u * v)) ×
    List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word)

/-- Concrete `tailN` reader: runs `tailAfterSetup` (Main probe + GroupedAux pool + GroupedAux
probe + Wide pool + Wide probe), then Stage-2 `mainCascadeReader`, then Stage-3 `wideQueueReader`,
stopping at the exact coin cursor entering the two-pass Odd-Narrow stage. -/
def concreteTailN {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters)
    (phys : PhysicalStage34Readers (u := u) (v := v) column privateRates)
    (p : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) :
    Reader (NarrowTailOut u v) :=
  (tailAfterSetup column (u * v) p).bind fun sOut =>
    (phys.mainCascadeReader p sOut).bind fun mainRecs =>
      (phys.wideQueueReader p sOut mainRecs).bind fun wideOuts =>
        .done (sOut, mainRecs, wideOuts)

/-- Concrete `tailS` reader: runs `concreteTailN`, then `phys.narrowSummaryReader` (consuming the
two-pass Odd-Narrow coins `cNar = narrow.front ++ narrow.tail`), stopping at the exact Stage-4
sparse linear-algebra coin cursor (`midS`). -/
def concreteTailS {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters)
    (phys : PhysicalStage34Readers (u := u) (v := v) column privateRates)
    (p : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) :
    Reader (NarrowTailOut u v × phys.NarrowSummary) :=
  (concreteTailN column privateRates phys p).bind fun nOut =>
    (phys.narrowSummaryReader p nOut).bind fun narSum =>
      .done (nOut, narSum)

/-- Concrete `rawMidStep` reader for the commuted Wide stage (`pfxWidePool` -> `rWidePool` ->
`rawMidStep` -> `WideReachedQueueBookCm.reader` -> `rawNextLeaf`): consumes `rWideProbe` coins
followed by `phys.mainCascadeReader` coins, landing at the exact `cWide` cursor and carrying
`mainRecs` inside `mm.2.2` (`embedRecordsInWidePoolOut a mainRecs`)! -/
def concreteWideMidStep {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters)
    (phys : PhysicalStage34Readers (u := u) (v := v) column privateRates)
    (wideRawOf : WidePoolOut → Option FreshAuxReachedLawCm.Raw)
    (_y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (a : WidePoolOut) : Reader WidePoolOut :=
  let outWide := wideRawOf a
  (rWideProbe (B column) (u * v) outWide).bind fun wWide =>
    (phys.mainCascadeReader a.1 ((a.2, outWide), wWide)).bind fun mainRecs =>
      .done (embedRecordsInWidePoolOut a mainRecs)

/-- Default value for `NarrowTailOut u v` (used only by the depth-guard fallback). -/
def dfltNarrowTailOut (u v : ℕ) : NarrowTailOut u v :=
  (((((none, []), none), none), none), [], [])

/-- Construct the concrete `Stage34RawReaders` bundle matching the exact physical Stage-2/3/4
coin layout (`loMain = wideLower`, `hiMain = rationalCutoff`, `occurrence = 1`,
`ordinal = origin rowCount (u * v)`). -/
def concreteStage34RawReaders
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters)
    (phys : PhysicalStage34Readers (u := u) (v := v) column privateRates)
    (wideRawOf : WidePoolOut → Option FreshAuxReachedLawCm.Raw) :
    Stage34RawReaders (u := u) (v := v) column privateRates where
  loMain := wideLower column (u * v)
  hiMain := FifthOwnRationalPopulation.rationalCutoff (u * v)
  rawMidStep := concreteWideMidStep column privateRates phys wideRawOf
  mainOf := phys.trimmedMainOf
  occurrence := 1
  ordinal := WideAuxJobInputCm.origin phys.rowCount (u * v)
  rawNextLeaf := phys.narrowLeafReader
  CN := NarrowTailOut u v
  dfltCN := dfltNarrowTailOut u v
  rawTailN := concreteTailN column privateRates phys
  rawRsN := phys.narrowBandReaders
  CS := NarrowTailOut u v × phys.NarrowSummary
  dfltCS := (dfltNarrowTailOut u v, phys.dfltNarrowSummary)
  rawTailS := concreteTailS column privateRates phys
  rawLedgerOf := phys.ledgerOfSummary

/-- Deterministic read lemma for `concreteWideMidStep`: given `rWideProbe` reading `wWide` from
`mid2` to `afterWideProbe`, and `mainCascadeReader` reading `mainRecs` from `afterWideProbe` to
`afterMain`, `concreteWideMidStep` reads `embedRecordsInWidePoolOut a mainRecs` from `mid2` to
`afterMain`. -/
theorem concreteWideMidStep_read
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters)
    (phys : PhysicalStage34Readers (u := u) (v := v) column privateRates)
    (wideRawOf : WidePoolOut → Option FreshAuxReachedLawCm.Raw)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (a : WidePoolOut) (mid2 afterWideProbe afterMain : List Bool)
    (wWide : Option (List Bool)) (mainRecs : List (Record (u * v)))
    (hProbe : (rWideProbe (B column) (u * v) (wideRawOf a)).read mid2 =
      some (wWide, afterWideProbe))
    (hMain : (phys.mainCascadeReader a.1 ((a.2, wideRawOf a), wWide)).read afterWideProbe =
      some (mainRecs, afterMain)) :
    (concreteWideMidStep column privateRates phys wideRawOf y a).read mid2 =
      some (embedRecordsInWidePoolOut a mainRecs, afterMain) := by
  unfold concreteWideMidStep
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨wWide, afterWideProbe, hProbe, ?_⟩
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  exact ⟨mainRecs, afterMain, hMain, rfl⟩

/-- Deterministic read lemma for `pfxOfTail ... (concreteTailN ...)`: chains `pfxAfterSetup`
through `mainCascadeReader` and `wideQueueReader` to the exact post-Wide Narrow cursor `midN`. -/
theorem pfxOfTail_concreteTailN_read
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters)
    (phys : PhysicalStage34Readers (u := u) (v := v) column privateRates)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (bits afterWideProbe afterMain midN : List Bool)
    (p : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (sOut : SetupTailOut)
    (mainRecs : List (Record (u * v)))
    (wideOuts : List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word))
    (hAfterSetup : (pfxAfterSetup rh grh column y).read bits = some ((p, sOut), afterWideProbe))
    (hMain : (phys.mainCascadeReader p sOut).read afterWideProbe = some (mainRecs, afterMain))
    (hWide : (phys.wideQueueReader p sOut mainRecs).read afterMain = some (wideOuts, midN)) :
    (pfxOfTail rh grh (B column) (concreteTailN column privateRates phys) y).read bits =
      some ((p, (sOut, mainRecs, wideOuts)), midN) := by
  unfold pfxAfterSetup pfxOfTail at hAfterSetup
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hAfterSetup
  obtain ⟨res, afterA, hs, hr1⟩ := hAfterSetup
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hr1
  obtain ⟨outMain, afterMP, hm, hr2⟩ := hr1
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hr2
  obtain ⟨sOut', mid', htail, hdone⟩ := hr2
  simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hdone
  obtain ⟨⟨hpEq, rfl⟩, rfl⟩ := hdone
  subst hpEq
  unfold pfxOfTail concreteTailN
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨res, afterA, hs, ?_⟩
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨outMain, afterMP, hm, ?_⟩
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨(sOut', mainRecs, wideOuts), midN, ?_, rfl⟩
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨sOut', mid', htail, ?_⟩
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨mainRecs, afterMain, hMain, ?_⟩
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  exact ⟨wideOuts, midN, hWide, rfl⟩

/-- Deterministic read lemma for `pfxOfTail ... (concreteTailS ...)`: extends
`pfxOfTail_concreteTailN_read` through `narrowSummaryReader` to the exact Stage-4 sparse
coin cursor `midS`. -/
theorem pfxOfTail_concreteTailS_read
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters)
    (phys : PhysicalStage34Readers (u := u) (v := v) column privateRates)
    (y : Classes u v × (Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Classes u v))
    (bits afterWideProbe afterMain midN midS : List Bool)
    (p : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw)
    (sOut : SetupTailOut)
    (mainRecs : List (Record (u * v)))
    (wideOuts : List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word))
    (narSum : phys.NarrowSummary)
    (hAfterSetup : (pfxAfterSetup rh grh column y).read bits = some ((p, sOut), afterWideProbe))
    (hMain : (phys.mainCascadeReader p sOut).read afterWideProbe = some (mainRecs, afterMain))
    (hWide : (phys.wideQueueReader p sOut mainRecs).read afterMain = some (wideOuts, midN))
    (hNar : (phys.narrowSummaryReader p (sOut, mainRecs, wideOuts)).read midN = some (narSum, midS)) :
    (pfxOfTail rh grh (B column) (concreteTailS column privateRates phys) y).read bits =
      some ((p, ((sOut, mainRecs, wideOuts), narSum)), midS) := by
  have hN := pfxOfTail_concreteTailN_read rh grh column privateRates phys y
    bits afterWideProbe afterMain midN p sOut mainRecs wideOuts hAfterSetup hMain hWide
  unfold pfxOfTail at hN
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hN
  obtain ⟨res, afterA, hs, hr1⟩ := hN
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hr1
  obtain ⟨outMain, afterMP, hm, hr2⟩ := hr1
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hr2
  obtain ⟨nOut', midN', htailN, hdone⟩ := hr2
  simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hdone
  obtain ⟨⟨hpEq, hnEq⟩, hmidEq⟩ := hdone
  subst hpEq hnEq hmidEq
  unfold pfxOfTail concreteTailS
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨res, afterA, hs, ?_⟩
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨outMain, afterMP, hm, ?_⟩
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨((sOut, mainRecs, wideOuts), narSum), midS, ?_, rfl⟩
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  refine ⟨(sOut, mainRecs, wideOuts), midN', htailN, ?_⟩
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
  exact ⟨narSum, midS, hNar, rfl⟩

/-! ### Section 2. Concrete `PostStage2Stage3Inputs` from Stage 1 + Stage 2 (`Stage2PrepPost`) -/

/-- Concrete Stage-1 + Stage-2 (`Stage2PrepPost`) bridge data carrying the post-Stage-2 `mPrep`
store, Wide billed context, `scan1`, `installDemand`, two-pass Odd-Narrow `Reach`, and `scan2`.
Notice `geometry`, `archive`, `plan`, `stamp`, and `driverWideAt` / `driverHistoryAt` are wired
directly from `Stage2PrepPost`! -/
structure Stage12ToStage3Bridge {N : ℕ} (column : Parameters) (margin : ℚ)
    (mRec mPrep : Store Tape Cell)
    (lo hi minRows rowCount : ℕ)
    (numbered : List (Record N)) (completed : List (ReachedRow N))
    (historyFirst : Store CofinalHistoryJobsMountCm.History Cell) where
  prepPost : Stage2PrepPost mRec mPrep lo hi minRows rowCount numbered completed historyFirst
  -- Wide context sourced from Stage-1 setup (`mRec` source ports -> `mPrep` field ports via `prepPost.wide_ports_eq`)
  qWide : Query
  xWide : WideReachedContextCodecCm.Input
  hxN : xWide.row.N = N
  uWide : T
  wideStore : Store WideDirectContextWireCm.Wide Cell
  hGeoFromRec : mRec (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
    tape (WideDirectContextBlockCm.payload xWide uWide)
  hRowsFromRec : mRec (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
    tape (WideReachedResidentRowCm.entry xWide.row)
  hWideStoreGeo : wideStore WideDirectContextWireCm.geometryAt =
    mPrep (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.geometryAt)
  hWideStoreRows : wideStore WideDirectContextWireCm.rowsAt =
    mPrep (CofinalWidePortsMountCm.fieldAt WideDirectContextWireCm.rowsAt)
  ready : WideDirectCoefficientCm.Ready
    (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
    (CofinalWideResidentGeometryCm.physical (wideRates column margin) ⟨xWide, rfl⟩)
  paid : ∀ R, (WideDirectContextBlockCm.mounted (wideRates column margin) xWide).field.Active R →
    WideDirectDescentCm.reportUnit
      (WideDirectContextBlockCm.mounted (wideRates column margin) xWide)
      (CofinalWideResidentGeometryCm.physical (wideRates column margin) ⟨xWide, rfl⟩) *
      LateInternalGatePrices.genus R.child ≤
    CofinalWideResidentGeometryCm.reports (wideRates column margin)
      (⟨xWide, rfl⟩ : CofinalWideResidentGeometryCm.Reached xWide.row.N)
  sourceWide : Store WideMainDemandCm.Base Cell
  mainWide : List (Record xWide.row.N)
  maskWide : Store WideQualifiedMaskCm.Port Cell
  loWide : ℕ
  hiWide : ℕ
  KWide : ℕ
  stockWide : hiWide ≤ FifthOwnRationalPopulation.rationalCutoff xWide.row.N
  sourceMainWide : sourceWide CappedPrivateDescendantBatchCm.descendantPort =
    (batch (HistoryDemandSurveyCm.mainFrame lo hi) mainWide).reverse
  ctxWide : width (BandLowerDependenciesCm.bounds loWide hiWide) ≤ KWide
  countWide : mainWide.length.size ≤ KWide
  fitMainWide : ∀ a ∈ mainWide,
    width (HistoryDemandSurveyCm.mainFrame lo hi a) ≤ KWide ∧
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

/-- Construct `PostStage2Stage3Inputs` directly from `Stage12ToStage3Bridge`, propagating
`Stage2PrepPost.wide_ports_eq` to prove `geometry` and `archive` on `wideStore`. -/
def build_postStage2Stage3Inputs {N : ℕ} (column : Parameters) (margin : ℚ)
    {mRec mPrep : Store Tape Cell} {lo hi minRows rowCount : ℕ}
    {numbered : List (Record N)} {completed : List (ReachedRow N)}
    {historyFirst : Store CofinalHistoryJobsMountCm.History Cell}
    (br : Stage12ToStage3Bridge column margin mRec mPrep lo hi minRows rowCount
      numbered completed historyFirst) :
    PostStage2Stage3Inputs (N := N) column margin mPrep where
  qWide := br.qWide
  xWide := br.xWide
  hxN := br.hxN
  uWide := br.uWide
  wideStore := br.wideStore
  geometry := br.hWideStoreGeo.trans (br.prepPost.wide_ports_eq.1.trans br.hGeoFromRec)
  archive := br.hWideStoreRows.trans (br.prepPost.wide_ports_eq.2.1.trans br.hRowsFromRec)
  ready := br.ready
  paid := br.paid
  sourceWide := br.sourceWide
  mainWide := br.mainWide
  maskWide := br.maskWide
  loWide := br.loWide
  hiWide := br.hiWide
  firstLoWide := lo
  firstHiWide := hi
  KWide := br.KWide
  stockWide := br.stockWide
  sourceMainWide := br.sourceMainWide
  ctxWide := br.ctxWide
  countWide := br.countWide
  fitMainWide := br.fitMainWide
  fairWide := br.fairWide
  bookWide := br.bookWide
  coverWide := br.coverWide
  mWide := br.mWide
  hWideStart := br.hWideStart
  hWideEnd := br.hWideEnd
  hWideOther := br.hWideOther
  b1 := br.b1
  ws1 := br.ws1
  c1 := br.c1
  xs1 := br.xs1
  B1 := br.B1
  fits1 := br.fits1
  same1 := br.same1
  actual1 := br.actual1
  raw1 := br.raw1
  none1 := br.none1
  hView1 := br.hView1
  loInst := br.loInst
  hiInst := br.hiInst
  roomInst := br.roomInst
  rsInst := br.rsInst
  maskFree := br.maskFree
  rawInst := br.rawInst
  ctxInst := br.ctxInst
  fitInst := br.fitInst
  narrow := br.narrow
  hNarrowIn := br.hNarrowIn
  b2 := br.b2
  ws2 := br.ws2
  c2 := br.c2
  xs2 := br.xs2
  B2 := br.B2
  fits2 := br.fits2
  same2 := br.same2
  actual2 := br.actual2
  raw2 := br.raw2
  none2 := br.none2
  hView2 := br.hView2

/-- Execute the full Stage-3 pipeline (`wideRun` -> `scan1` -> `mirrorMain` -> `install` ->
`CofinalOddNarrowRunCm.block` -> `scan2`) directly from `Stage12ToStage3Bridge`, yielding
`mScan2 = mNar` with `found (peek mScan1) = false`, `found (peek mScan2) = false`, exact work
bills, and fair-stream coverage. -/
theorem stage3_exec_from_stage12 {N : ℕ} (column : Parameters) (margin : ℚ)
    {mRec mPrep : Store Tape Cell} {lo hi minRows rowCount : ℕ}
    {numbered : List (Record N)} {completed : List (ReachedRow N)}
    {historyFirst : Store CofinalHistoryJobsMountCm.History Cell}
    (br : Stage12ToStage3Bridge column margin mRec mPrep lo hi minRows rowCount
      numbered completed historyFirst) :
    let mMir := CofinalWidePortsMountCm.write br.mWide CofinalPostNarrowRulesCm.maskReceipt
      (br.mWide CofinalPostNarrowRulesCm.historyReceipt)
    let mInst := CofinalWideUniformDemandAppendCm.write mMir CofinalWideFirstHistoryCm.ledger
      ((WideNarrowHistoryCm.output br.loInst br.hiInst br.rsInst).reverse ++
        mMir CofinalWideFirstHistoryCm.ledger)
    let mNar := CofinalOddNarrowRunCm.returned mInst
      (CofinalOddNarrowReachedClockCm.done br.narrow)
    let wWide := CofinalWideSharpPrefixRateCm.price (wideRates column margin)
      br.qWide ⟨br.xWide, rfl⟩ br.uWide br.loWide br.hiWide lo hi br.KWide br.mainWide
    let wScan1 := WideReachedFactorReturnCm.inspectFee br.xs1 br.B1 + 1 + 3
    let wMir := 3 * (br.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4
    let wInst := CofinalWideUniformDemandAppendCm.cost br.loInst br.hiInst br.roomInst br.rsInst
    let wScan2 := WideReachedFactorReturnCm.inspectFee br.xs2 br.B2 + 1 + 3
    ∃ cWide leftWide,
      MainInternalFreshTape.toList _ br.bookWide = cWide ++ leftWide ∧
      Draw.Covers br.fairWide 0 cWide ∧
      wideRun.Exec mPrep br.mWide cWide wWide ∧
      scan.Exec br.mWide br.mWide wScan1 ∧
      found (peek br.mWide) = false ∧
      mirrorMain.Exec br.mWide mMir wMir ∧
      install.Exec mMir mInst wInst ∧
      CofinalOddNarrowRunCm.block.Exec mInst mNar
        (br.narrow.front ++ br.narrow.tail)
        (CofinalOddNarrowReachedClockCm.work br.narrow) ∧
      Draw.Covers br.narrow.fair 0 (br.narrow.front ++ br.narrow.tail) ∧
      scan.Exec mNar mNar wScan2 ∧
      found (peek mNar) = false :=
  stage3_exec_from_mPrep column margin mPrep (build_postStage2Stage3Inputs column margin br)

/-! ### Section 3. Concrete `hAuxToCount`, Non-Short Tag, and Post-Narrow Mixed Store -/

/-- Deliver `hAuxToCount : ¬ concreteAuxBad → 32 * units (B privateRates) (u * v) ≤ reference.count`
together with `out tagAt ≠ [Exit.short.tag]` and `¬ LaterBandTargetLatchCm.missed report` for
`concreteStage34RawReaders`, discharging all coin-alignment and depth/mean guards! -/
theorem stage3_aux_to_count_and_no_miss
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v kFam : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column privateRates : Parameters) (margin : ℚ) (before fresh : ℕ)
    (large : 64 ≤ (u * v).size) (env : 0 < FifthIncoming.envSize (MWide (B column) (u * v)))
    (excl : PhysicalRootedLaw.Tape → Wave3GPrivateTenMask.Mask (u * v))
    (phys : PhysicalStage34Readers (u := u) (v := v) column privateRates)
    (wideRawOf : WidePoolOut → Option FreshAuxReachedLawCm.Raw)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh))
    (a : WidePoolOut) (mid1 : List Bool)
    (hpfx : (pfxWidePool rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) = some (a, mid1))
    (hadmitA : admitOnTail (B privateRates) (ζ privateRates) excl (x.1, x.2.1) a)
    (c : RelaxedDispatchCm.Mount (u * v)) (mid2 : List Bool)
    (hwide : (goldenWidePool (B column) (u * v)
      (wideKeepConcrete column (u * v)) (wideMountConcrete rh grh column margin (u * v))).read mid1 =
      some (some c, mid2))
    (afterWideProbe afterMain mid4 midN : List Bool)
    (wWide : Option (List Bool)) (mainRecs : List (Record (u * v)))
    (hProbe : (rWideProbe (B column) (u * v) (wideRawOf a)).read mid2 = some (wWide, afterWideProbe))
    (hMainRead : (phys.mainCascadeReader a.1 ((a.2, wideRawOf a), wWide)).read afterWideProbe =
      some (mainRecs, afterMain))
    (hMidDepth : (concreteWideMidStep column privateRates phys wideRawOf (x.1, x.2.1) a).depth ≤
      wideBudgetThird column fresh (u * v))
    (hgood : concreteWideGood rh grh column privateRates margin large env
      (wideBudgetThird column fresh (u * v))
      (phys.trimmedMainOf (x.1, x.2.1) a (embedRecordsInWidePoolOut a mainRecs)))
    (outs : List (MainInternalChildLoop.Outcome (u * v) MainInternalRequestLoop.Word))
    (hqueue : (WideReachedQueueBookCm.reader c
      (WideMainDemandCm.primes (wideTop (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v))
        (phys.trimmedMainOf (x.1, x.2.1) a (embedRecordsInWidePoolOut a mainRecs)))).read afterMain =
      some (outs, mid4))
    (F : NativeMixedLedger.Family (u * v) kFam) (f : T)
    (reference : Ledger (u * v)) (caps : PrivateMixedRationalTailCm.Caps) (budget q : ℕ)
    (positive : 0 < q) (seed : ZMod (u * v))
    (slots : List (ResidentRecipeQueueCm.Source (u * v) kFam F f))
    (fair : Stream) (cursor : ℕ)
    (narrowCerts : List PrivateCompletionMaskCm.Certificate)
    (report : List Bool) (rem : List Bool)
    (hLeafDepth : (phys.narrowLeafReader (x.1, x.2.1) a
      (embedRecordsInWidePoolOut a mainRecs) c outs).depth ≤
      wideBudgetThird column fresh (u * v))
    (hnext : (phys.narrowLeafReader (x.1, x.2.1) a
      (embedRecordsInWidePoolOut a mainRecs) c outs).read mid4 =
      some (⟨narrowCerts, report, reference.count⟩, rem))
    {outWide : Option FreshAuxReachedLawCm.Raw}
    (hAfterSetup : (pfxAfterSetup rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) =
      some ((a.1, ((a.2, outWide), wWide)), afterWideProbe))
    (hMainReadOut : (phys.mainCascadeReader a.1 ((a.2, outWide), wWide)).read afterWideProbe =
      some (mainRecs, afterMain))
    (hWideQueueRead : (phys.wideQueueReader a.1 ((a.2, outWide), wWide) mainRecs).read afterMain =
      some (outs, midN))
    (hTailNDepth : ∀ p, (concreteTailN column privateRates phys p).depth ≤
      narrowTailBudget column fresh (u * v))
    (hBandDepth : ∀ i : Fin column.descending.length,
      (phys.narrowBandReaders (x.1, x.2.1) (a.1, (((a.2, outWide), wWide), mainRecs, outs)) i).depth ≤
        narrowBandBudget column fresh (u * v))
    (hBandMean : ∀ i : Fin column.descending.length,
      (phys.narrowBandReaders (x.1, x.2.1) (a.1, (((a.2, outWide), wWide), mainRecs, outs)) i).mean
        (fun b => indicator (b = true)) ≤ narrowBandThreshold column)
    (hNLen : (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
      (phys.narrowBandReaders (x.1, x.2.1)
        (a.1, (((a.2, outWide), wWide), mainRecs, outs)))).depth ≤ midN.length)
    (hMissLatch : ∀ remMiss,
      (Wave3GAuxiliaryLossCm.anyBandMiss column.descending.length
        (phys.narrowBandReaders (x.1, x.2.1)
          (a.1, (((a.2, outWide), wWide), mainRecs, outs)))).read midN =
        some (false, remMiss) → ¬ LaterBandTargetLatchCm.missed report)
    (out : Store PrivateMixedDriverTailCm.Tape Cell)
    (tag : out PrivateMixedDriverTailCm.tagAt =
      [(chosen reference caps budget q positive seed slots fair cursor).tag])
    (price : q ≤ 32 * wideColumns privateRates (u * v))
    (complete : ∀ p ∈ (CappedPrivateDescendantDemandCm.requests (wideLower column (u * v))
        (FifthOwnRationalPopulation.rationalCutoff (u * v))
        (phys.trimmedMainOf (x.1, x.2.1) a (embedRecordsInWidePoolOut a mainRecs))).flatten,
      p ≤ wideTop (u * v) → PrivateCompletionMaskCm.covered narrowCerts p = true)
    (noFactor : ¬ WideReachedQueueBookCm.foundFactor outs)
    {beforeMask model : Store WideQualifiedMaskCm.Port Cell} {liveWork modelWork : ℕ}
    (erased : WideErasureUseCm.block.Exec beforeMask reference.resident.erasure liveWork)
    (measured : WideErasureUseCm.block.Exec beforeMask model modelWork)
    (mask : model WideQualifiedMaskCm.maskPort = BitTape.bits
      (SuccessfulDescendantMaskCm.mask
        (phys.trimmedMainOf (x.1, x.2.1) a (embedRecordsInWidePoolOut a mainRecs))
        (WideCompletionGateCm.qualified report
          (CofinalWideFirstErasureCm.wideCerts
            (WideMainDemandCm.primes (wideTop (u * v))
              (FifthOwnRationalPopulation.rationalCutoff (u * v))
              (phys.trimmedMainOf (x.1, x.2.1) a (embedRecordsInWidePoolOut a mainRecs)))
            1 (WideAuxJobInputCm.origin phys.rowCount (u * v)) outs)
          narrowCerts)
        (wideLower column (u * v)) (FifthOwnRationalPopulation.rationalCutoff (u * v)))) :
    let rdr := concreteStage34RawReaders column privateRates phys wideRawOf
    ¬ concreteAuxBad rh grh column privateRates margin before fresh large env excl
        rdr.rawMidStep rdr.mainOf rdr.occurrence rdr.ordinal rdr.rawNextLeaf
        rdr.dfltCN rdr.rawTailN rdr.rawRsN x →
      out PrivateMixedDriverTailCm.tagAt ≠ [Exit.short.tag] ∧
      32 * LatePrivateCutoffs.units (B privateRates) (u * v) ≤ reference.count ∧
      ¬ LaterBandTargetLatchCm.missed report := by
  intro rdr hnot
  have hmid := concreteWideMidStep_read column privateRates phys wideRawOf (x.1, x.2.1) a
    mid2 afterWideProbe afterMain wWide mainRecs hProbe hMainRead
  have hpfxN := pfxOfTail_concreteTailN_read rh grh column privateRates phys (x.1, x.2.1)
    (List.ofFn x.2.2) afterWideProbe afterMain midN a.1 ((a.2, outWide), wWide)
    mainRecs outs hAfterSetup hMainReadOut hWideQueueRead
  have hadmitN : admitOnTail (B privateRates) (ζ privateRates) excl (x.1, x.2.1)
      (a.1, (((a.2, outWide), wWide), mainRecs, outs)) := hadmitA
  exact stage3_concrete_quota_and_no_miss rh grh column privateRates margin before fresh
    large env excl rdr.rawMidStep rdr.mainOf rdr.occurrence rdr.ordinal rdr.rawNextLeaf
    rdr.dfltCN rdr.rawTailN rdr.rawRsN x hnot a mid1 hpfx hadmitA c mid2 hwide
    (embedRecordsInWidePoolOut a mainRecs) afterMain
    hMidDepth hmid hgood outs mid4 hqueue F f reference caps budget q positive seed slots
    fair cursor narrowCerts report rem hLeafDepth hnext
    (a.1, (((a.2, outWide), wWide), mainRecs, outs)) midN hTailNDepth hpfxN hadmitN
    hBandDepth hBandMean hNLen hMissLatch out tag price complete noFactor erased measured mask

/-- Combine `stage3_exec_from_stage12` and `stage3_postNarrow_mixed_exec` to execute from
`mPrep` through `wideRun`, `scan1`, `installDemand`, `CofinalOddNarrowRunCm.block`, `scan2`,
and `CofinalWideFirstMixedCm.mixed` into the Stage-4 `resume`-ready store `mMix`. -/
theorem stage3_exec_to_mixed {N n : ℕ} (column : Parameters) (margin : ℚ)
    {mRec mPrep : Store Tape Cell} {lo hi minRows rowCount : ℕ}
    {numbered : List (Record N)} {completed : List (ReachedRow N)}
    {historyFirst : Store CofinalHistoryJobsMountCm.History Cell}
    (br : Stage12ToStage3Bridge column margin mRec mPrep lo hi minRows rowCount
      numbered completed historyFirst)
    (loMix hiMix baseMix roomMix : ℕ) (keyMix : T)
    (first later : List ReachedNarrowMultiRuleFramesCm.Multi)
    {outs : List (MainInternalChildLoop.Outcome N (RoughInitializedSetupPacket.Accepted n))}
    {rows : List T}
    (letMNar := CofinalOddNarrowRunCm.returned br.narrow.input
      (CofinalOddNarrowReachedClockCm.done br.narrow))
    (cursor : letMNar CofinalWidePortsMountCm.mainCursor =
      tape (CappedPrivateDescendantWalkCm.context N loMix hiMix keyMix baseMix))
    (firstRead : CofinalPostNarrowRulesCm.bandView letMNar PrivateSeededPairedBandsCm.firstKeyPort =
      (ReachedNarrowMultiRuleFramesCm.certificates first).reverse)
    (laterRead : CofinalPostNarrowRulesCm.bandView letMNar PrivateSeededPairedBandsCm.laterKeyPort =
      (ReachedNarrowMultiRuleFramesCm.certificates later).reverse)
    (fitRules : ReachedNarrowMultiRuleFramesCm.Fits roomMix baseMix (first ++ later))
    (rulesFree : letMNar CofinalPostNarrowRulesCm.narrowAt = [])
    (accepted : List.Forall₂ (BitYSetup.Field.OutcomeR N (BitYSetup.Field.Strong n)) outs rows)
    (archiveRead : afterNarrowRules letMNar baseMix first later
        CofinalPostNarrowRecipeSlotsCm.groupedArchive =
      FieldArchiveDecodeCm.archive (rows.map NarrowAcceptedOrdinalCm.raw))
    (recipeFree : afterNarrowRules letMNar baseMix first later
        CofinalPostNarrowRecipeSlotsCm.recipeSource = [])
    (widths : ∀ r ∈ rows, width (NarrowAcceptedOrdinalCm.raw r) ≤ roomMix)
    (fitSlots : ∀ j, 1 ≤ j → j ≤ 1 + (AcceptedFieldArchiveCm.accepted outs).length →
      CofinalRecipeSlotFramesCm.numeric roomMix j)
    (wideFree : afterNarrowRecipes letMNar baseMix first later
        (AcceptedFieldArchiveCm.accepted outs).length CofinalPostNarrowRulesCm.wideAt = [])
    (big : 1 < N) (limit : ℕ)
    (snap : CofinalMixedCoreLiveCm.Snapshot N
      (CofinalNativeMixedReachedCm.mirrored
        (afterNarrowRecipes letMNar baseMix first later
          (AcceptedFieldArchiveCm.accepted outs).length)))
    (sized : CofinalMixedCoreLiveCm.SurveyFit snap limit)
    (ma : CofinalWinningMixedCm.FieldTrace N
      (CofinalNativeMixedReachedCm.mirrored
        (afterNarrowRecipes letMNar baseMix first later
          (AcceptedFieldArchiveCm.accepted outs).length)) .main)
    (wi : CofinalWinningMixedCm.FieldTrace N
      (CofinalNativeMixedReachedCm.mirrored
        (afterNarrowRecipes letMNar baseMix first later
          (AcceptedFieldArchiveCm.accepted outs).length)) .wide)
    (na : CofinalWinningMixedCm.FieldTrace N
      (CofinalNativeMixedReachedCm.mirrored
        (afterNarrowRecipes letMNar baseMix first later
          (AcceptedFieldArchiveCm.accepted outs).length)) .narrow)
    (hNarEq : letMNar = CofinalOddNarrowRunCm.returned
      (CofinalWideUniformDemandAppendCm.write
        (CofinalWidePortsMountCm.write br.mWide CofinalPostNarrowRulesCm.maskReceipt
          (br.mWide CofinalPostNarrowRulesCm.historyReceipt))
        CofinalWideFirstHistoryCm.ledger
        ((WideNarrowHistoryCm.output br.loInst br.hiInst br.rsInst).reverse ++
          (CofinalWidePortsMountCm.write br.mWide CofinalPostNarrowRulesCm.maskReceipt
            (br.mWide CofinalPostNarrowRulesCm.historyReceipt)) CofinalWideFirstHistoryCm.ledger))
      (CofinalOddNarrowReachedClockCm.done br.narrow)) :
    ∃ (cWide : List Bool) (wWide wScan1 wMir wInst wScan2 wMix : ℕ)
      (a b c : T) (cp : na.AcceptedRows c),
      ma.AcceptedRows a ∧ wi.AcceptedRows b ∧
      let mMir := CofinalWidePortsMountCm.write br.mWide CofinalPostNarrowRulesCm.maskReceipt
        (br.mWide CofinalPostNarrowRulesCm.historyReceipt)
      let mInst := CofinalWideUniformDemandAppendCm.write mMir CofinalWideFirstHistoryCm.ledger
        ((WideNarrowHistoryCm.output br.loInst br.hiInst br.rsInst).reverse ++
          mMir CofinalWideFirstHistoryCm.ledger)
      let u := CofinalMixedCoreLiveCm.snapshotInput snap ma wi na a b c cp
      let fields := CofinalWinningMixedCm.store
        (CofinalNativeMixedReachedCm.mirrored
          (afterNarrowRecipes letMNar baseMix first later
            (AcceptedFieldArchiveCm.accepted outs).length))
        (CofinalMixedCoreLiveCm.readyFields ma wi na a b c) (fun _ => [])
      let out := CofinalMixedInstallExecCm.installed fields u
      wideRun.Exec mPrep br.mWide cWide wWide ∧
      scan.Exec br.mWide br.mWide wScan1 ∧
      found (peek br.mWide) = false ∧
      mirrorMain.Exec br.mWide mMir wMir ∧
      install.Exec mMir mInst wInst ∧
      CofinalOddNarrowRunCm.block.Exec mInst letMNar
        (br.narrow.front ++ br.narrow.tail)
        (CofinalOddNarrowReachedClockCm.work br.narrow) ∧
      scan.Exec letMNar letMNar wScan2 ∧
      found (peek letMNar) = false ∧
      CofinalWideFirstMixedCm.mixed.Exec letMNar (fun p => out (.inl p)) wMix := by
  obtain ⟨cWide, _, _, _, hWide, hScan1, hFound1, hMir, hInst, hNar, _, hScan2, hFound2⟩ :=
    stage3_exec_from_stage12 column margin br
  obtain ⟨a, b, c, cp, wMix, ha, hb, hMix⟩ :=
    stage3_postNarrow_mixed_exec letMNar loMix hiMix baseMix roomMix keyMix first later
      cursor firstRead laterRead fitRules rulesFree accepted archiveRead recipeFree
      widths fitSlots wideFree big limit snap sized ma wi na
  rw [← hNarEq] at hNar hScan2 hFound2
  exact ⟨cWide, _, _, _, _, _, wMix, a, b, c, cp, ha, hb,
    hWide, hScan1, hFound1, hMir, hInst, hNar, hScan2, hFound2, hMix⟩

/-! ### Section 4. Per-Fibre `Stage23Executed` Replay Across All `t : Fibre start (endpointClasses ...)` -/

/-- End-to-end Stage 2 + Stage 3 per-fibre replay: combines `stage2_fibre_replay`,
`stage3_exec_from_stage12`, and `stage3_fibre_invariance` to produce, for EVERY fibre member
`t : Fibre startClass (endpointClasses startClass draws)`:
1. A complete `Stage23Executed startStore outPreludeT` (Stage 2 Main + receipt + trim/prep +
   Stage 3 Wide + `scan1` + `mirrorMain` + `install` + Odd-Narrow + `scan2`, all early-factor
   checks negative),
2. Identical Stage-2 and Stage-3 coins (`cMain`, `cWideT = cWideRef`, `cNarT = cNarRef`),
3. Identical Wide/Narrow demand ports on `mPrepT` as on `mPrepA`,
4. `ReachedNarrowCRTPublicCm.Common reference ledgerT`, identical unread coin cursor
   (`Draw.Covers fair cursor (sparseCoins ...)`), and `Nonempty (Aligned ... ledgerT)`! -/
theorem stage23_fibre_executed_replay
    {u v rawLen k S U W top cap : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    (column : Parameters) (margin : ℚ)
    (startClass : Classes u v) (draws : Fin rawLen → Classes u v)
    (aBits afterA : List Bool) (hA : CofinalPrivateHistoryPlanCm.History)
    (hreadA : (CofinalIdealPrivatePrefixCm.screens rh cg
      (classEquiv.symm startClass) (fun i => classEquiv.symm (draws i))
      CofinalPrivateHistoryPlanCm.empty).read aBits = some (.complete hA, afterA))
    (hunit : IsUnit ((canonical startClass).norm : RamifiedTranslation.A u v))
    (hnoEarlySlot : ∀ i, ∀ T : Classes u v,
      startClass * T ^ 2 = startClass * (draws i) ^ 2 →
      IsUnit ((canonical T).norm : RamifiedTranslation.A u v))
    {q : Query} (hqN : q.N = u * v)
    {c : Plan q.N} {a : Setting k q.N} {cost : ℕ → ℕ → ℕ} {tag levels probes : T}
    (mounted : MainActualResidentDispatchCm.Bound c a tag levels probes)
    (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (inputFits : q.N.size + 1 ≤ W)
    (outputFits : Private.Source.output q.N (desk q.N U) (fuel q.N) ≤ W)
    (lo hi M minRows : ℕ)
    (rowsA : List (Row q.N))
    (hCapA : (hqN ▸ rowsA : List (Row (u * v))).map
      (fun r => FullPrivateParityCm.augmented r.retained) = hA.rows.take cap)
    (afterWideProbe cMain tailMain : List Bool) (receipts : List T)
    (hObsA : (MainJoinedSignedDriverCm.readRows c a lo hi 0 rowsA).read afterWideProbe =
      some (receipts, tailMain))
    (hSplitA : afterWideProbe = cMain ++ tailMain)
    (completedA : List (ReachedRow q.N)) (numberedA : List (Record q.N))
    (hRecsA : completedA.map (ReachedRow.receipt lo hi) = receipts)
    (hPrintedA : receipts = numberedA.map (frame lo hi))
    (hNoFactorA : MainFactorPickCm.first numberedA = none)
    (mRecA mPrepA : Store Tape Cell)
    (historyFirstA : Store CofinalHistoryJobsMountCm.History Cell)
    (hPostA : Stage2PrepPost mRecA mPrepA lo hi minRows rowsA.length numberedA completedA historyFirstA)
    (reference : Ledger (u * v)) (commonFair : Stream) (commonCursor : ℕ)
    (flags : List Bool) (cWideRef cNarRef : List Bool)
    (t : Fibre startClass (endpointClasses startClass draws))
    (rowsT : List (Row q.N))
    (hCapT : ∀ hT,
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (classEquiv.symm startClass) (fun i => classEquiv.symm (t i).val)
        CofinalPrivateHistoryPlanCm.empty).read aBits = some (.complete hT, afterA) →
      (hqN ▸ rowsT : List (Row (u * v))).map
        (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows.take cap)
    (hFitT : ∀ row ∈ rowsT, row.original.endpoint.a ≤ q.N)
    (startStore : Store Compact.Stack Cell)
    (outPreludeT : Store CofinalGroupedAndWideCm.Tape Cell)
    (keyWorkT : ℕ)
    (hLiveT : CofinalMainSignedSchedulerCm.admitted
      (peek (overlay link (mainStart startStore) outPreludeT)) = true)
    (hKeyT : CofinalMainResidentFeedCm.block.Exec (overlay link (mainStart startStore) outPreludeT)
      (CofinalMainSignedContextCm.start outPreludeT a.key lo hi []) keyWorkT)
    (hPlanT : outPreludeT savedPlanPort = tape (saved q))
    (hSavedRowsT : outPreludeT (capPort (.inl PrivateArchiveCapMountCm.ledger)) =
      (PrivateArchiveCapCm.stream (rowsT.map fun row =>
        FullPrivateParityCm.augmented row.retained)).reverse)
    (hRecFitsT : ∀ completedT : List (ReachedRow q.N),
      completedT.map ReachedRow.row = rowsT →
      completedT.map ReachedRow.index = List.range' 0 rowsT.length →
      completedT.map (ReachedRow.receipt lo hi) = receipts →
      MainReceiptProjectionCm.fits lo hi M completedT)
    (hEmptyRecT : ∀ outMainT : Store CofinalMainSignedSchedulerCm.Tape Cell,
      let mST := overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT
      mST (.inr CofinalMainReceiptMountCm.historyAt) = [] ∧
      mST (.inr CofinalMainReceiptMountCm.wideAt) = [] ∧
      mST CofinalMainSuccessTallyCm.minimumAt = Compact.bin minRows)
    (mPrepT : Store Tape Cell)
    (historyFirstT : Store CofinalHistoryJobsMountCm.History Cell)
    (hPrepStepT : ∀ (completedT : List (ReachedRow q.N)) (numberedT : List (Record q.N)),
      completedT.map ReachedRow.row = rowsT →
      completedT.map (ReachedRow.receipt lo hi) = receipts →
      receipts = numberedT.map (frame lo hi) →
      let outMainT := CofinalMainSignedContextCm.bank
        (CofinalMainSignedMountCm.finishStore outPreludeT q.N lo hi rowsT.length a.key
          (batch (ReachedRow.output 0 lo hi) completedT).reverse)
        (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
      let mST := overlay CofinalWinningDriverCm.main (searchStart startStore) outMainT
      let mRecT := overlay receipt mST
        (CofinalMainReceiptMountCm.installed (fun p => mST (.inr p))
          (batch (ReachedRow.receipt lo hi) completedT).reverse)
      mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) =
        mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.geometryAt) ∧
      mRecT (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) =
        mRecA (CofinalWidePortsMountCm.sourceAt WideDirectContextWireCm.rowsAt) ∧
      mRecT CofinalWidePortsMountCm.savedAt = mRecA CofinalWidePortsMountCm.savedAt ∧
      (∃ wPrepT,
        (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
          mRecT mPrepT [] wPrepT ∧
        Stage2PrepPost mRecT mPrepT lo hi minRows rowsT.length numberedT completedT historyFirstT))
    (hFitsFactorT : ∀ (numberedT : List (Record q.N)),
      MainFactorPickCm.first numberedT = none → MainFactorPickCm.Fits lo hi M numberedT)
    (hReadHistT : ∀ (mRecT : Store Tape Cell) (numberedT : List (Record q.N)),
      (∃ wPrepT, (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
        mRecT mPrepT [] wPrepT) →
      MainFactorPickCm.first numberedT = none →
      mRecT CofinalWideFirstMainFactorMountCm.historyAt =
        (batch (HistoryDemandSurveyCm.mainFrame lo hi) numberedT).reverse)
    (inpT : PostStage2Stage3Inputs (N := q.N) column margin mPrepT)
    (hCoinsT :
      (∀ cW leftW wW, MainInternalFreshTape.toList _ inpT.bookWide = cW ++ leftW →
        Draw.Covers inpT.fairWide 0 cW →
        CofinalWinningPostNarrowCm.wideRun.Exec mPrepT inpT.mWide cW wW →
        cW = cWideRef) ∧
      inpT.narrow.front ++ inpT.narrow.tail = cNarRef)
    (ledgerT : Ledger (u * v))
    (mainField : reference.windows.field = ledgerT.windows.field)
    (mainRows : ReachedNarrowCRTMainTranscriptCm.observed reference.original =
      ReachedNarrowCRTMainTranscriptCm.observed ledgerT.original)
    (mask : reference.resident.erasure WideQualifiedMaskCm.maskPort =
      ledgerT.resident.erasure WideQualifiedMaskCm.maskPort)
    (rules : WideCompletionGateCm.eligible reference.report reference.resident.wide ++
        reference.resident.narrow =
      WideCompletionGateCm.eligible ledgerT.report ledgerT.resident.wide ++
        ledgerT.resident.narrow)
    (probesEq : reference.resident.probes.tree = ledgerT.resident.probes.tree)
    (fair : Stream) (cursor : ℕ)
    (suffix : Fair.drop cursor fair = Fair.drop commonCursor commonFair)
    {ss : List (ReachedRow (u * v))}
    (src : Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t 0 cap ss)
    (sameFlags : src.flags = flags)
    (hsub : ledgerT.original.Sublist ss) :
    ∃ (execT : Stage23Executed (N := q.N) startStore outPreludeT),
      execT.cMain = cMain ∧
      execT.cWide = cWideRef ∧
      execT.narrow.front ++ execT.narrow.tail = cNarRef ∧
      mPrepT CofinalOversampleMainTrimCm.driverHistoryAt =
        mPrepA CofinalOversampleMainTrimCm.driverHistoryAt ∧
      mPrepT CofinalOversampleMainTrimCm.driverWideAt =
        mPrepA CofinalOversampleMainTrimCm.driverWideAt ∧
      mPrepT CofinalPrepareReceiptsCm.stockReceipt =
        mPrepA CofinalPrepareReceiptsCm.stockReceipt ∧
      mPrepT CofinalPrepareReceiptsCm.solverQuota =
        mPrepA CofinalPrepareReceiptsCm.solverQuota ∧
      ReachedNarrowCRTPublicCm.Common reference ledgerT ∧
      Draw.Covers fair cursor
        (DescendantExpandedSparseCm.sparseCoins reference.records reference.count
          commonFair commonCursor) ∧
      Nonempty (ReachedNarrowCRTSelectionCm.Aligned startClass t
        (ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags) ledgerT) ∧
      (∀ r ∈ ledgerT.origins, ∃ i ∈ (Finset.univ : Finset (Fin rawLen)),
        i.val = ReachedNarrowCRTCappedAlignmentCm.sharedAddress 0 cap flags r.index) := by
  obtain ⟨hT, hreadT, _, hReplayT⟩ :=
    stage2_fibre_replay rh cg startClass draws aBits afterA hA hreadA hunit hnoEarlySlot
      hqN mounted ready paid inputFits outputFits lo hi M minRows rowsA hCapA
      afterWideProbe cMain tailMain receipts hObsA hSplitA completedA numberedA
      hRecsA hPrintedA hNoFactorA mRecA mPrepA historyFirstA hPostA t
  obtain ⟨completedT, numberedT, mRecT, wMainT, wRecT, wPrepT,
    hMainT, hContT, hRecT, hPrepT, _, _, hNoFacT,
    hHistEq, hWideEq, hStockEq, hQuotaEq, _, _, _, _, _, _⟩ :=
    hReplayT rowsT (hCapT hT hreadT) hFitT startStore outPreludeT keyWorkT
      hLiveT hKeyT hPlanT hSavedRowsT hRecFitsT hEmptyRecT mPrepT historyFirstT hPrepStepT
  obtain ⟨cWideT, leftWideT, hSplitW, hCovW, hWideT, hScan1T, hFound1T, hMirT, hInstT,
    hNarT, _, hScan2T, hFound2T⟩ :=
    stage3_exec_from_mPrep column margin mPrepT inpT
  have hcWideEq : cWideT = cWideRef := hCoinsT.1 cWideT leftWideT _ hSplitW hCovW hWideT
  have hcNarEq : inpT.narrow.front ++ inpT.narrow.tail = cNarRef := hCoinsT.2
  let mMirT := CofinalWidePortsMountCm.write inpT.mWide CofinalPostNarrowRulesCm.maskReceipt
    (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt)
  let mInstT := CofinalWideUniformDemandAppendCm.write mMirT CofinalWideFirstHistoryCm.ledger
    ((WideNarrowHistoryCm.output inpT.loInst inpT.hiInst inpT.rsInst).reverse ++
      mMirT CofinalWideFirstHistoryCm.ledger)
  let mNarT := CofinalOddNarrowRunCm.returned mInstT
    (CofinalOddNarrowReachedClockCm.done inpT.narrow)
  let outMainT := CofinalMainSignedContextCm.bank
    (CofinalMainSignedMountCm.finishStore outPreludeT q.N lo hi rowsT.length a.key
      (batch (ReachedRow.output 0 lo hi) completedT).reverse)
    (tape a.key) (tape (BandLowerDependenciesCm.bounds lo hi))
  let execT : Stage23Executed (N := q.N) startStore outPreludeT :=
    { outMain := outMainT
      mRec := mRecT
      mPrep := mPrepT
      mWide := inpT.mWide
      mScan1 := inpT.mWide
      mMir := mMirT
      mInst := mInstT
      mNar := mNarT
      mScan2 := mNarT
      lo := lo
      hi := hi
      M := M
      rows := numberedT
      cMain := cMain
      cWide := cWideT
      narrow := inpT.narrow
      wMain := wMainT
      wRec := wRecT
      wPrep := wPrepT
      wWide := CofinalWideSharpPrefixRateCm.price (wideRates column margin)
        inpT.qWide ⟨inpT.xWide, rfl⟩ inpT.uWide inpT.loWide inpT.hiWide
        inpT.firstLoWide inpT.firstHiWide inpT.KWide inpT.mainWide
      wScan1 := WideReachedFactorReturnCm.inspectFee inpT.xs1 inpT.B1 + 1 + 3
      wMir := 3 * (inpT.mWide CofinalPostNarrowRulesCm.historyReceipt).length + 4
      wInst := CofinalWideUniformDemandAppendCm.cost inpT.loInst inpT.hiInst inpT.roomInst inpT.rsInst
      wScan2 := WideReachedFactorReturnCm.inspectFee inpT.xs2 inpT.B2 + 1 + 3
      hMain := hMainT
      hCont := hContT
      hRec := hRecT
      fits := hFitsFactorT numberedT hNoFacT
      read := hReadHistT mRecT numberedT ⟨wPrepT, hPrepT⟩ hNoFacT
      noMainFactor := hNoFacT
      hPrep := hPrepT
      hWide := hWideT
      hScan1 := hScan1T
      scan1NotFound := hFound1T
      hMir := hMirT
      hInst := hInstT
      narrowInput := inpT.hNarrowIn
      narrowDone := rfl
      hScan2 := hScan2T
      scan2NotFound := hFound2T }
  obtain ⟨_, _, hCom, hCov, hAl, hPres⟩ :=
    stage3_fibre_invariance rh cg startClass draws aBits afterA hA hreadA hunit hnoEarlySlot
      lo hi (hqN ▸ c) (hqN ▸ a) (hqN ▸ rowsA) hCapA reference commonFair commonCursor flags
      cWideRef cNarRef t ledgerT cWideT (inpT.narrow.front ++ inpT.narrow.tail)
      hcWideEq hcNarEq mainField mainRows mask rules probesEq fair cursor suffix
      src sameFlags hsub
  exact ⟨execT, rfl, hcWideEq, hcNarEq, hHistEq, hWideEq, hStockEq, hQuotaEq,
    hCom, hCov, hAl, hPres⟩

end Wave3GConcreteGoldenStage3ExecPackCm

#print axioms Wave3GConcreteGoldenStage3ExecPackCm.encodeTree_prefix_inj
#print axioms Wave3GConcreteGoldenStage3ExecPackCm.encodeMainRecords_inj
#print axioms Wave3GConcreteGoldenStage3ExecPackCm.decodeMainRecords_encode
#print axioms Wave3GConcreteGoldenStage3ExecPackCm.decodeRecordsFromBits_encode
#print axioms Wave3GConcreteGoldenStage3ExecPackCm.extractRecordsFromWidePoolOut_embed
#print axioms Wave3GConcreteGoldenStage3ExecPackCm.concreteWideMidStep_read
#print axioms Wave3GConcreteGoldenStage3ExecPackCm.pfxOfTail_concreteTailN_read
#print axioms Wave3GConcreteGoldenStage3ExecPackCm.pfxOfTail_concreteTailS_read
#print axioms Wave3GConcreteGoldenStage3ExecPackCm.build_postStage2Stage3Inputs
#print axioms Wave3GConcreteGoldenStage3ExecPackCm.stage3_exec_from_stage12
#print axioms Wave3GConcreteGoldenStage3ExecPackCm.stage3_aux_to_count_and_no_miss
#print axioms Wave3GConcreteGoldenStage3ExecPackCm.stage3_exec_to_mixed
#print axioms Wave3GConcreteGoldenStage3ExecPackCm.stage23_fibre_executed_replay
