/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteAdmittedUnpackCm
public import Wave3GConcreteOpeningWiringCm
public import Wave3GConcreteStages23ExecCm
public import Wave3GConcreteGoldenStage3InstCm
public import Wave3GConcreteEarlyShortcutCm
public import Wave3GConcretePublicClockFitsCm
public import Wave3GConcreteNarrowAndSparseClosedCm
public import CofinalWideResidentGeometryCm
public import CofinalWideSharpPrefixRateCm
public import WideReachedQueueBookCm
public import WideNarrowReceiptCm
public import WideErasureUseCm
public import WidePeelFromErasureCm
public import Batteries.Tactic.OpenPrivate
public import PrivateThenSetupCm
public import GroupedAuxAfterMainCm
public import CofinalGroupedAndWideCm
public import CofinalMainSignedSchedulerCm
public import CofinalNativePrivateLandingCm
public import LaterBandTargetLatchCm
public import WideQualifiedMaskCm
import all CofinalWinningDriverCm

@[expose] public section

/-! Concrete Stage-3 Wide Execution Bridge & Round-Trip `List (Record N) ↔ List Bool` Codec
(`Wave3GConcreteGoldenWideExecBridgeCm`):

1. **Round-Trip `List (Record N) ↔ List Bool` Codec (for Blocker 1 — `concreteWideMidStep`)**:
   - Prefix-free `encodeTree : T → List Bool` with `encodeTree_prefix_inj`.
   - Injective tree encoding `encodeRecord : Record N → T` and
     `encodeMainRecords : List (Record N) → List Bool`, with `decodeMainRecords` and
     `decodeMainRecords_encode : decodeMainRecords N (encodeMainRecords rs) = rs`, plus
     `embedRecordsInWidePoolOut` / `extractRecordsFromWidePoolOut` /
     `extractRecordsFromWidePoolOut_embed`.
2. **Stage-3 Wide `Ready`, `paid`, & Sharp-Prefix Work Rate**:
   - `wide_ready_and_paid_eventual`: proves `WideDirectCoefficientCm.Ready` and
     `WideDirectDescentCm.reportUnit * genus ≤ reports` eventually under `Room` hypotheses.
   - `wide_prefix_work_rate`: mounts `CofinalWideSharpPrefixRateCm.rate` at
     `wideRates column margin` yielding `Rate (a + B column)` (and `Rate (2 * B column + margin / 2)`).
3. **Concrete `WideReachedQueueBookCm.Book` Extraction & `mWide` Overlay from `mPrep`**:
   - `tapeOfList`, `toList_tapeOfList_eq_take`, `reader_read_take_depth`, `bookOfAfterMain`,
     `bookOfAfterMain_spec` (extracting `bookWide : WideReachedQueueBookCm.Book c ps` with
     `Draw.Covers fairWide 0 (toList _ bookWide)` and `outcome c ps bookWide = wideOuts`
     directly from `(reader c ps).read afterMain = some (wideOuts, midN)`).
   - `finishPort_directPort_inj`, `mWideOfPrep`, `mWideOfPrep_end`, `mWideOfPrep_other`,
     `mWideOfPrep_replyPort`.
4. **`scan1` Automatic `Fits`, Early-Factor Exclusion (`first xs1 = none`), & `installDemand` Receipts**:
   - `widePickCap`, `widePickCap_fits`, `receiptOfWideItem`, `receiptOfWideItem_signed` (`rfl`),
     `batch_receiptOfWideItem_signed`, `wideNarrowRoomCap`, `wideNarrowRoomCap_fits`,
     `wideDemandCap`, `wideDemandCap_fits`.
   - `scan1_first_eq_none_of_nativeFault`: rules out `WideReachedFactorPickCm.first xs1 = some d`
     under `∃ p, nativeFault p x` via `stage3_scan_exec_factor` +
     `stage3_scan1_factor_early_runs` + `Wave3GConcreteEarlyShortcutCm.contradict_of_factor_runs`.
5. **Concrete `WideErasureUseCm.reached` Packaging (`erasure`, `hMask`, `hCount`, `hLatch`, `hShape`)**:
   - `WideErasureConcreteResult`, `buildWideErasureConcrete`. -/
noncomputable section
namespace Wave3GConcreteGoldenWideExecBridgeCm

open Filter Real BitTape BitXCode BitYBackend BitTape.Packing
open TreeIO (tape width)
open FairStoppedSuffix FairStoppedSuffix.Reader
open ExpandedRadixRecoveryCm (overlay)
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open RationalBandSpecsCm (value)
open CofinalGeneratedRoomCm (Room)
open CofinalScheduleBudgetSplitCm (publicBudget)
open KalaiCompositeRow (Classes classEquiv)
open Wave3GPrivateTenCenteredVisit (raw)
open CofinalIdealWinningFloorCm (Seeded)
open CofinalOversampleProductionObservedCm (checked failed source privateOut)
open CappedPrivateDescendantDemandCm (Record)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom Word)
open PrivateWordProduct (Records)
open CofinalWinningDriverCm (Tape receipt canContinue)
open CofinalWinningMixedDriverCm (scan found)
open CofinalWinningPostNarrowCm (wideRun)
open Wave3GConcreteGoldenStages23Cm (WidePoolOut)
open Wave3GConcreteGoldenStage3InstCm (wideRates stage3_scan_exec_factor)
open PrivateThenSetupCm (privateLink)
open GroupedAuxAfterMainCm (front)
open CofinalGroupedAndWideCm (oldLink)
open CofinalMainSignedSchedulerCm (link)
open CofinalNativePrivateLandingCm (firstStart groupedStart preludeStart mainStart searchStart firstRest groupedRest preludeRest mainRest)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 180000

local instance : DecidableEq Tape := Classical.decEq _

attribute [local irreducible]
  Wave3GExactAuxDegree.degree
  BitYBaseCalls.initBody
  GroupedAuxNumeralsCm.groups
  FixedCompactProbeBudgetCm.fuel
  AuxiliaryPrintedScales.height
  LatePrivateCutoffs.units

/-! ### Section 1. Round-Trip `List (Record N) ↔ List Bool` Codec (for Blocker 1) -/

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
def encodeAtom (a : Atom) : T :=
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
def encodeWord (w : Word) : T := BitYPrivate.listTree encodeAtom w

private theorem encodeWord_inj : Function.Injective encodeWord :=
  listTree_inj encodeAtom_inj

/-- Injective tree encoding of `PrivateWordProduct.Records`. -/
def encodeRecords (rs : Records) : T :=
  BitYPrivate.listTree (fun e => .pair (encodeNatPair e.1) (encodeWord e.2)) rs

private theorem encodeRecords_inj : Function.Injective encodeRecords := by
  apply listTree_inj
  rintro ⟨p₁, w₁⟩ ⟨p₂, w₂⟩ h
  obtain ⟨hp, hw⟩ := T.pair.inj h
  exact Prod.ext (encodeNatPair_inj hp) (encodeWord_inj hw)

/-- Injective tree encoding of `Outcome N Records`. -/
def encodeOutcome {N : ℕ} : Outcome N Records → T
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
      exact congrArg Outcome.row (encodeRecords_inj (T.pair.inj h).2)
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

/-- Injective bit-list encoding of `List (Record N)` (ready for `concreteWideMidStep`!). -/
def encodeMainRecords {N : ℕ} (rs : List (Record N)) : List Bool :=
  encodeTree (BitYPrivate.listTree encodeRecord rs)

theorem encodeMainRecords_inj {N : ℕ} : Function.Injective (@encodeMainRecords N) :=
  encodeTree_inj.comp (listTree_inj encodeRecord_inj)

/-- Exact left-inverse decoder `List Bool → List (Record N)` for `encodeMainRecords`. -/
def decodeMainRecords (N : ℕ) (bs : List Bool) : List (Record N) :=
  @Function.invFun (List (Record N)) (List Bool) ⟨[]⟩ encodeMainRecords bs

theorem decodeMainRecords_encode {N : ℕ} (rs : List (Record N)) :
    decodeMainRecords N (encodeMainRecords rs) = rs :=
  Function.leftInverse_invFun encodeMainRecords_inj rs

/-- Embed `mainRecs : List (Record N)` into `WidePoolOut`'s third component (`Option (List Bool)`)
for `concreteWideMidStep` without changing `a.1` or `a.2.1`! -/
def embedRecordsInWidePoolOut {N : ℕ} (a : WidePoolOut) (rs : List (Record N)) : WidePoolOut :=
  (a.1, (a.2.1, some (encodeMainRecords rs)))

/-- Extract `List (Record N)` back from `mm : WidePoolOut` inside `phys.trimmedMainOf`. -/
def extractRecordsFromWidePoolOut (N : ℕ) (mm : WidePoolOut) : List (Record N) :=
  (mm.2.2.map (decodeMainRecords N)).getD []

theorem extractRecordsFromWidePoolOut_embed {N : ℕ} (a : WidePoolOut) (rs : List (Record N)) :
    extractRecordsFromWidePoolOut N (embedRecordsInWidePoolOut a rs) = rs := by
  simp only [extractRecordsFromWidePoolOut, embedRecordsInWidePoolOut, Option.map_some,
    Option.getD_some, decodeMainRecords_encode]

/-! ### Section 2. Stage-3 Wide `Ready`, `paid`, & Sharp-Prefix Rate -/

/-- Eventual Stage-3 Wide `WideDirectCoefficientCm.Ready` and report-unit `paid` bound under the
`Room` hypotheses (via `room_wide_rates_bounds`, `CofinalWideResidentGeometryCm.ready`, and
`WideDirectReportGeometryCm.scheduled`)! -/
theorem wide_ready_and_paid_eventual {X : ℕ → Type}
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column : Parameters) (margin : ℚ)
    (mp : 0 < (margin : ℝ)) (hm10000 : (margin : ℝ) ≤ 1 / 10000)
    (colEq : value column.base = room.common)
    (z : ∀ N, X N → CofinalWideResidentGeometryCm.Reached N)
    (degree : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (CofinalWideResidentGeometryCm.resident (z N x)).d =
        ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (wideRates column margin).base) N)
    (heightExact : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (CofinalWideResidentGeometryCm.resident (z N x)).S.height =
        AuxiliaryPrintedScales.height (RetimedWideGeometryCm.degreeRate (wideRates column margin).base) N)
    (eligible : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (WideReachedResidentRowCm.bad (z N x).input.row).natAbs.size ≤ N.size ^ 3 + 1)
    (archive : Rate 0 (fun N x => width (z N x).input.row.raw))
    (coefficient : Rate 0 (fun N x => (z N x).input.row.B))
    (height : Rate 0 (fun N x => (z N x).input.row.height.size)) :
    let r := wideRates column margin
    ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      WideDirectCoefficientCm.Ready
        (WideDirectContextBlockCm.mounted r (z N x).input)
        (CofinalWideResidentGeometryCm.physical r (z N x)) ∧
      (∀ R, (WideDirectContextBlockCm.mounted r (z N x).input).field.Active R →
        WideDirectDescentCm.reportUnit
          (WideDirectContextBlockCm.mounted r (z N x).input)
          (CofinalWideResidentGeometryCm.physical r (z N x)) *
          LateInternalGatePrices.genus R.child ≤
        CofinalWideResidentGeometryCm.reports r (z N x)) := by
  intro r
  obtain ⟨rad, lower, upper, eps, small⟩ :=
    Wave3GConcreteNarrowAndSparseClosedCm.room_wide_rates_bounds room column margin mp hm10000 colEq
  have positive : (0 : ℝ) < r.base := (by norm_num : (0 : ℝ) < 95 / 100).trans_le lower
  let f := fun N x => CofinalWideResidentGeometryCm.resident (z N x)
  let W := fun N x => CofinalWideResidentGeometryCm.physical r (z N x)
  obtain ⟨rational, _, _, _⟩ :=
    WideDirectReportGeometryCm.scheduled r rad lower upper eps.le small f (Rate.c 0) degree
  have levelRate := WideDirectScheduleRateCm.room_rate r rad lower upper eps.le small
    (fun N x => (f N x).d) degree
  have wRate : Rate 0 W :=
    CofinalWideResidentGeometryCm.physical_rate r z positive archive coefficient height rational levelRate
  obtain ⟨_, _, _, reportBound⟩ :=
    WideDirectReportGeometryCm.scheduled r rad lower upper eps.le small f wRate degree
  filter_upwards [WideDirectScheduleRateCm.large r positive, heightExact, eligible, reportBound]
    with N large heights admitted repBound
  intro x
  have hR : WideDirectCoefficientCm.Ready
      (CofinalWideResidentGeometryCm.config r (z N x))
      (CofinalWideResidentGeometryCm.physical r (z N x)) :=
    CofinalWideResidentGeometryCm.ready r (z N x) (admitted x) (large (f N x) (heights x))
  refine ⟨CofinalWideResidentGeometryCm.original_ready r (z N x) hR, ?_⟩
  have hRep := repBound x
  dsimp only [f, W] at hRep
  generalize hZ : z N x = zx at hRep ⊢
  rcases zx with ⟨inp, modEq⟩
  cases modEq
  exact hRep

/-- Room-level Stage-3 Wide sharp-prefix work rate at `2 * B column + margin / 2` (wrapping
`CofinalWideSharpPrefixRateCm.rate` at `a = B column + margin / 2` or any `a ≤ B column + margin / 2`). -/
theorem wide_prefix_work_rate {X : ℕ → Type} {a : ℝ}
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column : Parameters) (margin : ℚ)
    (mp : 0 < (margin : ℝ)) (hm10000 : (margin : ℝ) ≤ 1 / 10000)
    (colEq : value column.base = room.common)
    (haLe : a ≤ (B column : ℝ) + (margin : ℝ) / 2)
    (q : ∀ N, X N → ProbePlanNumbersCm.Query)
    (z : ∀ N, X N → CofinalWideResidentGeometryCm.Reached N)
    (seed : ∀ N, X N → T)
    (main : ∀ N, X N → List (Record N))
    (lo hi firstLo firstHi M : Cost X) (literal : T)
    (sameQuery : ∀ N x, (q N x).N = N)
    (fixed : ∀ N x, PlannedCompactSetupCm.schedulePlan
      (WideEnumeratedContextPlanCm.attach (q N x) (wideRates column margin)) = literal)
    (degree : ∀ᶠ N : ℕ in atTop, ∀ x,
      (CofinalWideResidentGeometryCm.resident (z N x)).d =
        ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (wideRates column margin).base) N)
    (heightExact : ∀ᶠ N : ℕ in atTop, ∀ x,
      (CofinalWideResidentGeometryCm.resident (z N x)).S.height =
        AuxiliaryPrintedScales.height (RetimedWideGeometryCm.degreeRate (wideRates column margin).base) N)
    (eligible : ∀ᶠ N : ℕ in atTop, ∀ x,
      (WideReachedResidentRowCm.bad (z N x).input.row).natAbs.size ≤ N.size ^ 3 + 1)
    (archive : Rate 0 (fun N x => width (z N x).input.row.raw))
    (coefficient : Rate 0 (fun N x => (z N x).input.row.B))
    (height : Rate 0 (fun N x => (z N x).input.row.height.size))
    (geometry : Rate 0 (fun N x => width (WideDirectContextBlockCm.payload (z N x).input (seed N x))))
    (occ : Rate 0 (fun N x => (z N x).input.row.occurrence.size))
    (ord : Rate 0 (fun N x => (z N x).input.row.ordinal.size))
    (stock : ∀ᶠ N : ℕ in atTop, ∀ x, hi N x ≤ FifthOwnRationalPopulation.rationalCutoff N)
    (rows : Rate a (fun N x => (main N x).length))
    (frameRate : Rate 0 M)
    (measured : ∀ᶠ N : ℕ in atTop, ∀ x,
      width (BandLowerDependenciesCm.bounds (lo N x) (hi N x)) ≤ M N x ∧
      (main N x).length.size ≤ M N x ∧
      ∀ y ∈ main N x,
        width (HistoryDemandSurveyCm.mainFrame (firstLo N x) (firstHi N x) y) ≤ M N x ∧
        Survey.wr (HistoryDemandSurveyCm.mainKeys (lo N x) (hi N x) y) ≤ M N x) :
    Rate (2 * (B column : ℝ) + (margin : ℝ) / 2)
      (fun N x => CofinalWideSharpPrefixRateCm.price (wideRates column margin)
        (q N x) (z N x) (seed N x) (lo N x) (hi N x) (firstLo N x) (firstHi N x) (M N x) (main N x)) := by
  obtain ⟨rad, lower, upper, eps, small⟩ :=
    Wave3GConcreteNarrowAndSparseClosedCm.room_wide_rates_bounds room column margin mp hm10000 colEq
  have hRate := CofinalWideSharpPrefixRateCm.rate (wideRates column margin)
    rad lower upper eps.le small q z seed main lo hi firstLo firstHi M literal
    sameQuery fixed degree heightExact eligible archive coefficient height geometry occ ord
    stock rows frameRate measured
  have hBase : ((wideRates column margin).base : ℝ) = (B column : ℝ) := rfl
  exact hRate.widen (by rw [hBase]; linarith)

/-! ### Section 3. Extracting `WideReachedQueueBookCm.Book` from `afterMain` & `mWide` Overlay -/

/-- Pack the first `m` bits of `bs : List Bool` (padding with `false`) into `MainInternalChildLoop.Tape Bool m`. -/
def tapeOfList : ∀ (m : ℕ), List Bool → MainInternalChildLoop.Tape Bool m
  | 0, _ => ()
  | m + 1, [] => (false, tapeOfList m [])
  | m + 1, b :: bs => (b, tapeOfList m bs)

theorem toList_tapeOfList_eq_take :
    ∀ (m : ℕ) (bs : List Bool), m ≤ bs.length →
      MainInternalFreshTape.toList m (tapeOfList m bs) = bs.take m
  | 0, _, _ => rfl
  | m + 1, [], h => by simp at h
  | m + 1, b :: bs, h => by
    simp only [tapeOfList, MainInternalFreshTape.toList, List.take_succ_cons]
    exact congrArg (b :: ·) (toList_tapeOfList_eq_take m bs (by simp at h; omega))

/-- Any `Reader α` only depends on the prefix `bs.take r.depth` of `bs`: if `r.read bs = some (a, rem)`,
then `r.read (bs.take m)` returns the exact same output `a` for every `m ≥ r.depth`! -/
theorem reader_read_take_ge_depth {α : Type} :
    ∀ (r : Reader α) (m : ℕ) (bs : List Bool) (a : α) (rem : List Bool),
      r.depth ≤ m → r.read bs = some (a, rem) →
      ∃ tail, r.read (bs.take m) = some (a, tail)
  | .done x, m, bs, a, rem, _, h => by
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨bs.take m, by simp [Reader.read, h.1]⟩
  | .draw _ _, _, [], _, _, _, h => by simp [Reader.read] at h
  | .draw l r, 0, _ :: _, _, _, hd, _ => by simp [Reader.depth] at hd
  | .draw l r, m + 1, b :: bs, a, rem, hd, h => by
    simp only [Reader.depth] at hd
    cases b with
    | false =>
      have hl : l.depth ≤ m := by
        have := le_max_left l.depth r.depth; omega
      simpa [List.take_succ_cons, Reader.read] using reader_read_take_ge_depth l m bs a rem hl h
    | true =>
      have hr : r.depth ≤ m := by
        have := le_max_right l.depth r.depth; omega
      simpa [List.take_succ_cons, Reader.read] using reader_read_take_ge_depth r m bs a rem hr h

/-- Concrete `WideReachedQueueBookCm.Book c ps` extracted from the physical post-Main coin suffix
`afterMain : List Bool`! -/
def bookOfAfterMain {N : ℕ} (c : RelaxedDispatchCm.Mount N) (ps : List ℕ)
    (afterMain : List Bool) : WideReachedQueueBookCm.Book c ps :=
  tapeOfList (WideReachedQueueBookCm.reader c ps).depth afterMain

/-- Exact correctness of `bookOfAfterMain`: whenever `(reader c ps).depth ≤ afterMain.length`,
`Draw.Covers fairWide 0 afterMain`, and `(reader c ps).read afterMain = some (wideOuts, midN)`,
`bookOfAfterMain` satisfies BOTH `Draw.Covers fairWide 0 (toList _ bookWide)` AND
`WideReachedQueueBookCm.outcome c ps bookWide = wideOuts`! -/
theorem bookOfAfterMain_spec {N : ℕ} (c : RelaxedDispatchCm.Mount N) (ps : List ℕ)
    (fairWide : Stream) (afterMain midN : List Bool) (wideOuts : List (Outcome N Word))
    (hLen : (WideReachedQueueBookCm.reader c ps).depth ≤ afterMain.length)
    (hCov : Draw.Covers fairWide 0 afterMain)
    (hRead : (WideReachedQueueBookCm.reader c ps).read afterMain = some (wideOuts, midN)) :
    let bookWide := bookOfAfterMain c ps afterMain
    Draw.Covers fairWide 0 (MainInternalFreshTape.toList _ bookWide) ∧
    WideReachedQueueBookCm.outcome c ps bookWide = wideOuts := by
  intro bookWide
  have hToList : MainInternalFreshTape.toList _ bookWide =
      afterMain.take (WideReachedQueueBookCm.reader c ps).depth :=
    toList_tapeOfList_eq_take (WideReachedQueueBookCm.reader c ps).depth afterMain hLen
  have hCovBook : Draw.Covers fairWide 0 (MainInternalFreshTape.toList _ bookWide) := by
    rw [hToList]
    have hSplit : afterMain =
        afterMain.take (WideReachedQueueBookCm.reader c ps).depth ++
        afterMain.drop (WideReachedQueueBookCm.reader c ps).depth :=
      (List.take_append_drop _ _).symm
    rw [hSplit] at hCov
    exact (Draw.covers_append.mp hCov).1
  obtain ⟨tail1, hRead1⟩ := WideReachedQueueBookCm.book_read c ps bookWide
  obtain ⟨tail2, hRead2⟩ := reader_read_take_ge_depth (WideReachedQueueBookCm.reader c ps)
    (WideReachedQueueBookCm.reader c ps).depth afterMain wideOuts midN le_rfl hRead
  rw [hToList] at hRead1
  rw [hRead1] at hRead2
  exact ⟨hCovBook, (Prod.mk.inj (Option.some.inj hRead2)).1⟩

/-- Injectivity of `finishPort (.inr (directPort i))` on `NarrowWideDirectRecoveryCm.Direct`. -/
theorem finishPort_directPort_inj :
    Function.Injective (fun i : NarrowWideDirectRecoveryCm.Direct =>
      CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))) := by
  intro i j h
  have hF1 := CofinalWinningDriverCm.finish.forward (.inr (NarrowWideDirectRecoveryCm.directPort i))
    (CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort j)))
    (congrArg some h)
  have hF2 := CofinalWinningDriverCm.finish.forward (.inr (NarrowWideDirectRecoveryCm.directPort j))
    (CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort j))) rfl
  have hDir := Sum.inr.inj (Option.some.inj (hF1.symm.trans hF2))
  rcases i with i | i <;> rcases j with j | j <;> cases hDir <;> rfl

/-- Construct the post-`wideRun` driver store `mWide` by overlaying `wideDone` onto `mPrep`
along `finishPort (.inr (directPort i))`! -/
def mWideOfPrep (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell) : Store Tape Cell :=
  fun p =>
    if h : ∃ i, CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i)) = p
    then wideDone (Classical.choose h)
    else mPrep p

theorem mWideOfPrep_end (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (i : NarrowWideDirectRecoveryCm.Direct) :
    wideDone i = mWideOfPrep mPrep wideDone
      (CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))) := by
  unfold mWideOfPrep
  have hEx : ∃ j, CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort j)) =
      CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i)) := ⟨i, rfl⟩
  rw [dite_eq_left hEx]
  exact congrArg wideDone (finishPort_directPort_inj (Classical.choose_spec hEx)).symm

theorem mWideOfPrep_other (mPrep : Store Tape Cell)
    (wideDone : Store NarrowWideDirectRecoveryCm.Direct Cell)
    (p : Tape)
    (hp : ∀ i, p ≠ CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i))) :
    mPrep p = mWideOfPrep mPrep wideDone p := by
  unfold mWideOfPrep
  have hNo : ¬ ∃ i, CofinalWinningDriverCm.finishPort (.inr (NarrowWideDirectRecoveryCm.directPort i)) = p :=
    fun ⟨i, hi⟩ => hp i hi.symm
  rw [dite_eq_right hNo]

/-! ### Section 4. `scan1` Automatic `Fits`, Early-Factor Exclusion, & `installDemand` Receipts -/

private theorem le_foldr_max_nat {α : Type} (f : α → ℕ) (base : ℕ) :
    ∀ (xs : List α) (x : α), x ∈ xs → f x ≤ xs.foldr (fun a acc => max acc (f a)) base
  | [], _, h => nomatch h
  | a :: xs, x, hx => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_max_right _ _
    · exact (le_foldr_max_nat f base xs x hmem).trans (le_max_left _ _)

private theorem base_le_foldr_max_nat {α : Type} (f : α → ℕ) (base : ℕ) :
    ∀ (xs : List α), base ≤ xs.foldr (fun a acc => max acc (f a)) base
  | [] => le_rfl
  | _ :: xs => (base_le_foldr_max_nat f base xs).trans (le_max_left _ _)

/-- Explicit automatic `WideReachedFactorPickCm.Fits` bound `B1` for any `xs : List (Item N)`. -/
def widePickCap {N : ℕ} (xs : List (WideReachedQueueArchiveCm.Item N)) : ℕ :=
  xs.foldr (fun x acc => max acc (max (width x.raw) (width (MainFactorPickCm.saved (WideReachedFactorPickCm.pick x))))) 45

theorem widePickCap_fits {N : ℕ} (xs : List (WideReachedQueueArchiveCm.Item N)) :
    WideReachedFactorPickCm.Fits xs (widePickCap xs) := by
  refine ⟨base_le_foldr_max_nat _ 45 xs, fun x hx => ?_⟩
  have h := le_foldr_max_nat
    (fun x : WideReachedQueueArchiveCm.Item N =>
      max (width x.raw) (width (MainFactorPickCm.saved (WideReachedFactorPickCm.pick x))))
    45 xs x hx
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- Convert any `WideReachedQueueArchiveCm.Item N` into `WideNarrowReceiptCm.Receipt N`
with `(receiptOfWideItem it).signed = it.raw` by `rfl`! -/
def receiptOfWideItem {N : ℕ} (it : WideReachedQueueArchiveCm.Item N) :
    WideNarrowReceiptCm.Receipt N where
  field := it.occurrence
  ordinal := it.ordinal
  prime := it.prime
  outcome := it.reply
  replacement := match it.reply with
    | .row w => .pair (OrderedPhysicalPeelCm.ruleTree PhysicalSignedPeelingCm.atomTree
        (WideAuxSignedCm.rule it.occurrence it.ordinal it.prime w)) .nil
    | _ => .nil

theorem receiptOfWideItem_signed {N : ℕ} (it : WideReachedQueueArchiveCm.Item N) :
    (receiptOfWideItem it).signed = it.raw :=
  by rfl

theorem batch_receiptOfWideItem_signed {N : ℕ} (xs : List (WideReachedQueueArchiveCm.Item N)) :
    (batch WideNarrowReceiptCm.Receipt.signed (xs.map receiptOfWideItem)).reverse =
      (batch WideReachedQueueArchiveCm.Item.raw xs).reverse := by
  congr 1
  simp only [batch, List.flatMap_map]
  rfl

/-- Automatic `roomInst` bound for `CofinalWideFirstHistoryCm.install`. -/
def wideNarrowRoomCap {N : ℕ} (lo hi : ℕ) (rs : List (WideNarrowReceiptCm.Receipt N)) : ℕ :=
  rs.foldr (fun r acc => max acc (WideNarrowHistoryCm.Job.mk lo hi r).room) 0

theorem wideNarrowRoomCap_fits {N : ℕ} (lo hi : ℕ) (rs : List (WideNarrowReceiptCm.Receipt N)) :
    ∀ r ∈ rs, (WideNarrowHistoryCm.Job.mk lo hi r).room ≤ wideNarrowRoomCap lo hi rs :=
  fun r hr => le_foldr_max_nat (fun r => (WideNarrowHistoryCm.Job.mk lo hi r).room) 0 rs r hr

/-- Automatic `KWide` demand bound for `PostStage2Stage3Inputs` (`ctxWide`, `countWide`, `fitMainWide`). -/
def wideDemandCap {N : ℕ} (firstLo firstHi loWide hiWide : ℕ) (mainWide : List (Record N)) : ℕ :=
  max (width (BandLowerDependenciesCm.bounds loWide hiWide))
    (max mainWide.length.size
      (mainWide.foldr (fun a acc =>
        max acc (max (width (HistoryDemandSurveyCm.mainFrame firstLo firstHi a))
          (max (Survey.wr (HistoryDemandSurveyCm.mainKeys loWide hiWide a))
            (HistoryDemandSurveyCm.mainFee loWide hiWide a)))) 0))

theorem wideDemandCap_fits {N : ℕ} (firstLo firstHi loWide hiWide : ℕ) (mainWide : List (Record N)) :
    let K := wideDemandCap firstLo firstHi loWide hiWide mainWide
    width (BandLowerDependenciesCm.bounds loWide hiWide) ≤ K ∧
    mainWide.length.size ≤ K ∧
    ∀ a ∈ mainWide,
      width (HistoryDemandSurveyCm.mainFrame firstLo firstHi a) ≤ K ∧
      Survey.wr (HistoryDemandSurveyCm.mainKeys loWide hiWide a) ≤ K ∧
      HistoryDemandSurveyCm.mainFee loWide hiWide a ≤ K := by
  refine ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), fun a ha => ?_⟩
  have hElem := le_foldr_max_nat
    (fun a : Record N =>
      max (width (HistoryDemandSurveyCm.mainFrame firstLo firstHi a))
        (max (Survey.wr (HistoryDemandSurveyCm.mainKeys loWide hiWide a))
          (HistoryDemandSurveyCm.mainFee loWide hiWide a)))
    0 mainWide a ha
  have hAll : max (width (HistoryDemandSurveyCm.mainFrame firstLo firstHi a))
      (max (Survey.wr (HistoryDemandSurveyCm.mainKeys loWide hiWide a))
        (HistoryDemandSurveyCm.mainFee loWide hiWide a)) ≤
      wideDemandCap firstLo firstHi loWide hiWide mainWide :=
    hElem.trans ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨(le_max_left _ _).trans hAll,
    ((le_max_left _ _).trans (le_max_right _ _)).trans hAll,
    ((le_max_right _ _).trans (le_max_right _ _)).trans hAll⟩

private theorem factorAt_inj : Function.Injective CofinalWinningMixedDriverCm.factorAt := by
  intro i j h
  have h1 := CofinalWinningDriverCm.finish.forward (.inr (.inl i))
    (CofinalWinningDriverCm.finishPort (.inr (.inl j))) (congrArg some h)
  have h2 := CofinalWinningDriverCm.finish.forward (.inr (.inl j))
    (CofinalWinningDriverCm.finishPort (.inr (.inl j))) rfl
  exact Sum.inl.inj (Sum.inr.inj (Option.some.inj (h1.symm.trans h2)))

/-- Rule out `WideReachedFactorPickCm.first xs1 = some d` under `∃ p, nativeFault p x` whenever
the `scan1` early-factor landing bill fits `publicBudget k (u * v)`! -/
theorem scan1_first_eq_none_of_nativeFault
    {rh : RiemannHypothesis} {grh : PaperTheorem.PrimitiveDirichletGRH}
    {column privateRates : Parameters} {margin : ℚ} {k : ℕ}
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    (odd : Odd (u * v)) (pos : 0 < u * v)
    (s : Wave3GConcreteAdmittedUnpackCm.ConcreteSetup rh grh column privateRates margin k odd pos)
    (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates))
      (s.toAdmitted.before + s.toAdmitted.fresh))
    (hfault : let cg := Link1AcceptedClosure.production_character_grh grh
      ∃ p, failed column privateRates margin k pos rh cg
        (fuel := s.toAdmitted.before + s.toAdmitted.fresh) p x)
    (hA : CofinalPrivateHistoryPlanCm.History)
    (afterA cFirst cGrouped cPrelude cMain cPrep cWide tailAfterWide : List Bool)
    (hcomp : let cg := Link1AcceptedClosure.production_character_grh grh
      (CofinalIdealPrivatePrefixCm.screens rh cg
        (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i))
        CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (.complete hA, afterA))
    (hcut : afterA = (cFirst ++ cGrouped ++ cPrelude ++ cMain ++ (cPrep ++ cWide)) ++ tailAfterWide)
    {outFirst : Store PrivateThenSetupCm.Tape Cell}
    {outGrouped : Store GroupedAuxAfterMainCm.Tape Cell}
    {outPrelude : Store CofinalGroupedAndWideCm.Tape Cell}
    {outMain : Store CofinalMainSignedSchedulerCm.Tape Cell}
    {mRec mPrep mWide : Store Tape Cell}
    {wFirst wGrouped wPrelude wMain wRec wPrep wWide : ℕ}
    (hFirst : firstRest.Exec
      (overlay privateLink (firstStart (source privateRates k pos))
        (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
      outFirst cFirst wFirst)
    (hGrouped : groupedRest.Exec
      (overlay front (groupedStart (source privateRates k pos)) outFirst)
      outGrouped cGrouped wGrouped)
    (hPrelude : preludeRest.Exec
      (overlay oldLink (preludeStart (source privateRates k pos)) outGrouped)
      outPrelude cPrelude wPrelude)
    (hMain : mainRest.Exec
      (overlay link (mainStart (source privateRates k pos)) outPrelude)
      outMain cMain wMain)
    (hCont : canContinue (peek (overlay CofinalWinningDriverCm.main
      (searchStart (source privateRates k pos)) outMain)) = true)
    (hRec : (receipt.subcall CofinalMainReceiptMountCm.block).Exec
      (overlay CofinalWinningDriverCm.main (searchStart (source privateRates k pos)) outMain)
      mRec wRec)
    (lo hi M : ℕ) (rows : List (Record (u * v)))
    (fits : MainFactorPickCm.Fits lo hi M rows)
    (read : mRec CofinalWideFirstMainFactorMountCm.historyAt =
      (batch (HistoryDemandSurveyCm.mainFrame lo hi) rows).reverse)
    (absent : MainFactorPickCm.first rows = Option.none)
    (hPrep : (CofinalOversampleMainTrimCm.block.seq CofinalPrepareReceiptsCm.block.draw).Exec
      mRec mPrep cPrep wPrep)
    (hWide : wideRun.Exec mPrep mWide cWide wWide)
    (b1 : Store NarrowWideFactorMountCm.Base Cell)
    (ws1 : Store NarrowWideFactorMountCm.Wide Cell)
    (j f clock : List Cell)
    (xs1 : List (WideReachedQueueArchiveCm.Item (u * v))) (B1 : ℕ)
    (fits1 : WideReachedFactorPickCm.Fits xs1 B1)
    (same1 : ∀ i, ws1 i = b1 (.inr (.inl i)))
    (actual1 : ∀ i, Compact.setup (Compact.bin (u * v)) j f clock [] [] i =
      NarrowWideFactorMountCm.bank b1 (Walk.place [] .nil [])
        (NarrowWideFactorMountCm.compactAt i))
    (raw1 : ws1 WideReachedMainErasureCm.replyPort =
      (batch WideReachedQueueArchiveCm.Item.raw xs1).reverse)
    (hView1 : ∀ p, NarrowWideFactorMountCm.bank b1 (Walk.place [] .nil []) p =
      mWide (CofinalWinningMixedDriverCm.factorAt p))
    (hBillFits : ∀ d : MainFactorPickCm.Proper (u * v),
      WideReachedFactorPickCm.first xs1 = some d →
      let wScan1 := WideReachedFactorReturnCm.inspectFee xs1 B1 + 1 +
        (ScheduledPrivateDivisorReturnCm.price (u * v) j f clock .nil d.val + 2)
      Wave3GConcreteRunsFromLandingCm.landingBill (u * v)
        (Wave3GConcreteRunsFromLandingCm.startMaxLen (source privateRates k pos))
        (Wave3GConcreteRunsFromLandingCm.privMaxLen
          (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA))
        (wFirst + wGrouped + wPrelude + wMain +
          ((wRec + 1 +
            ((1 + 1 + (MainReachedFactorReturnCm.scanFee lo hi M rows + 1 + 3)) + 1 +
              (((wPrep + 1 + ((wWide + 1 + wScan1) + 1 + (1 + 2))) + 2) + 1 +
                ((tape T.nil).length + 2)))) + 2)) ≤
        publicBudget k (u * v)) :
    WideReachedFactorPickCm.first xs1 = Option.none := by
  cases hPick : WideReachedFactorPickCm.first xs1 with
  | none => rfl
  | some d =>
    exfalso
    let afterLocal := NarrowWideFactorMountCm.bank
      (NarrowWideFactorMountCm.setCompact b1 (Compact.output (u * v) (some d.val)))
      (Walk.place [] (MainFactorPickCm.saved (some d)) [])
    let mScan1 : Store Tape Cell := fun p =>
      if h : ∃ q, CofinalWinningMixedDriverCm.factorAt q = p
      then afterLocal (Classical.choose h)
      else mWide p
    have hEnd : ∀ q, afterLocal q = mScan1 (CofinalWinningMixedDriverCm.factorAt q) := by
      intro q
      unfold mScan1
      have hEx : ∃ q', CofinalWinningMixedDriverCm.factorAt q' = CofinalWinningMixedDriverCm.factorAt q :=
        ⟨q, rfl⟩
      rw [dite_eq_left hEx]
      exact congrArg afterLocal (factorAt_inj (Classical.choose_spec hEx)).symm
    have hOther : ∀ p, (∀ q, p ≠ CofinalWinningMixedDriverCm.factorAt q) → mWide p = mScan1 p := by
      intro p hp
      unfold mScan1
      have hNo : ¬ ∃ q, CofinalWinningMixedDriverCm.factorAt q = p := fun ⟨q, hq⟩ => hp q hq.symm
      rw [dite_eq_right hNo]
    obtain ⟨hScan1, hFound1, hSafe, hPub⟩ :=
      stage3_scan_exec_factor mWide mScan1 b1 ws1 j f clock xs1 B1 fits1 same1 actual1 raw1
        d hPick hView1 hEnd hOther
    obtain ⟨state, sw, hSwLe, hStatePub, hRuns⟩ :=
      Wave3GConcreteStages23ExecCm.stage3_scan1_factor_early_runs
        (source privateRates k pos)
        (privateOut column privateRates margin k pos (classEquiv.symm x.1) hA)
        (Wave3GConcretePrivateSourceCm.source_x_eq privateRates k pos) hSafe
        hFirst hGrouped hPrelude hMain hCont hRec lo hi M rows fits read absent
        hPrep hWide hScan1 hFound1 hPub
    exact Wave3GConcreteEarlyShortcutCm.contradict_of_factor_runs odd pos s x hfault hA afterA
      (cFirst ++ cGrouped ++ cPrelude ++ cMain ++ (cPrep ++ cWide)) tailAfterWide
      state sw d.val hcomp hcut (hSwLe.trans (hBillFits d hPick)) hStatePub hRuns

/-! ### Section 5. Concrete `WideErasureUseCm.reached` & Mask / Latch / Count Packaging -/

/-- Concrete Stage-3/4 post-erasure store package produced by `WideErasureUseCm.reached`,
automatically delivering `erased`, `hMask`, `hCount`, `hLatch`, and `hShape`! -/
structure WideErasureConcreteResult {N : ℕ} {valid : ℕ → T → Prop}
    (band : Store LiveDescendantRadixMaskCm.Live Cell)
    (source : Store WideMainDemandCm.Base Cell)
    (main : List (Record N))
    (wide narrow : List (PrivateCompletionDictionaryCm.ReachedTag valid))
    (firstReport : List Bool) (lower firstLo firstHi w M : ℕ) where
  erasure : Store WideQualifiedMaskCm.Port Cell
  eraseCost : ℕ
  mask : List Bool
  hMaskDef : mask = SuccessfulDescendantMaskCm.mask main
    (PrivateCompletionDictionaryCm.records (WideCompletionGateCm.qualified firstReport wide narrow))
    lower (FifthOwnRationalPopulation.rationalCutoff N)
  erased : WideErasureUseCm.block.Exec
    (WideQualifiedMaskCm.bank (WideQualifiedMaskCm.startRadix band w [] [])
      (WideErasureUseCm.initialRequests N lower source)
      (WideErasureUseCm.initialGate
        (PrivateCompletionDictionaryCm.records wide)
        (PrivateCompletionDictionaryCm.records narrow) firstReport) [])
    erasure eraseCost
  hActualMask : erasure WideQualifiedMaskCm.maskPort = bits mask
  hActualCount : erasure WideQualifiedMaskCm.countPort = Compact.bin (mask.count true)
  hLatch : erasure WidePeelFromErasureCm.latchSource =
    LaterBandTargetLatchCm.latch (LaterBandTargetLatchCm.missed firstReport)
  hMaskLen : mask.length = main.length

/-- Construct `WideErasureConcreteResult` directly from `WideErasureUseCm.reached`! -/
theorem buildWideErasure_latch
    (live : Store WideQualifiedMaskCm.Mask Cell)
    (requests : Store WideQualifiedMaskCm.Demand Cell)
    (wide narrow : List PrivateCompletionMaskCm.Certificate)
    (firstReport : List Bool) :
    WideQualifiedMaskCm.bank live requests
      (WideErasureUseCm.finalGate wide narrow firstReport) []
      WidePeelFromErasureCm.latchSource =
      LaterBandTargetLatchCm.latch (LaterBandTargetLatchCm.missed firstReport) := by
  rfl

def buildWideErasureConcrete {N : ℕ} {valid : ℕ → T → Prop}
    (band : Store LiveDescendantRadixMaskCm.Live Cell)
    (source : Store WideMainDemandCm.Base Cell)
    (main : List (Record N))
    (wide narrow : List (PrivateCompletionDictionaryCm.ReachedTag valid))
    (firstReport : List Bool) (lower firstLo firstHi w M : ℕ)
    (readMain : band (.inl (.inl CappedPrivateFirstBandCm.ledger)) =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main).reverse)
    (sourceMain : source CappedPrivateDescendantBatchCm.descendantPort =
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main).reverse)
    (ctx : width (BandLowerDependenciesCm.bounds lower (FifthOwnRationalPopulation.rationalCutoff N)) ≤ M)
    (count : main.length.size ≤ M)
    (fitRaw : ∀ r ∈ main, width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r) ≤ M ∧
      Survey.wr (HistoryDemandSurveyCm.mainKeys lower (FifthOwnRationalPopulation.rationalCutoff N) r) ≤ M ∧
      HistoryDemandSurveyCm.mainFee lower (FifthOwnRationalPopulation.rationalCutoff N) r ≤ M)
    (time : 30 ≤ M)
    (rowWidth : Survey.largest (CappedPrivateDescendantDemandCm.requests lower
      (FifthOwnRationalPopulation.rationalCutoff N) main) ≤ w)
    (numericWidth : w ≤ M)
    (keyFit : ∀ k ∈ PrivateRadixQueriesCm.keys (CappedPrivateDescendantDemandCm.requests lower
      (FifthOwnRationalPopulation.rationalCutoff N) main) 0, k < 2 ^ w)
    (ticketFit : (PrivateRadixQueriesCm.keys (CappedPrivateDescendantDemandCm.requests lower
      (FifthOwnRationalPopulation.rationalCutoff N) main) 0).length ≤ 2 ^ w)
    (certFit : ∀ c ∈ PrivateCompletionDictionaryCm.records
        (WideCompletionGateCm.qualified firstReport wide narrow),
      PrivateRadixQueriesCm.primeKey c.1 < 2 ^ w ∧
      width (PrivateCompletionDictionaryCm.record c) ≤ M) :
    WideErasureConcreteResult band source main wide narrow firstReport lower firstLo firstHi w M :=
  let hR := WideErasureUseCm.reached band source main wide narrow firstReport lower firstLo firstHi
    w M readMain sourceMain ctx count fitRaw time rowWidth numericWidth keyFit ticketFit certFit
  let last := Classical.choose hR
  let hSpec := Classical.choose_spec hR
  let hi := FifthOwnRationalPopulation.rationalCutoff N
  let certs := PrivateCompletionDictionaryCm.records
    (WideCompletionGateCm.qualified firstReport wide narrow)
  let req := CappedPrivateDescendantDemandCm.requests lower hi main
  let clean := SuccessfulDescendantMaskCm.mask main certs lower hi
  let requests := WideErasureUseCm.finalRequests lower source main
  let gate := WideErasureUseCm.finalGate
    (PrivateCompletionDictionaryCm.records wide)
    (PrivateCompletionDictionaryCm.records narrow) firstReport
  let out := WideQualifiedMaskCm.bank (SuccessfulDescendantMaskCm.result
    (WideQualifiedMaskCm.getLiveBase band
      (DescendantInstalledRadixMaskCm.output LiveDescendantRadixMaskCm.blank w last certs req))
    clean) requests gate []
  { erasure := out
    eraseCost := MainStockErasureRequestsCm.fee firstLo firstHi M main + 1 +
      WideCompletionGateCm.fee
        (PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records wide)).reverse
        (PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records narrow)).reverse
        firstReport + 1 +
      (WideQualifiedMaskCm.setupFee req certs + 1 +
        DescendantInstalledRadixMaskCm.fee w M certs req + 1 +
        SuccessfulDescendantMaskCm.qualifyFee
          (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main)
          (MainOutcomeBitsCm.flags main) (DescendantMaskCountCm.decisions certs req) M)
    mask := clean
    hMaskDef := rfl
    erased := hSpec.1
    hActualMask := hSpec.2.1
    hActualCount := hSpec.2.2
    hLatch := buildWideErasure_latch _ _ _ _ firstReport
    hMaskLen := by
      dsimp only [clean, SuccessfulDescendantMaskCm.mask, List.length_zipWith,
        MainOutcomeBitsCm.flags, List.length_map, DescendantMaskCountCm.decisions,
        CappedPrivateDescendantDemandCm.requests]
      simp }

end Wave3GConcreteGoldenWideExecBridgeCm

#print axioms Wave3GConcreteGoldenWideExecBridgeCm.encodeTree_prefix_inj
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.encodeTree_inj
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.encodeMainRecords_inj
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.decodeMainRecords_encode
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.extractRecordsFromWidePoolOut_embed
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.wide_ready_and_paid_eventual
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.wide_prefix_work_rate
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.toList_tapeOfList_eq_take
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.reader_read_take_ge_depth
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.bookOfAfterMain_spec
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.finishPort_directPort_inj
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.mWideOfPrep_end
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.mWideOfPrep_other
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.widePickCap_fits
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.receiptOfWideItem_signed
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.batch_receiptOfWideItem_signed
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.wideNarrowRoomCap_fits
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.wideDemandCap_fits
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.scan1_first_eq_none_of_nativeFault
#print axioms Wave3GConcreteGoldenWideExecBridgeCm.buildWideErasureConcrete
