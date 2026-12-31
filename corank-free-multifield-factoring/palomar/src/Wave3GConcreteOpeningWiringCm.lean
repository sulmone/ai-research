/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteProbeManySlotsCm
public import Wave3GConcreteSetupPhaseClosedCm
public import Wave3GConcreteSetupProbeAndSlotCm
public import Wave3GConcreteSetupReadersCm
public import Wave3GConcretePhaseChronologyCm
public import Wave3GConcreteAdmittedUnpackCm
public import Wave3GConcretePublicBudgetRoomCm
public import Wave3GConcretePrivCapCm
public import Wave3GAuxOneSlotAndProbeCm
public import CofinalMainPoolAdmissionCm
public import Wave3GOversampleCleanAdmissionCm
public import CofinalPrivateOversampleAdmissionCm
public import GroupedAuxFairCm
public import GroupedAuxReachedLawCm
public import GroupedAuxNumeralsCm
public import FreshAuxReachedLawCm
public import FreshAuxPaidPoolCm
public import AcceptedFieldArchiveCm
public import SharedProbeTablesCm
public import FixedCompactProbeBudgetCm
public import FreshProbeTapeCm
public import Wave3GProbeVisitRate
public import Wave3GFixedPrefix
public import Wave3GMainTerminalNorm
public import RetimedWideExecutionArithmeticCm
public import RetimedWideGeometryCm
public import RetimedMainFloorSharpRateCm
public import BitYGaussianTape
public import PhysicalRationalBits
import all BitYGaussianTape
import all PhysicalRationalBits
import all FreshAuxReachedLawCm
import all CofinalRetimedFieldLawCm
import all ReachedPublicBlockReaderCm
import all CofinalMainResidentReadCm

@[expose] public section

noncomputable section
namespace Wave3GConcreteOpeningWiringCm

open Filter Real
open FairStoppedSuffix FairStoppedSuffix.Reader
open CofinalIdealWinningFloorCm (Seeded Word readEvent)
open KalaiCompositeRow (Classes classEquiv)
open Wave3GPrivateTenCenteredVisit (raw)
open PrivateVirtualUniform (prob indicator)
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open NativeProbeRejectionTable (Bad)

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 800000

/-! ### 1. Pure reader & chronology helpers -/

theorem exactBits_readEvent_mean {B : Type*} (m : ℕ) (r : FairStoppedSuffix.Reader B)
    (test : B → Prop) (fits : r.depth ≤ m) :
    ((Wave3GAuxOneSlotAndProbeCm.exactBits m).bind fun bs =>
        .done (CofinalIdealWinningFloorCm.readEvent r test bs)).mean
        PrivateVirtualUniform.indicator =
      r.mean (fun b => PrivateVirtualUniform.indicator (test b)) :=
  Wave3GAuxOneSlotAndProbeCm.exactBits_readEvent_mean m r test fits

/-- If `r.depth ≤ fresh` and `r.read bits = some (a, rem)`, then `r` already
terminates with the same first component `a` on `bits.take fresh`. -/
theorem reader_read_take_fst {α : Type*} (r : FairStoppedSuffix.Reader α)
    (bits : List Bool) (fresh : ℕ) (a : α) (rem : List Bool)
    (hdepth : r.depth ≤ fresh) (hread : r.read bits = some (a, rem)) :
    ∃ rem', r.read (bits.take fresh) = some (a, rem') := by
  induction r generalizing bits fresh with
  | done a0 =>
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hread
    obtain ⟨rfl, rfl⟩ := hread
    exact ⟨bits.take fresh, rfl⟩
  | draw l r' ihl ihr =>
    cases fresh with
    | zero =>
      simp only [Reader.depth] at hdepth
      omega
    | succ fresh' =>
      cases bits with
      | nil => simp [Reader.read] at hread
      | cons b bs =>
        cases b with
        | false =>
          simp only [Reader.read, List.take_succ_cons] at hread ⊢
          exact ihl bs fresh' (by simp only [Reader.depth] at hdepth; omega) hread
        | true =>
          simp only [Reader.read, List.take_succ_cons] at hread ⊢
          exact ihr bs fresh' (by simp only [Reader.depth] at hdepth; omega) hread

/-- Appending extra coins to a terminating read appends them to the unread suffix. -/
theorem reader_read_append {α : Type*} (r : FairStoppedSuffix.Reader α)
    (u w : List Bool) (a : α) (v : List Bool)
    (hread : r.read u = some (a, v)) :
    r.read (u ++ w) = some (a, v ++ w) := by
  induction r generalizing u with
  | done a0 =>
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hread ⊢
    obtain ⟨rfl, rfl⟩ := hread
    exact ⟨rfl, rfl⟩
  | draw l r' ihl ihr =>
    cases u with
    | nil => simp [Reader.read] at hread
    | cons b bs =>
      cases b with
      | false =>
        simp only [Reader.read, List.cons_append] at hread ⊢
        exact ihl bs hread
      | true =>
        simp only [Reader.read, List.cons_append] at hread ⊢
        exact ihr bs hread

theorem reader_read_of_take {α : Type*} (r : FairStoppedSuffix.Reader α)
    (bits : List Bool) (fresh : ℕ) (a : α) (rem' : List Bool)
    (hread : r.read (bits.take fresh) = some (a, rem')) :
    r.read bits = some (a, rem' ++ bits.drop fresh) := by
  have h := reader_read_append r (bits.take fresh) (bits.drop fresh) a rem' hread
  rwa [List.take_append_drop] at h

/-! ### 2. Exact pool parameters & accepted-field projections -/

abbrev nMain (N : ℕ) : ℕ := Wave3GPrivateTenMainInputs.degree N - 2
abbrev MMain (N : ℕ) : ℕ := Wave3GPrivateTenMainInputs.fieldHeight N

abbrev nGrp (N : ℕ) : ℕ := Wave3GExactAuxDegree.degree N - 2
abbrev MGrp (N : ℕ) : ℕ := AuxiliaryPrintedScales.height Coppersmith.kappa_u N
abbrev auxCount (column : Parameters) (N : ℕ) : ℕ :=
  LatePrivateCutoffs.units (value column.auxiliaryCount) N
abbrev auxGroups (N : ℕ) : ℕ := GroupedAuxNumeralsCm.groups N

abbrev nWide (Bcol : ℚ) (N : ℕ) : ℕ :=
  ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate Bcol) N - 2
abbrev MWide (Bcol : ℚ) (N : ℕ) : ℕ :=
  AuxiliaryPrintedScales.height (RetimedWideGeometryCm.degreeRate Bcol) N

abbrev probeFuel (N : ℕ) : ℕ := FixedCompactProbeBudgetCm.fuel N

/-- Chronological per-group outcomes evaluated on a single grouped auxiliary group. -/
def groupOutcomes (N n : ℕ) [NeZero N] :
    Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients) →
      List (MainInternalChildLoop.Outcome N (RoughInitializedSetupPacket.Accepted n))
  | none => []
  | some ((Q, r), xs) =>
      xs.map (SharedRootDrawCm.result (N := N) (BitYSetup.Field.baseForm N n) Q r)

/-- Accepted grouped auxiliary records in the exact physical reverse-archive order
seen by `AcceptedFieldArchiveCm.accepted` and `SharedProbeTablesCm.field`. -/
def groupedAcceptedFields (N n : ℕ) [NeZero N]
    (gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) :
    List (RoughInitializedSetupPacket.Accepted n) :=
  AcceptedFieldArchiveCm.accepted ((gs.flatMap (groupOutcomes N n)).reverse)

/-- Single-slot Wide accepted record, if any. -/
def wideAcceptedField (N n : ℕ) [NeZero N] (out : Option FreshAuxReachedLawCm.Raw) :
    Option (RoughInitializedSetupPacket.Accepted n) :=
  match out with
  | none => none
  | some ((Q, r), xs) =>
      match SharedRootDrawCm.result (N := N) (BitYSetup.Field.baseForm N n) Q r xs with
      | .row leaf => some leaf
      | _ => none

theorem mem_accepted_iff {N n : ℕ}
    {os : List (MainInternalChildLoop.Outcome N (RoughInitializedSetupPacket.Accepted n))}
    {leaf : RoughInitializedSetupPacket.Accepted n} :
    leaf ∈ AcceptedFieldArchiveCm.accepted os ↔
      MainInternalChildLoop.Outcome.row leaf ∈ os := by
  unfold AcceptedFieldArchiveCm.accepted
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨o, ho, heq⟩
    cases o with
    | failed => cases heq
    | factor _ _ => cases heq
    | row a =>
      cases heq
      exact ho
  · intro ho
    exact ⟨.row leaf, ho, rfl⟩

theorem mem_groupedAcceptedFields_iff {N n : ℕ} [NeZero N]
    {gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))}
    {leaf : RoughInitializedSetupPacket.Accepted n} :
    leaf ∈ groupedAcceptedFields N n gs ↔
      ∃ Q r xs w, some ((Q, r), xs) ∈ gs ∧ w ∈ xs ∧
        SharedRootDrawCm.result (N := N) (BitYSetup.Field.baseForm N n) Q r w = .row leaf := by
  unfold groupedAcceptedFields
  rw [mem_accepted_iff, List.mem_reverse, List.mem_flatMap]
  constructor
  · rintro ⟨g, hg, hmem⟩
    cases g with
    | none => simp [groupOutcomes] at hmem
    | some pair =>
      rcases pair with ⟨⟨Q, r⟩, xs⟩
      simp only [groupOutcomes, List.mem_map] at hmem
      obtain ⟨w, hw, hres⟩ := hmem
      exact ⟨Q, r, xs, w, hg, hw, hres⟩
  · rintro ⟨Q, r, xs, w, hg, hw, hres⟩
    refine ⟨some ((Q, r), xs), hg, ?_⟩
    simp only [groupOutcomes, List.mem_map]
    exact ⟨w, hw, hres⟩

theorem groupedAcceptedFields_ne_nil_iff {N n : ℕ} [NeZero N]
    (gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) :
    groupedAcceptedFields N n gs ≠ [] ↔
      Wave3GAuxOneSlotAndProbeCm.groupedPoolAccepted N n gs := by
  constructor
  · intro hne
    cases h : groupedAcceptedFields N n gs with
    | nil => exact (hne h).elim
    | cons a0 _ =>
      have hmem : a0 ∈ groupedAcceptedFields N n gs := by simp [h]
      obtain ⟨Q, r, xs, w, hg, hw, hres⟩ := mem_groupedAcceptedFields_iff.mp hmem
      exact ⟨some ((Q, r), xs), hg, Q, r, xs, w, rfl, hw, a0, hres⟩
  · rintro ⟨g, hg, Q, r, xs, w, rfl, hw, leaf, hres⟩
    have hmem : leaf ∈ groupedAcceptedFields N n gs :=
      mem_groupedAcceptedFields_iff.mpr ⟨Q, r, xs, w, hg, hw, hres⟩
    intro hnil
    rw [hnil] at hmem
    cases hmem

theorem wideAcceptedField_isSome_iff {N n : ℕ} [NeZero N]
    (out : Option FreshAuxReachedLawCm.Raw) :
    (wideAcceptedField N n out).isSome = true ↔
      Wave3GAuxOneSlotAndProbeCm.slotAccepted N n out := by
  cases out with
  | none =>
    simp [wideAcceptedField, Wave3GAuxOneSlotAndProbeCm.slotAccepted]
  | some pair =>
    rcases pair with ⟨⟨Q, r⟩, xs⟩
    simp only [wideAcceptedField]
    cases hres : SharedRootDrawCm.result (N := N) (BitYSetup.Field.baseForm N n) Q r xs with
    | failed =>
      simp [Wave3GAuxOneSlotAndProbeCm.slotAccepted, hres]
    | factor d safe =>
      simp [Wave3GAuxOneSlotAndProbeCm.slotAccepted, hres]
    | row leaf =>
      simp only [Option.isSome_some, true_iff]
      exact ⟨leaf, Q, r, xs, rfl, hres⟩

/-! ### 3. Sequential coin readers & 6-part setup fault predicate -/

def pfxScreens (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] {rawLen : ℕ}
    (y : Classes u v × (Fin rawLen → Classes u v)) :
    Reader CofinalIdealPrivatePrefixCm.Result :=
  CofinalIdealPrivatePrefixCm.screens rh
    (Link1AcceptedClosure.production_character_grh grh)
    (classEquiv.symm y.1) (fun i => classEquiv.symm (y.2 i))
    CofinalPrivateHistoryPlanCm.empty

def rMainPool (N : ℕ) [NeZero N] (Bcol : ℚ) :
    Reader (Option CofinalRetimedFieldLawCm.Raw) :=
  CofinalMainPoolAdmissionCm.field N (nMain N) 1 Bcol

def rMainProbe (N : ℕ) (outMain : Option CofinalRetimedFieldLawCm.Raw) :
    Reader (Option (List Bool)) :=
  match outMain with
  | some _ =>
      (Wave3GAuxOneSlotAndProbeCm.exactBits (probeFuel N)).bind fun word => .done (some word)
  | none => .done none

def rGroupedPool (column : Parameters) (N : ℕ) [NeZero N] :
    Reader (List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) :=
  FreshAuxPaidPoolCm.pool
    (GroupedAuxFairCm.group N (MGrp N) (nGrp N) (auxCount column N))
    (auxGroups N)

def rGroupedProbe (N : ℕ) [NeZero N]
    (gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) :
    Reader (Option (List Bool)) :=
  match groupedAcceptedFields N (nGrp N) gs with
  | [] => .done none
  | _ :: _ =>
      (Wave3GAuxOneSlotAndProbeCm.exactBits (probeFuel N)).bind fun word => .done (some word)

def rWidePool (Bcol : ℚ) (N : ℕ) [NeZero N] :
    Reader (Option FreshAuxReachedLawCm.Raw) :=
  FreshAuxReachedLawCm.reader N (MWide Bcol N) (nWide Bcol N)

def rWideProbe (Bcol : ℚ) (N : ℕ) [NeZero N] (outWide : Option FreshAuxReachedLawCm.Raw) :
    Reader (Option (List Bool)) :=
  match wideAcceptedField N (nWide Bcol N) outWide with
  | none => .done none
  | some _ =>
      (Wave3GAuxOneSlotAndProbeCm.exactBits (probeFuel N)).bind fun word => .done (some word)

/-- Generic prefix wrapper placing `tailPfx` immediately after `pfxScreens` and `rMainPool`. -/
def pfxOfTail (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (Bcol : ℚ) {rawLen : ℕ} {C : Type}
    (tailPfx : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
      Reader C)
    (y : Classes u v × (Fin rawLen → Classes u v)) :
    Reader ((CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × C) :=
  (pfxScreens rh grh y).bind fun res =>
    (rMainPool (u * v) Bcol).bind fun outMain =>
      (tailPfx (res, outMain)).bind fun c => .done ((res, outMain), c)

def tailMainProbe :
    CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw → Reader Unit :=
  fun _ => .done ()

def tailGroupedPool (N : ℕ) :
    CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
      Reader (Option (List Bool)) :=
  fun p => rMainProbe N p.2

def tailGroupedProbe (column : Parameters) (N : ℕ) [NeZero N] :
    CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
      Reader (Option (List Bool) ×
        List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) :=
  fun p =>
    (rMainProbe N p.2).bind fun wMain =>
      (rGroupedPool column N).bind fun gs => .done (wMain, gs)

def tailWidePool (column : Parameters) (N : ℕ) [NeZero N] :
    CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
      Reader ((Option (List Bool) ×
        List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) ×
          Option (List Bool)) :=
  fun p =>
    (tailGroupedProbe column N p).bind fun c4 =>
      (rGroupedProbe N c4.2).bind fun wGrp => .done (c4, wGrp)

def tailWideProbe (column : Parameters) (N : ℕ) [NeZero N] :
    CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
      Reader (((Option (List Bool) ×
        List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) ×
          Option (List Bool)) × Option FreshAuxReachedLawCm.Raw) :=
  fun p =>
    (tailWidePool column N p).bind fun c5 =>
      (rWidePool (B column) N).bind fun outWide => .done (c5, outWide)

def tailAfterSetup (column : Parameters) (N : ℕ) [NeZero N] :
    CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
      Reader ((((Option (List Bool) ×
        List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) ×
          Option (List Bool)) × Option FreshAuxReachedLawCm.Raw) × Option (List Bool)) :=
  fun p =>
    (tailWideProbe column N p).bind fun c6 =>
      (rWideProbe (B column) N c6.2).bind fun wWide => .done (c6, wWide)

abbrev pfxMainProbe (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) {rawLen : ℕ} :=
  pfxOfTail (u := u) (v := v) (rawLen := rawLen) rh grh (B column) tailMainProbe

abbrev pfxGroupedPool (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) {rawLen : ℕ} :=
  pfxOfTail (u := u) (v := v) (rawLen := rawLen) rh grh (B column) (tailGroupedPool (u * v))

abbrev pfxGroupedProbe (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) {rawLen : ℕ} :=
  pfxOfTail (u := u) (v := v) (rawLen := rawLen) rh grh (B column)
    (tailGroupedProbe column (u * v))

abbrev pfxWidePool (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) {rawLen : ℕ} :=
  pfxOfTail (u := u) (v := v) (rawLen := rawLen) rh grh (B column)
    (tailWidePool column (u * v))

abbrev pfxWideProbe (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) {rawLen : ℕ} :=
  pfxOfTail (u := u) (v := v) (rawLen := rawLen) rh grh (B column)
    (tailWideProbe column (u * v))

abbrev pfxAfterSetup (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) {rawLen : ℕ} :=
  pfxOfTail (u := u) (v := v) (rawLen := rawLen) rh grh (B column)
    (tailAfterSetup column (u * v))

/-- Fault condition for Main probe on `(outMain, optWord)`. -/
def badMainProbe (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (N : ℕ) (outMain : Option CofinalRetimedFieldLawCm.Raw)
    (optWord : Option (List Bool)) : Prop :=
  let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
  match outMain, optWord with
  | some rawAcc, some word =>
      ∃ (hodd : Odd N) (hM4 : 4 ≤ MMain N)
        (hQ : rawAcc.1.1 ∈ FifthIncoming.fieldPrimes (MMain N))
        (hr : rawAcc.1.2 ∈ FifthIncoming.offsets (MMain N)),
        let P : FieldSlot 0 → Proposal N (nMain N) :=
          fun _ => Wave3GConcreteProbeManySlotsCm.proposalOfDraw hodd hM4 hQ hr rawAcc.2
        (∀ i t, ((P i).form t).natAbs ≤ N) ∧
          readEvent (FreshProbeTapeCm.reader P ok)
            (Bad (LateUniformProbeFamily.Good P)) word
  | _, _ => False

/-- Fault condition for GroupedAux probe on `(gs, optWord)`. -/
def badGroupedProbe (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column : Parameters) (N : ℕ) [NeZero N]
    (gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients)))
    (optWord : Option (List Bool)) : Prop :=
  let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
  match groupedAcceptedFields N (nGrp N) gs, optWord with
  | a0 :: aTail, some word =>
      let m := aTail.length
      let recAt : FieldSlot m → RoughInitializedSetupPacket.Accepted (nGrp N) :=
        SharedProbeTablesCm.field (a0, aTail) rfl
      m ≤ auxGroups N * auxCount column N ∧
        ∃ (hodd : Odd N) (hM4 : 4 ≤ MGrp N)
          (hQ : ∀ i : FieldSlot m, (recAt i).Q ∈ FifthIncoming.fieldPrimes (MGrp N))
          (hr : ∀ i : FieldSlot m, (recAt i).r ∈ FifthIncoming.offsets (MGrp N)),
          let P : FieldSlot m → Proposal N (nGrp N) :=
            fun i => Wave3GConcreteProbeManySlotsCm.proposalOfDraw hodd hM4
              (hQ i) (hr i) (recAt i).coefficients
          (∀ i t, ((P i).form t).natAbs ≤ N) ∧
            readEvent (FreshProbeTapeCm.reader P ok)
              (Bad (LateUniformProbeFamily.Good P)) word
  | _, _ => False

/-- Fault condition for Wide probe on `(outWide, optWord)`. -/
def badWideProbe (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (Bcol : ℚ) (N : ℕ) [NeZero N]
    (outWide : Option FreshAuxReachedLawCm.Raw)
    (optWord : Option (List Bool)) : Prop :=
  let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
  match wideAcceptedField N (nWide Bcol N) outWide, optWord with
  | some leaf, some word =>
      ∃ (hodd : Odd N) (hM4 : 4 ≤ MWide Bcol N)
        (hQ : leaf.Q ∈ FifthIncoming.fieldPrimes (MWide Bcol N))
        (hr : leaf.r ∈ FifthIncoming.offsets (MWide Bcol N)),
        let P : FieldSlot 0 → Proposal N (nWide Bcol N) :=
          fun _ => Wave3GConcreteProbeManySlotsCm.proposalOfDraw hodd hM4 hQ hr leaf.coefficients
        (∀ i t, ((P i).form t).natAbs ≤ N) ∧
          readEvent (FreshProbeTapeCm.reader P ok)
            (Bad (LateUniformProbeFamily.Good P)) word
  | _, _ => False

/-- Sub-stage 2: Main fixed-horizon probe fault event. -/
def eMainProbe (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (Bpriv ζpriv : ℚ) (before fresh : ℕ)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)) : Prop :=
  Wave3GConcreteSetupPhaseClosedCm.subStageBad
    (pfxMainProbe rh grh column)
    (fun _ a => rMainProbe (u * v) a.1.2)
    (fun _ _ => True)
    (fun _ a w => badMainProbe rh grh (u * v) a.1.2 w)
    x

/-- Sub-stage 3: GroupedAux pool fault event. -/
def eGroupedPool (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (Bpriv ζpriv : ℚ) (before fresh : ℕ)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)) : Prop :=
  Wave3GConcreteSetupPhaseClosedCm.subStageBad
    (pfxGroupedPool rh grh column)
    (fun _ _ => rGroupedPool column (u * v))
    (fun _ _ => True)
    (fun _ _ gs => ¬ Wave3GAuxOneSlotAndProbeCm.groupedPoolAccepted (u * v) (nGrp (u * v)) gs)
    x

/-- Sub-stage 4: GroupedAux fixed-horizon probe fault event. -/
def eGroupedProbe (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (Bpriv ζpriv : ℚ) (before fresh : ℕ)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)) : Prop :=
  Wave3GConcreteSetupPhaseClosedCm.subStageBad
    (pfxGroupedProbe rh grh column)
    (fun _ a => rGroupedProbe (u * v) a.2.2)
    (fun _ _ => True)
    (fun _ a w => badGroupedProbe rh grh column (u * v) a.2.2 w)
    x

/-- Sub-stage 5: Wide pool fault event. -/
def eWidePool (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (Bpriv ζpriv : ℚ) (before fresh : ℕ)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)) : Prop :=
  Wave3GConcreteSetupPhaseClosedCm.subStageBad
    (pfxWidePool rh grh column)
    (fun _ _ => rWidePool (B column) (u * v))
    (fun _ _ => True)
    (fun _ _ outWide =>
      ¬ Wave3GAuxOneSlotAndProbeCm.slotAccepted (u * v) (nWide (B column) (u * v)) outWide)
    x

/-- Sub-stage 6: Wide fixed-horizon probe fault event. -/
def eWideProbe (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (Bpriv ζpriv : ℚ) (before fresh : ℕ)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)) : Prop :=
  Wave3GConcreteSetupPhaseClosedCm.subStageBad
    (pfxWideProbe rh grh column)
    (fun _ a => rWideProbe (B column) (u * v) a.2.2)
    (fun _ _ => True)
    (fun _ a w => badWideProbe rh grh (B column) (u * v) a.2.2 w)
    x

/-- The full six-part concrete setup fault predicate on the sequential coin stream. -/
def setupBad (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) (Bpriv ζpriv : ℚ) (before fresh : ℕ)
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh)) : Prop :=
  Wave3GConcreteSetupPhaseClosedCm.setupFaultOf
    (Wave3GConcreteSetupPhaseClosedCm.eMainPool rh
      (Link1AcceptedClosure.production_character_grh grh) Bpriv ζpriv (B column) before fresh)
    (eMainProbe rh grh column Bpriv ζpriv before fresh)
    (eGroupedPool rh grh column Bpriv ζpriv before fresh)
    (eGroupedProbe rh grh column Bpriv ζpriv before fresh)
    (eWidePool rh grh column Bpriv ζpriv before fresh)
    (eWideProbe rh grh column Bpriv ζpriv before fresh)
    x

/-! ### 4. Conditioning on `admit` after `screens` + `rMainPool` -/

private theorem postMain_subStage_bound
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (Bcol Bpriv ζpriv : ℚ) (before fresh : ℕ)
    (excl : PhysicalRootedLaw.Tape → Wave3GPrivateTenMask.Mask (u * v))
    (mask : List Bool → Wave3GPrivateTenMask.Mask (u * v))
    (hmask : mask = CofinalMainPoolAdmissionCm.onWord (N := u * v) (n := nMain (u * v))
      (fields := 1) Bcol excl)
    {C B_out : Type}
    (tailPfx : CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw →
      Reader C)
    (step : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × C →
      Reader B_out)
    (badB : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × C →
      B_out → Prop)
    (price : ℝ) (hprice : 0 ≤ price)
    (kTail kStep : ℕ)
    (hscreensFits : ∀ y : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v),
      (pfxScreens rh grh y).depth ≤ before)
    (hfieldFits : (rMainPool (u * v) Bcol).depth ≤ fresh)
    (htailDepth : ∀ p, (tailPfx p).depth ≤ kTail)
    (hstepDepth : ∀ a, (step a).depth ≤ kStep)
    (hbudget : (rMainPool (u * v) Bcol).depth + kTail + kStep ≤ fresh)
    (hpaid : ∀ a, (step a).mean (fun b => indicator (badB a b)) ≤ price) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg Bpriv ζpriv before fresh mask
    prob (fun x => admit x ∧
      Wave3GConcreteSetupPhaseClosedCm.subStageBad
        (pfxOfTail rh grh Bcol tailPfx) (fun _ a => step a) (fun _ _ => True)
        (fun _ a b => badB a b) x) ≤
      price * prob admit := by
  intro cg admit
  let pfx := pfxOfTail (u := u) (v := v) (rawLen := raw (u * v) Bpriv ζpriv) rh grh Bcol tailPfx
  let admitA : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v) →
      (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × C → Prop :=
    fun y a =>
      CofinalPrivateOversampleAdmissionCm.hit Bpriv ζpriv
        (match a.1.2 with
          | some sample => excl ⟨sample.1, sample.2⟩
          | none => fun _ _ => False)
        (Fin.cons y.1 y.2)
  have hpfx_depth : ∀ y, (pfx y).depth ≤ before + ((rMainPool (u * v) Bcol).depth + kTail) := by
    intro y
    dsimp only [pfx, pfxOfTail]
    have h1 : ∀ p, ((tailPfx p).bind fun c => .done (p, c)).depth ≤ kTail := by
      intro p
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact htailDepth p
    have h2 : ∀ res, ((rMainPool (u * v) Bcol).bind fun outMain =>
        (tailPfx (res, outMain)).bind fun c => .done ((res, outMain), c)).depth ≤
        (rMainPool (u * v) Bcol).depth + kTail :=
      fun res => Wave3GConcretePhaseChronologyCm.reader_depth_bind _ _ kTail (fun outMain => h1 (res, outMain))
    have h3 := Wave3GConcretePhaseChronologyCm.reader_depth_bind (pfxScreens rh grh y) _
      ((rMainPool (u * v) Bcol).depth + kTail) h2
    have hs := hscreensFits y
    omega
  have beforeFits : ∀ y, (pfx y).depth ≤ before + fresh := by
    intro y
    have h := hpfx_depth y
    omega
  have combinedFits : ∀ y,
      ((pfx y).bind fun a => (step a).bind fun b =>
        .done (admitA y a ∧ badB a b)).depth ≤ before + fresh := by
    intro y
    have h1 : ∀ a, ((step a).bind fun b => .done (admitA y a ∧ badB a b)).depth ≤ kStep := by
      intro a
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact hstepDepth a
    have h2 := Wave3GConcretePhaseChronologyCm.reader_depth_bind (pfx y) _ kStep h1
    have h3 := hpfx_depth y
    omega
  have hpfx_unpack : ∀ (y : Classes u v × (Fin (raw (u * v) Bpriv ζpriv) → Classes u v))
      (bits mid : List Bool)
      (a : (CofinalIdealPrivatePrefixCm.Result × Option CofinalRetimedFieldLawCm.Raw) × C),
      (pfx y).read bits = some (a, mid) →
      ∃ afterA afterMainPool,
        (pfxScreens rh grh y).read bits = some (a.1.1, afterA) ∧
        (rMainPool (u * v) Bcol).read afterA = some (a.1.2, afterMainPool) ∧
        (tailPfx a.1).read afterMainPool = some (a.2, mid) := by
    intro y bits mid a hread
    dsimp only [pfx, pfxOfTail] at hread
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hread
    obtain ⟨res, afterA, hs, hrest1⟩ := hread
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hrest1
    obtain ⟨outMain, afterMainPool, hm, hrest2⟩ := hrest1
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hrest2
    obtain ⟨c, mid', ht, hdone⟩ := hrest2
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hdone
    obtain ⟨rfl, rfl⟩ := hdone
    exact ⟨afterA, afterMainPool, hs, hm, ht⟩
  have hmask_eval : ∀ (afterA afterMainPool : List Bool)
      (outMain : Option CofinalRetimedFieldLawCm.Raw),
      (rMainPool (u * v) Bcol).read afterA = some (outMain, afterMainPool) →
      mask (afterA.take fresh) =
        (match outMain with
          | some sample => excl ⟨sample.1, sample.2⟩
          | none => fun _ _ => False) := by
    intro afterA afterMainPool outMain hm
    obtain ⟨rem', htake⟩ := reader_read_take_fst (rMainPool (u * v) Bcol) afterA fresh
      outMain afterMainPool hfieldFits hm
    rw [hmask]
    unfold CofinalMainPoolAdmissionCm.onWord
    change (match (rMainPool (u * v) Bcol).read (afterA.take fresh) with
      | some (some sample, _) => excl ⟨sample.1, sample.2⟩
      | _ => fun _ _ => False) = _
    rw [htake]
    cases outMain <;> rfl
  have admitCover : ∀ x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh),
      readEvent (pfx (x.1, x.2.1)) (admitA (x.1, x.2.1)) (List.ofFn x.2.2) → admit x := by
    intro x ⟨a, mid, hread, hadmA⟩
    obtain ⟨afterA, afterMainPool, hs, hm, _⟩ := hpfx_unpack (x.1, x.2.1) (List.ofFn x.2.2) mid a hread
    have hmeq := hmask_eval afterA afterMainPool a.1.2 hm
    refine ⟨a.1.1, afterA, hs, ?_⟩
    rw [hmeq]
    exact hadmA
  have faultCover : ∀ x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh),
      admit x →
      Wave3GConcreteSetupPhaseClosedCm.subStageBad
        pfx (fun _ a => step a) (fun _ _ => True) (fun _ a b => badB a b) x →
      readEvent
        ((pfx (x.1, x.2.1)).bind fun a => (step a).bind fun b =>
          .done (admitA (x.1, x.2.1) a ∧ badB a b))
        (fun p => p) (List.ofFn x.2.2) := by
    intro x hadm hsub
    unfold Wave3GConcreteSetupPhaseClosedCm.subStageBad at hsub
    rw [Wave3GConcretePhaseChronologyCm.readEvent_bind_done] at hsub ⊢
    obtain ⟨a, mid, b, rest, hread, hstep, _, hbad⟩ := hsub
    obtain ⟨afterA, afterMainPool, hs, hm, _⟩ := hpfx_unpack (x.1, x.2.1) (List.ofFn x.2.2) mid a hread
    obtain ⟨res', afterA', hs', hhit⟩ := hadm
    have hsame : (a.1.1, afterA) = (res', afterA') := by
      have : some (a.1.1, afterA) = some (res', afterA') := hs.symm.trans hs'
      exact Option.some.inj this
    obtain ⟨_, rfl⟩ := Prod.mk.inj hsame
    have hmeq := hmask_eval afterA afterMainPool a.1.2 hm
    rw [hmeq] at hhit
    exact ⟨a, mid, b, rest, hread, hstep, hhit, hbad⟩
  exact Wave3GSetupLossCm.conditional_stage_seeded pfx (fun _ a => step a) admitA
    (fun _ a b => badB a b) admit
    (Wave3GConcreteSetupPhaseClosedCm.subStageBad pfx (fun _ a => step a)
      (fun _ _ => True) (fun _ a b => badB a b))
    price hprice beforeFits combinedFits admitCover faultCover (fun _ a _ => hpaid a)

/-! ### 5. Structural depth bounds for pools & probe readers -/

private theorem address_depth_le (N M : ℕ) [NeZero N] (hMN : M ≤ N) :
    (FreshAddressTapeCm.reader N M).depth ≤ N.size ^ 4 + N.size ^ 3 := by
  obtain ⟨w, o, hlen, hread⟩ := Wave3GFixedPrefix.deepest (FreshAddressTapeCm.reader N M)
  obtain ⟨used, hsplit, hcap, _⟩ := FreshAddressTapeCm.address_exec hread
  rw [List.append_nil] at hsplit
  subst hsplit
  have h1 : w.length ≤ FreshAddressTapeCm.cap N M := hcap
  rw [hlen] at h1
  exact h1.trans (PhysicalRationalBits.bitCap_bound hMN)

private theorem vectorReader_depth_le {σ N d : ℕ}
    (hpos : 0 < N) (h64 : 64 ≤ N.size) (hd : d ≤ N.size)
    (hrad : FiniteGaussianCost.radius σ N.size ≤ N) :
    (RoughDyadicCoefficientCursor.vectorReader σ N.size d).depth ≤ 18 * N.size ^ 37 := by
  obtain ⟨w, xs, hlen, hread⟩ :=
    Wave3GFixedPrefix.deepest (RoughDyadicCoefficientCursor.vectorReader σ N.size d)
  rw [RoughDyadicCoefficientCursor.read_eq] at hread
  obtain ⟨⟨u, hsplit, hu⟩, _, _⟩ := BitYGaussian.vector_out hread
  rw [List.append_nil] at hsplit
  subst hsplit
  rw [hlen] at hu
  have h2N : (2 * N).size ≤ N.size + 1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have := Nat.lt_size_self N
    omega
  have hrw : RoughDyadicCoefficientCursor.rankWidth σ N.size ≤ N.size + 1 := by
    unfold RoughDyadicCoefficientCursor.rankWidth
    exact (Nat.size_le_size (Nat.mul_le_mul_left 2 hrad)).trans h2N
  have hsz1 : 1 ≤ N.size ^ 12 := Nat.one_le_pow _ _ (by omega)
  have hsz12 : N.size ≤ N.size ^ 12 := Nat.le_self_pow (by decide) _
  have hcap : BitYGaussian.cap σ N.size ≤ 18 * N.size ^ 12 := by
    unfold BitYGaussian.cap DyadicCoefficientDraw.bits
    omega
  calc (RoughDyadicCoefficientCursor.vectorReader σ N.size d).depth
      ≤ d * (N.size ^ 24 * BitYGaussian.cap σ N.size) := hu
    _ ≤ N.size * (N.size ^ 24 * (18 * N.size ^ 12)) :=
        Nat.mul_le_mul hd (Nat.mul_le_mul_left _ hcap)
    _ = 18 * N.size ^ 37 := by ring

private theorem pool_depth_le {α : Type} (slot : Reader α) (m : ℕ) :
    (FreshAuxPaidPoolCm.pool slot m).depth ≤ m * slot.depth := by
  induction m with
  | zero => simp [FreshAuxPaidPoolCm.pool, Reader.depth]
  | succ m ih =>
    unfold FreshAuxPaidPoolCm.pool
    have h1 := Wave3GConcretePhaseChronologyCm.reader_depth_bind slot
      (fun a => (FreshAuxPaidPoolCm.pool slot m).bind fun rest => .done (a :: rest))
      (m * slot.depth) (fun a => by
        rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
        exact ih)
    calc _ ≤ slot.depth + m * slot.depth := h1
      _ = (m + 1) * slot.depth := by ring

private theorem rMainPool_depth_le (N : ℕ) [NeZero N] (Bcol : ℚ)
    (hpos : 0 < N) (h64 : 64 ≤ N.size) (hdim : nMain N + 2 ≤ N.size)
    (hrad : FiniteGaussianCost.radius (RetimedMainExactSetupCm.sigma N Bcol) N.size ≤ MMain N) :
    (rMainPool N Bcol).depth ≤ 20 * N.size ^ 37 := by
  have hMN : MMain N ≤ N :=
    RetimedWideExecutionArithmeticCm.heightLe Wave3GPrivateTenMainInputs.δ hpos
  have haddr := address_depth_le N (MMain N) hMN
  have hpow4 : N.size ^ 4 ≤ N.size ^ 37 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow3 : N.size ^ 3 ≤ N.size ^ 37 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold rMainPool CofinalMainPoolAdmissionCm.field CofinalMainPoolLawCm.selectReader
  refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind _ _ (18 * N.size ^ 37) ?_).trans ?_
  · intro out
    cases out with
    | failed => simp [Reader.depth]
    | factor _ _ => simp [Reader.depth]
    | row pair =>
      rcases pair with ⟨Q, r⟩
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      refine (pool_depth_le _ 1).trans ?_
      rw [one_mul]
      unfold RetimedMainNoiseSlotCm.reader
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact vectorReader_depth_le hpos h64 hdim (hrad.trans hMN)
  · change (FreshAddressTapeCm.reader N (MMain N)).depth + 18 * N.size ^ 37 ≤ 20 * N.size ^ 37
    omega

private theorem rWidePool_depth_le (Bcol : ℚ) (N : ℕ) [NeZero N]
    (hpos : 0 < N) (h64 : 64 ≤ N.size) (hdim : nWide Bcol N + 2 ≤ N.size)
    (hrad : FiniteGaussianCost.radius (SharedRootDrawCm.noise N) N.size ≤ N) :
    (rWidePool Bcol N).depth ≤ 20 * N.size ^ 37 := by
  have hMN : MWide Bcol N ≤ N :=
    RetimedWideExecutionArithmeticCm.heightLe (RetimedWideGeometryCm.degreeRate Bcol) hpos
  have haddr := address_depth_le N (MWide Bcol N) hMN
  have hpow4 : N.size ^ 4 ≤ N.size ^ 37 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow3 : N.size ^ 3 ≤ N.size ^ 37 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold rWidePool FreshAuxReachedLawCm.reader
  refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind _ _ (18 * N.size ^ 37) ?_).trans ?_
  · intro out
    cases out with
    | failed => simp [Reader.depth]
    | factor _ _ => simp [Reader.depth]
    | row pair =>
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact vectorReader_depth_le hpos h64 hdim hrad
  · omega

private theorem rGroupedPool_depth_le (column : Parameters) (N : ℕ) [NeZero N]
    (hpos : 0 < N) (h64 : 64 ≤ N.size) (hdim : nGrp N + 2 ≤ N.size)
    (hrad : FiniteGaussianCost.radius (SharedRootDrawCm.noise N) N.size ≤ N) :
    (rGroupedPool column N).depth ≤ 160 * N.size ^ 38 * (auxCount column N + 1) := by
  have hMN : MGrp N ≤ N :=
    RetimedWideExecutionArithmeticCm.heightLe Coppersmith.kappa_u hpos
  have haddr := address_depth_le N (MGrp N) hMN
  have hpow4 : N.size ^ 4 ≤ N.size ^ 37 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow3 : N.size ^ 3 ≤ N.size ^ 37 := Nat.pow_le_pow_right (by omega) (by decide)
  have hgrp : (GroupedAuxFairCm.group N (MGrp N) (nGrp N) (auxCount column N)).depth ≤
      20 * N.size ^ 37 * (auxCount column N + 1) := by
    unfold GroupedAuxFairCm.group
    refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind _ _
      (auxCount column N * (18 * N.size ^ 37)) ?_).trans ?_
    · intro out
      cases out with
      | failed => simp [Reader.depth]
      | factor _ _ => simp [Reader.depth]
      | row a =>
        rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
        refine (pool_depth_le _ (auxCount column N)).trans ?_
        exact Nat.mul_le_mul_left _ (vectorReader_depth_le hpos h64 hdim hrad)
    · have ha : (FreshAddressTapeCm.reader N (MGrp N)).depth ≤ 2 * N.size ^ 37 := by omega
      calc (FreshAddressTapeCm.reader N (MGrp N)).depth +
            auxCount column N * (18 * N.size ^ 37)
          ≤ 2 * N.size ^ 37 + auxCount column N * (20 * N.size ^ 37) :=
            Nat.add_le_add ha (Nat.mul_le_mul_left _ (by omega))
        _ ≤ 20 * N.size ^ 37 + auxCount column N * (20 * N.size ^ 37) :=
            Nat.add_le_add_right (by omega) _
        _ = 20 * N.size ^ 37 * (auxCount column N + 1) := by ring
  unfold rGroupedPool auxGroups GroupedAuxNumeralsCm.groups
  refine (pool_depth_le _ (8 * N.size)).trans ?_
  calc 8 * N.size * (GroupedAuxFairCm.group N (MGrp N) (nGrp N) (auxCount column N)).depth
      ≤ 8 * N.size * (20 * N.size ^ 37 * (auxCount column N + 1)) :=
        Nat.mul_le_mul_left _ hgrp
    _ = 160 * N.size ^ 38 * (auxCount column N + 1) := by ring

private theorem rMainProbe_depth_le (N : ℕ) (outMain : Option CofinalRetimedFieldLawCm.Raw) :
    (rMainProbe N outMain).depth ≤ probeFuel N := by
  cases outMain with
  | none => simp [rMainProbe, Reader.depth]
  | some _ =>
    simp only [rMainProbe, Wave3GConcretePhaseChronologyCm.reader_depth_bind_done,
      Wave3GAuxOneSlotAndProbeCm.exactBits_depth, le_rfl]

private theorem rGroupedProbe_depth_le (N : ℕ) [NeZero N]
    (gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) :
    (rGroupedProbe N gs).depth ≤ probeFuel N := by
  unfold rGroupedProbe
  cases groupedAcceptedFields N (nGrp N) gs with
  | nil => simp [Reader.depth]
  | cons _ _ =>
    simp only [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done,
      Wave3GAuxOneSlotAndProbeCm.exactBits_depth, le_rfl]

private theorem rWideProbe_depth_le (Bcol : ℚ) (N : ℕ) [NeZero N]
    (outWide : Option FreshAuxReachedLawCm.Raw) :
    (rWideProbe Bcol N outWide).depth ≤ probeFuel N := by
  unfold rWideProbe
  cases wideAcceptedField N (nWide Bcol N) outWide with
  | none => simp [Reader.depth]
  | some _ =>
    simp only [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done,
      Wave3GAuxOneSlotAndProbeCm.exactBits_depth, le_rfl]

/-- Total deterministic upper bound on coins consumed across all 6 setup sub-stages. -/
def setupCoinsCap (count N : ℕ) : ℕ :=
  20 * N.size ^ 37 + probeFuel N + 160 * N.size ^ 38 * (count + 1) +
    probeFuel N + 20 * N.size ^ 37 + probeFuel N

private theorem kalai_word_depth (k : ℕ) : (FairKalaiIndex.word k).depth = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 : ((FairKalaiIndex.word k).bind
        fun x : KalaiExactCoin.Word k => done (α := KalaiExactCoin.Word (k + 1)) (false, x)).depth =
        (FairKalaiIndex.word k).depth :=
      Wave3GConcretePhaseChronologyCm.reader_depth_bind_done (FairKalaiIndex.word k)
        (fun x : KalaiExactCoin.Word k => ((false, x) : KalaiExactCoin.Word (k + 1)))
    have h1 : ((FairKalaiIndex.word k).bind
        fun x : KalaiExactCoin.Word k => done (α := KalaiExactCoin.Word (k + 1)) (true, x)).depth =
        (FairKalaiIndex.word k).depth :=
      Wave3GConcretePhaseChronologyCm.reader_depth_bind_done (FairKalaiIndex.word k)
        (fun x : KalaiExactCoin.Word k => ((true, x) : KalaiExactCoin.Word (k + 1)))
    change max ((FairKalaiIndex.word k).bind
        fun x : KalaiExactCoin.Word k => done (α := KalaiExactCoin.Word (k + 1)) (false, x)).depth
      ((FairKalaiIndex.word k).bind
        fun x : KalaiExactCoin.Word k => done (α := KalaiExactCoin.Word (k + 1)) (true, x)).depth + 1 = k + 1
    rw [h0, h1, ih, max_self]

private theorem firstReader_depth_le {A B_out : Type*} (word : Reader A) (test : A → Option B_out)
    (c : ℕ) :
    (RoughProbeTrialReader.firstReader word test c).depth ≤ c * word.depth := by
  induction c with
  | zero => simp [RoughProbeTrialReader.firstReader, Reader.depth]
  | succ c ih =>
    unfold RoughProbeTrialReader.firstReader
    refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind word _ (c * word.depth) ?_).trans ?_
    · intro a
      cases test a with
      | none => exact ih
      | some _ => simp [Reader.depth]
    · exact le_of_eq (by ring)

private theorem probe_seq_depth_le :
    ∀ (c : ℕ) {S : Fin c → Type} (drawAt : ∀ j, Reader (Option (S j))) (D : ℕ),
      (∀ j, (drawAt j).depth ≤ D) →
      (RoughProbeFamilyReader.seq c drawAt).depth ≤ c * D
  | 0, _, _, _, _ => by simp [RoughProbeFamilyReader.seq, Reader.depth]
  | c + 1, _, drawAt, D, hD => by
    unfold RoughProbeFamilyReader.seq
    refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind (drawAt 0) _ (c * D) ?_).trans ?_
    · intro a
      cases a with
      | none => simp [Reader.depth]
      | some head =>
        rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
        exact probe_seq_depth_le c (fun i => drawAt i.succ) D (fun i => hD i.succ)
    · have h0 := hD 0
      calc (drawAt 0).depth + c * D ≤ D + c * D := Nat.add_le_add_right h0 _
        _ = (c + 1) * D := by ring

private theorem probe_reader_depth_le_fieldCap {N m : ℕ} {n : FieldSlot m → ℕ}
    (P : (i : FieldSlot m) → Proposal N (n i)) (ok : BitYProbeCount.Correct) (D : ℕ)
    (hD : ∀ i : FieldSlot m,
      BitProbePaidCursor.fieldCap 0 N (P i).form
        (RoughReachedSetupData.numbers (P i) (LateUniformProbeFamily.width N)) ≤ D) :
    (FreshProbeTapeCm.reader P ok).depth ≤ (m + 1) * D := by
  let w := LateUniformProbeFamily.width N
  have hfield : ∀ i : FieldSlot m,
      (RoughProbeFamilyReader.field (P i) w NativeLiteralPrimeTest.test ok).depth ≤ D := by
    intro i
    let a := RoughReachedSetupData.numbers (P i) w
    obtain ⟨_, _, _, hprec, hcount, hcap⟩ := RoughReachedSetupData.numbers_exact (P i) w
    have hraw : (RoughProbeTrialReader.rawReader (P i) w).depth =
        RoughProbeTrialReader.wordWidth (P i) w := by
      unfold RoughProbeTrialReader.rawReader RoughRationalPacketPrefix.bitReader
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done,
        Wave3GConcretePhaseChronologyCm.reader_depth_bind_done, kalai_word_depth]
    have hblk : (RoughProbeTrialReader.blockReader (P i) w NativeLiteralPrimeTest.test ok).depth ≤
        NativeProbeIdealField.cap (P i) w * RoughProbeTrialReader.wordWidth (P i) w := by
      unfold RoughProbeTrialReader.blockReader
      rw [← hraw]
      exact firstReader_depth_le _ _ _
    have hseq : (RoughProbeFamilyReader.field (P i) w NativeLiteralPrimeTest.test ok).depth ≤
        NativeProbeIdealField.count (P i) *
          (NativeProbeIdealField.cap (P i) w * RoughProbeTrialReader.wordWidth (P i) w) :=
      probe_seq_depth_le _ _ _ (fun _ => hblk)
    have hww : RoughProbeTrialReader.wordWidth (P i) w ≤
        BitProbePaidCursor.packet 0 N (n i + 2) a.precision := by
      have hpeq : a.precision = NativeProbeIdealField.prec (P i) w := hprec
      unfold BitProbePaidCursor.packet RoughProbeTrialReader.wordWidth NativeProbeArrayBits.e
      rw [hpeq]
      dsimp only
      let bits := NativeProbePackedBits.bitCap ((NativeProbeIdealField.prec (P i) w) ^ 8)
        (n i + 2) (NativeProbeLiteralField.cycles N)
      have hsq : 1 ≤ (0 + bits.size + (n i + 2) + (NativeProbeIdealField.prec (P i) w) ^ 8 + 2) ^ 2 :=
        Nat.one_le_pow _ _ (by omega)
      calc bits ≤ 128 * (bits + 1) * 1 := by omega
        _ ≤ 128 * (bits + 1) *
            (0 + bits.size + (n i + 2) + (NativeProbeIdealField.prec (P i) w) ^ 8 + 2) ^ 2 :=
          Nat.mul_le_mul_left _ hsq
    have hfcap : NativeProbeIdealField.count (P i) *
        (NativeProbeIdealField.cap (P i) w * RoughProbeTrialReader.wordWidth (P i) w) ≤
        BitProbePaidCursor.fieldCap 0 N (P i).form a := by
      unfold BitProbePaidCursor.fieldCap
      rw [hcount, hcap]
      have h1 : RoughProbeTrialReader.wordWidth (P i) w ≤
          BitProbePaidCursor.packet 0 N (n i + 2) a.precision +
            BitProbePaidCursor.proposalCap 0 N (P i).form a.precision + 1 :=
        (hww.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ 1)
      have h2 : NativeProbeIdealField.cap (P i) w * RoughProbeTrialReader.wordWidth (P i) w ≤
          NativeProbeIdealField.cap (P i) w *
            (BitProbePaidCursor.packet 0 N (n i + 2) a.precision +
              BitProbePaidCursor.proposalCap 0 N (P i).form a.precision + 1) + 1 + 1 :=
        (Nat.mul_le_mul_left _ h1).trans (by omega)
      exact (Nat.mul_le_mul_left _ h2).trans (Nat.le_add_right _ 1)
    exact hseq.trans (hfcap.trans (hD i))
  change (RoughProbeFamilyReader.optionSeq m
    (fun i => RoughProbeFamilyReader.field (P i) w NativeLiteralPrimeTest.test ok)).depth ≤ _
  unfold RoughProbeFamilyReader.optionSeq
  refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind _ _ (m * D) ?_).trans ?_
  · intro a
    cases a with
    | none => simp [Reader.depth]
    | some _ =>
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact probe_seq_depth_le m _ D (fun j => hfield (some j))
  · have hnone := hfield none
    calc (RoughProbeFamilyReader.field (P none) w NativeLiteralPrimeTest.test ok).depth + m * D
        ≤ D + m * D := Nat.add_le_add_right hnone _
      _ = (m + 1) * D := by ring

private theorem probe_reader_depth_eventual {δ : ℝ} (hdp : 0 < δ) (hdu : δ < 2)
    (hroom : δ / 3 < 49 / 100) {slotCap : ℕ → ℕ}
    (hslots : BitYBackend.Rate (X := fun _ => Unit) (13 / 100) (fun N _ => slotCap N + 1)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ {m n : ℕ} (P : FieldSlot m → Proposal N n) (ok : BitYProbeCount.Correct),
        m ≤ slotCap N →
        n + 2 ≤ ActualFieldDegree.degree δ N →
        2 * (n + 2) ≤ N.size →
        (∀ i t, ((P i).form t).natAbs ≤ N) →
        (FreshProbeTapeCm.reader P ok).depth ≤ probeFuel N := by
  obtain ⟨_, Hfn, _, hHrate, hcaps⟩ :=
    Wave3GProbeVisitRate.local_caps 1 0 1 0 hdp hdu hroom
  have hprod : BitYBackend.Rate (X := fun _ => Unit) (62 / 100)
      (fun N _ => (slotCap N + 1) * Hfn N) := by
    have hm := hslots.mul hHrate
    rwa [show (13 / 100 : ℝ) + 49 / 100 = 62 / 100 by norm_num] at hm
  have hflim : Tendsto (fun N : ℕ => Real.log (probeFuel N : ℝ) / IntegerInputScales.H N)
      atTop (nhds (5 / 8 : ℝ)) := by
    have heq : (ScheduledThresholdCm.coefficient 5 8 : ℝ) = 5 / 8 := by
      norm_num [ScheduledThresholdCm.coefficient]
    rw [← heq]
    exact ScheduledThresholdCm.cutoff_rate (by decide) (by decide)
  filter_upwards [
    hprod.bound (1 / 1000) (by norm_num),
    hflim.eventually (lt_mem_nhds (by norm_num : (621 / 1000 : ℝ) < 5 / 8)),
    FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64]
    with N hup hlo hHpos h64
  intro m n P ok hm hdmax hdeg2 hcoeff
  have hfuelPos : 0 < probeFuel N := Nat.pow_pos (by decide)
  have hleft : (((slotCap N + 1) * Hfn N : ℕ) : ℝ) ≤
      Real.exp ((621 / 1000 : ℝ) * IntegerInputScales.H N) := by
    have h := hup ()
    rwa [show (62 / 100 : ℝ) + 1 / 1000 = 621 / 1000 by norm_num] at h
  have hright : Real.exp ((621 / 1000 : ℝ) * IntegerInputScales.H N) ≤ (probeFuel N : ℝ) := by
    have h := Real.exp_le_exp.mpr ((lt_div_iff₀ hHpos).mp hlo).le
    rwa [Real.exp_log (Nat.cast_pos.mpr hfuelPos)] at h
  have hcapFuel : (slotCap N + 1) * Hfn N ≤ probeFuel N := by
    exact_mod_cast hleft.trans hright
  have hfieldLe : ∀ i : FieldSlot m,
      BitProbePaidCursor.fieldCap 0 N (P i).form
        (RoughReachedSetupData.numbers (P i) (LateUniformProbeFamily.width N)) ≤ Hfn N := by
    intro i
    exact (hcaps (P i) (LateUniformProbeFamily.width N) 0 (P i).form
      (RoughReachedSetupData.numbers (P i) (LateUniformProbeFamily.width N))
      (Nat.zero_le _) h64 hdeg2 hdmax (hcoeff i) le_rfl rfl rfl).2
  exact (probe_reader_depth_le_fieldCap P ok (Hfn N) hfieldLe).trans
    ((Nat.mul_le_mul_right (Hfn N) (Nat.add_le_add_right hm 1)).trans hcapFuel)

private theorem units_mono_q {c1 c2 : ℚ} (hle : c1 ≤ c2) (N : ℕ) :
    LatePrivateCutoffs.units c1 N ≤ LatePrivateCutoffs.units c2 N := by
  unfold LatePrivateCutoffs.units
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.ceil_mono
  have ht : (0 : ℚ) ≤ (FifthWindowCase.timeBits N : ℚ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle ht) (by norm_num)

/-! ### 6. Reached-slot coefficient & address extraction helpers -/

private theorem vector_run_drawCoordinate_le {σ j d : ℕ} {w t : List Bool} {xs : List (Option ℤ)}
    (h : RoughDyadicCoefficientCursor.run σ j d w = some (xs, t)) :
    ∀ i : ℕ, (FifthIncoming.drawCoordinate xs i).natAbs ≤ FiniteGaussianCost.radius σ j := by
  induction d generalizing w xs with
  | zero =>
    cases h
    intro i
    simp [FifthIncoming.drawCoordinate]
  | succ d ih =>
    rw [RoughDyadicCoefficientCursor.run] at h
    cases hp : RoughDyadicCoefficientCursor.scalarCursor σ j (j ^ 24) w with
    | none => simp [hp] at h
    | some pair =>
      rcases pair with ⟨z, s⟩
      rw [hp] at h
      dsimp only [Option.bind] at h
      cases hq : RoughDyadicCoefficientCursor.run σ j d s with
      | none => simp [hq] at h
      | some pair2 =>
        rcases pair2 with ⟨zs, last⟩
        rw [hq] at h
        cases h
        have hz : (z.getD 0).natAbs ≤ FiniteGaussianCost.radius σ j :=
          (BitYGaussian.scalar_out hp).2
        intro i
        cases i with
        | zero => simpa [FifthIncoming.drawCoordinate] using hz
        | succ i' => simpa [FifthIncoming.drawCoordinate] using ih hq i'

private theorem listed_decode_drawCoordinate_le {σ j n : ℕ} {xs : List (Option ℤ)}
    (h : ∀ i : ℕ, (FifthIncoming.drawCoordinate xs i).natAbs ≤ FiniteGaussianCost.radius σ j) :
    ∀ i : ℕ,
      (FifthIncoming.drawCoordinate
        (VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n + 2) xs)) i).natAbs ≤
        FiniteGaussianCost.radius σ j := by
  intro i
  by_cases hi : i < n + 2
  · have heq : FifthIncoming.drawCoordinate
        (VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n + 2) xs)) i =
        FifthIncoming.drawCoordinate xs i := by
      simp [FifthIncoming.drawCoordinate, VectorCoefficientLaw.listed,
        PhysicalFiniteSampler.decode, hi]
      cases i with
      | zero => rfl
      | succ i1 =>
        cases i1 with
        | zero => rfl
        | succ i2 => simp
    rw [heq]
    exact h i
  · have hge : (VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n + 2) xs)).length ≤ i := by
      simp only [VectorCoefficientLaw.listed, List.length_ofFn]
      omega
    have hnone : (VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n + 2) xs))[i]? = none :=
      List.getElem?_eq_none hge
    simp [FifthIncoming.drawCoordinate, hnone]

private theorem result_row_unpack {N n Q r : ℕ} [NeZero N] {xs : List (Option ℤ)}
    {leaf : RoughInitializedSetupPacket.Accepted n}
    (hres : SharedRootDrawCm.result (N := N) (BitYSetup.Field.baseForm N n) Q r xs = .row leaf) :
    leaf.Q = Q ∧ leaf.r = r ∧ leaf.coefficients = xs ∧
      leaf.field = MainParentChildIncidences.tapeForm Q r (BitYSetup.Field.baseForm N n Q r) xs := by
  unfold SharedRootDrawCm.result RoughInitializedSetupPacket.finish at hres
  dsimp only at hres
  cases hrun : PhysicalFieldSetup.run (N := N) Q r (BitYSetup.Field.baseForm N n Q r) xs with
  | failed => simp [hrun] at hres
  | factor _ _ => simp [hrun] at hres
  | row F =>
    rw [hrun] at hres
    have hinj := MainInternalChildLoop.Outcome.row.inj hres
    subst hinj
    exact ⟨rfl, rfl, rfl, (PhysicalFieldSetup.returned _ _ _ _ _ hrun).coefficients⟩

private theorem pool_mem_reached {α : Type} {slot : Reader α} {m : ℕ}
    {bits tail : List Bool} {xs : List α}
    (hread : (FreshAuxPaidPoolCm.pool slot m).read bits = some (xs, tail)) :
    xs.length = m ∧ ∀ x ∈ xs, ∃ b1 b2, slot.read b1 = some (x, b2) := by
  induction m generalizing bits xs with
  | zero =>
    simp only [FreshAuxPaidPoolCm.pool, Reader.read, Option.some.injEq, Prod.mk.injEq] at hread
    obtain ⟨rfl, rfl⟩ := hread
    exact ⟨rfl, fun _ h => by cases h⟩
  | succ m ih =>
    unfold FreshAuxPaidPoolCm.pool at hread
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hread
    obtain ⟨a, mid, ha, hrest⟩ := hread
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hrest
    obtain ⟨rest, last, hm, hdone⟩ := hrest
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hdone
    obtain ⟨rfl, rfl⟩ := hdone
    obtain ⟨hlen, hmem⟩ := ih hm
    refine ⟨by simp [hlen], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨bits, mid, ha⟩
    · exact hmem x hx'

private theorem grouped_pool_read_records {N M n count groups : ℕ} [NeZero N]
    {bits tail : List Bool}
    {gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))}
    (hread : (FreshAuxPaidPoolCm.pool (GroupedAuxFairCm.group N M n count) groups).read bits =
      some (gs, tail)) :
    (groupedAcceptedFields N n gs).length ≤ groups * count ∧
      ∀ leaf ∈ groupedAcceptedFields N n gs,
        ∃ Q r xs b1 b2 b3 b4,
          leaf.Q = Q ∧ leaf.r = r ∧ leaf.coefficients = xs ∧
          leaf.field =
            MainParentChildIncidences.tapeForm Q r (BitYSetup.Field.baseForm N n Q r) xs ∧
          (FreshAddressTapeCm.reader N M).read b1 = some (.row (Q, r), b2) ∧
          (RoughDyadicCoefficientCursor.vectorReader
            (SharedRootDrawCm.noise N) N.size (n + 2)).read b3 = some (xs, b4) := by
  obtain ⟨hgsLen, hgsMem⟩ := pool_mem_reached hread
  have hflatLen : (gs.flatMap (groupOutcomes N n)).length ≤ gs.length * count := by
    clear hgsLen hread
    induction gs with
    | nil => simp
    | cons g rest ih =>
      have hrest : ∀ g' ∈ rest, ∃ b1 b2,
          (GroupedAuxFairCm.group N M n count).read b1 = some (g', b2) :=
        fun g' hg' => hgsMem g' (List.mem_cons_of_mem g hg')
      have ih' := ih hrest
      have hgLen : (groupOutcomes N n g).length ≤ count := by
        cases g with
        | none => simp [groupOutcomes]
        | some pair =>
          rcases pair with ⟨⟨Q, r⟩, ws⟩
          obtain ⟨b1, b2, hgRead⟩ := hgsMem (some ((Q, r), ws)) (List.mem_cons_self ..)
          obtain ⟨mid, _, hwsRead⟩ := GroupedAuxReachedLawCm.raw_row hgRead
          have hwsLen := (pool_mem_reached hwsRead).1
          simp [groupOutcomes, hwsLen]
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      calc (groupOutcomes N n g).length + (rest.flatMap (groupOutcomes N n)).length
          ≤ count + rest.length * count := Nat.add_le_add hgLen ih'
        _ = (rest.length + 1) * count := by ring
  have haccLen : (groupedAcceptedFields N n gs).length ≤ groups * count := by
    unfold groupedAcceptedFields AcceptedFieldArchiveCm.accepted
    calc (((gs.flatMap (groupOutcomes N n)).reverse).filterMap _).length
        ≤ ((gs.flatMap (groupOutcomes N n)).reverse).length := List.length_filterMap_le _ _
      _ = (gs.flatMap (groupOutcomes N n)).length := List.length_reverse
      _ ≤ gs.length * count := hflatLen
      _ = groups * count := by rw [hgsLen]
  refine ⟨haccLen, ?_⟩
  intro leaf hleaf
  obtain ⟨Q, r, ws, xs, hgMem, hxsMem, hres⟩ := mem_groupedAcceptedFields_iff.mp hleaf
  obtain ⟨b1, b2, hgRead⟩ := hgsMem (some ((Q, r), ws)) hgMem
  obtain ⟨mid, haddr, hwsRead⟩ := GroupedAuxReachedLawCm.raw_row hgRead
  obtain ⟨_, hwsMem⟩ := pool_mem_reached hwsRead
  obtain ⟨b3, b4, hxsRead⟩ := hwsMem xs hxsMem
  obtain ⟨hQ, hr, hcoef, hfld⟩ := result_row_unpack hres
  exact ⟨Q, r, xs, b1, mid, b3, b4, hQ, hr, hcoef, hfld, haddr, hxsRead⟩

/-! ### 7. Eventual setup scales & `setupBad_eventual` -/

/-- Eventual scale, probe-depth, probe-loss, pool-loss, and public-budget bundle
for a concrete `Room` setup. -/
structure SetupScales (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (column : Parameters) (k N : ℕ) : Prop where
  hpos : 0 < N
  h64 : 64 ≤ N.size
  hcount1 : 1 ≤ auxCount column N
  hgroups1 : 1 ≤ auxGroups N
  hcountLe1 : auxCount column N ≤ LatePrivateCutoffs.units 1 N
  hdnMain : nMain N + 2 = ActualFieldDegree.degree Wave3GPrivateTenMainInputs.δ N
  hdeg2Main : 2 * (nMain N + 2) ≤ N.size
  hoddMain : Odd (nMain N + 2)
  hM4Main : 4 ≤ MMain N
  hdnGrp : nGrp N + 2 = ActualFieldDegree.degree Coppersmith.kappa_u N
  hdeg2Grp : 2 * (nGrp N + 2) ≤ N.size
  hoddGrp : Odd (nGrp N + 2)
  hM4Grp : 4 ≤ MGrp N
  hdnWide : nWide (B column) N + 2 =
    ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N
  hdeg2Wide : 2 * (nWide (B column) N + 2) ≤ N.size
  hoddWide : Odd (nWide (B column) N + 2)
  hM4Wide : 4 ≤ MWide (B column) N
  hradMain : FiniteGaussianCost.radius
    (RetimedMainExactSetupCm.sigma N (B column)) N.size ≤ MMain N
  hradAux : FiniteGaussianCost.radius (SharedRootDrawCm.noise N) N.size ≤ N
  hbudgetFits : setupCoinsCap (auxCount column N) N ≤
    CofinalScheduleBudgetSplitCm.publicBudget k N
  hMainDepth : ∀ (P : FieldSlot 0 → Proposal N (nMain N)),
    (∀ i t, ((P i).form t).natAbs ≤ N) →
    (FreshProbeTapeCm.reader P
      (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh)).depth ≤ probeFuel N
  hGrpDepth : ∀ {m : ℕ} (P : FieldSlot m → Proposal N (nGrp N)),
    m ≤ auxGroups N * auxCount column N →
    (∀ i t, ((P i).form t).natAbs ≤ N) →
    (FreshProbeTapeCm.reader P
      (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh)).depth ≤ probeFuel N
  hWideDepth : ∀ (P : FieldSlot 0 → Proposal N (nWide (B column) N)),
    (∀ i t, ((P i).form t).natAbs ≤ N) →
    (FreshProbeTapeCm.reader P
      (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh)).depth ≤ probeFuel N
  hProbe64 : ∀ {m : ℕ} {n : FieldSlot m → ℕ} (P : (i : FieldSlot m) → Proposal N (n i)),
    m ≤ N.size → (∀ i, 2 * (n i + 2) ≤ N.size) → (∀ i, Odd (n i + 2)) →
    (∀ i t, ((P i).form t).natAbs ≤ N) →
    (FreshProbeTapeCm.reader P
      (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh)).mean
      (fun out => indicator (Bad (LateUniformProbeFamily.Good P) out)) ≤ (1 / 64 : ℝ)
  hProbe64Grp : ∀ {m : ℕ} (P : FieldSlot m → Proposal N (nGrp N)),
    m ≤ 8 * N.size * LatePrivateCutoffs.units 1 N →
    (∀ i t, ((P i).form t).natAbs ≤ N) →
    (FreshProbeTapeCm.reader P
      (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh)).mean
      (fun out => indicator (Bad (LateUniformProbeFamily.Good P) out)) ≤ (1 / 64 : ℝ)
  hGrouped100 : ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
    (rGroupedPool column N).mean
      (fun gs => indicator (¬ Wave3GAuxOneSlotAndProbeCm.groupedPoolAccepted N (nGrp N) gs)) ≤
      (1 / 100 : ℝ)
  hWide100 : ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
    (rWidePool (B column) N).mean
      (fun out => indicator
        (¬ Wave3GAuxOneSlotAndProbeCm.slotAccepted N (nWide (B column) N) out)) ≤
      (1 / 100 : ℝ)
  hCoeffMain : ∀ {b : Polynomial (ZMod 2)}
    (base : FifthIncomingPublic.BaseFamily N (nMain N) (MMain N) b),
    ∀ Q ∈ FifthIncoming.fieldPrimes (MMain N), ∀ r ∈ FifthIncoming.offsets (MMain N),
    ∀ xs : List (Option ℤ),
    (∀ j, (FifthIncoming.drawCoordinate xs j).natAbs ≤
      FiniteGaussianCost.radius (Wave3GPrivateTenMainInputs.sigma N (B column)) N.size) →
    ∀ t, (FifthIncoming.sampledForm Q r (base.form Q r) xs t).natAbs ≤ N
  hCoeffGrp : ∀ {b : Polynomial (ZMod 2)}
    (base : FifthIncomingPublic.BaseFamily N (nGrp N) (MGrp N) b),
    ∀ Q ∈ FifthIncoming.fieldPrimes (MGrp N), ∀ r ∈ FifthIncoming.offsets (MGrp N),
    ∀ xs : List (Option ℤ),
    (∀ j, (FifthIncoming.drawCoordinate xs j).natAbs ≤
      FiniteGaussianCost.radius (SharedRootDrawCm.noise N) N.size) →
    ∀ t, (FifthIncoming.sampledForm Q r (base.form Q r) xs t).natAbs ≤ N
  hCoeffWide : ∀ {b : Polynomial (ZMod 2)}
    (base : FifthIncomingPublic.BaseFamily N (nWide (B column) N) (MWide (B column) N) b),
    ∀ Q ∈ FifthIncoming.fieldPrimes (MWide (B column) N),
    ∀ r ∈ FifthIncoming.offsets (MWide (B column) N),
    ∀ xs : List (Option ℤ),
    (∀ j, (FifthIncoming.drawCoordinate xs j).natAbs ≤
      FiniteGaussianCost.radius (SharedRootDrawCm.noise N) N.size) →
    ∀ t, (FifthIncoming.sampledForm Q r (base.form Q r) xs t).natAbs ≤ N

theorem setup_scales_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g) (column privateRates : Parameters)
    (z : ℚ) (k : ℕ)
    (zp : 0 < (z : ℝ))
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) <
      CofinalScheduledWinsCm.coefficient k)
    (haux : (value column.auxiliaryCount : ℝ) ≤ 13 / 100) :
    ∀ᶠ N : ℕ in atTop, SetupScales rh grh column k N := by
  obtain ⟨hlow, _, hhigh, hbp, _⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp
      colEq privateSlack marginBase
  have hBcolPos : (0 : ℝ) < B column := lt_of_lt_of_le (by norm_num) hlow
  have hBcolHiR : (B column : ℝ) ≤ 24 / 25 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hhigh
    norm_num at h
    exact h
  have hdMainPos : 0 < Wave3GPrivateTenMainInputs.δ := by
    norm_num [Wave3GPrivateTenMainInputs.δ, TenScreenSchedule.delta_10]
  have hdMainHi : Wave3GPrivateTenMainInputs.δ < 2 := by
    norm_num [Wave3GPrivateTenMainInputs.δ, TenScreenSchedule.delta_10]
  have hdMainRoom : Wave3GPrivateTenMainInputs.δ / 3 < 49 / 100 := by
    norm_num [Wave3GPrivateTenMainInputs.δ, TenScreenSchedule.delta_10]
  have hdGrpPos : 0 < Coppersmith.kappa_u := Coppersmith.kappa_u_pos
  have hdGrpHi : Coppersmith.kappa_u < 2 := by linarith [Coppersmith.kappa_u_bounds.2]
  have hdGrpRoom : Coppersmith.kappa_u / 3 < 49 / 100 := by
    linarith [Wave3GProbeVisitRate.kappa_room]
  have hdWidePos : 0 < RetimedWideGeometryCm.degreeRate (B column) := by
    unfold RetimedWideGeometryCm.degreeRate; positivity
  have hdWideHi : RetimedWideGeometryCm.degreeRate (B column) < 2 := by
    unfold RetimedWideGeometryCm.degreeRate; linarith
  have hdWideRoom : RetimedWideGeometryCm.degreeRate (B column) / 3 < 49 / 100 := by
    unfold RetimedWideGeometryCm.degreeRate; linarith
  have hauxQ : value column.auxiliaryCount ≤ (13 / 100 : ℚ) := by
    exact (Rat.cast_le (K := ℝ)).mp (by push_cast; exact haux)
  have hauxQ1 : value column.auxiliaryCount ≤ (1 : ℚ) := hauxQ.trans (by norm_num)
  have hslots0 : BitYBackend.Rate (X := fun _ => Unit) (13 / 100) (fun _ _ => 0 + 1) :=
    (BitYBackend.Rate.c 1).widen (by norm_num)
  have hu13 : BitYBackend.Rate (X := fun _ => Unit) (13 / 100)
      (fun N _ => LatePrivateCutoffs.units (13 / 100) N) := by
    have h := RetimedMainFloorSharpRateCm.units_rate (X := fun _ => Unit) (b := (13 / 100 : ℚ)) (by norm_num)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  have hslotsGrp : BitYBackend.Rate (X := fun _ => Unit) (13 / 100)
      (fun N _ => 8 * N.size * LatePrivateCutoffs.units (13 / 100) N + 1) := by
    have h8b : BitYBackend.Rate (X := fun _ => Unit) 0 (fun N _ => 8 * N.size) :=
      (BitYBackend.Rate.c 8).left BitYBackend.Rate.bits
    exact (h8b.left hu13).add ((BitYBackend.Rate.c 1).widen (by norm_num))
  have hcapRate : BitYBackend.Rate (X := fun _ => Unit) (5 / 8)
      (fun N _ => setupCoinsCap (LatePrivateCutoffs.units (13 / 100) N) N) := by
    have hf : BitYBackend.Rate (X := fun _ => Unit) (5 / 8) (fun N _ => probeFuel N) :=
      FixedCompactProbeBudgetCm.fuel_rate
    have hp37 : BitYBackend.Rate (X := fun _ => Unit) (5 / 8) (fun N _ => 20 * N.size ^ 37) :=
      ((BitYBackend.Rate.c 20).left ((BitYBackend.Rate.bits (X := fun _ => Unit)).pow 37)).widen
        (by norm_num)
    have hp38 : BitYBackend.Rate (X := fun _ => Unit) (5 / 8)
        (fun N _ => 160 * N.size ^ 38 * (LatePrivateCutoffs.units (13 / 100) N + 1)) := by
      have hpoly : BitYBackend.Rate (X := fun _ => Unit) 0 (fun N _ => 160 * N.size ^ 38) :=
        (BitYBackend.Rate.c 160).left ((BitYBackend.Rate.bits (X := fun _ => Unit)).pow 38)
      have hu1 : BitYBackend.Rate (X := fun _ => Unit) (13 / 100)
          (fun N _ => LatePrivateCutoffs.units (13 / 100) N + 1) :=
        hu13.add ((BitYBackend.Rate.c 1).widen (by norm_num))
      exact (hpoly.left hu1).widen (by norm_num)
    exact ((((hp37.add hf).add hp38).add hf).add hp37).add hf
  have hstrict58 : (5 / 8 : ℝ) < CofinalScheduledWinsCm.coefficient k := by
    have hBprivEq : (B privateRates : ℝ) = (value privateRates.base : ℝ) := rfl
    have hBcolEq : (B column : ℝ) = (value column.base : ℝ) := rfl
    linarith
  filter_upwards [
    eventually_gt_atTop (0 : ℕ),
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    NativeProbeActualMetadata.degree_half_eventually hdMainPos.le,
    NativeProbeActualMetadata.degree_half_eventually hdGrpPos.le,
    NativeProbeActualMetadata.degree_half_eventually hdWidePos.le,
    (AuxiliaryFieldGeometry.heightTop Wave3GPrivateTenMainInputs.δ hdMainPos).eventually_ge_atTop 4,
    (AuxiliaryFieldGeometry.heightTop Coppersmith.kappa_u hdGrpPos).eventually_ge_atTop 4,
    (AuxiliaryFieldGeometry.heightTop (RetimedWideGeometryCm.degreeRate (B column)) hdWidePos).eventually_ge_atTop 4,
    Wave3GMainTerminalNorm.main_radius_le hBcolPos,
    RetimedWideExecutionArithmeticCm.radiusLe Coppersmith.kappa_u hdGrpPos,
    Wave3GConcretePublicBudgetRoomCm.cost_fits_publicBudget_16 k
      (fun N _ => setupCoinsCap (LatePrivateCutoffs.units (13 / 100) N) N) hcapRate hstrict58,
    probe_reader_depth_eventual hdMainPos hdMainHi hdMainRoom hslots0,
    probe_reader_depth_eventual hdGrpPos hdGrpHi hdGrpRoom hslotsGrp,
    probe_reader_depth_eventual hdWidePos hdWideHi hdWideRoom hslots0,
    Wave3GConcreteSetupProbeAndSlotCm.probe_64_eventual rh grh,
    Wave3GConcreteProbeManySlotsCm.probe_64_grouped_eventual rh grh,
    Wave3GConcreteSetupProbeAndSlotCm.grouped_pool_100_eventual rh grh,
    Wave3GConcreteSetupProbeAndSlotCm.wide_pool_100_eventual rh grh hBcolPos,
    Wave3GMainTerminalNorm.coefficients hdMainPos hdMainHi
      (fun N => Wave3GPrivateTenMainInputs.sigma N (B column))
      (Wave3GMainTerminalNorm.main_radius_le hBcolPos),
    Wave3GMainTerminalNorm.coefficients hdGrpPos hdGrpHi
      (fun N => SharedRootDrawCm.noise N)
      (RetimedWideExecutionArithmeticCm.radiusLe Coppersmith.kappa_u hdGrpPos),
    Wave3GMainTerminalNorm.coefficients hdWidePos hdWideHi
      (fun N => SharedRootDrawCm.noise N)
      (RetimedWideExecutionArithmeticCm.radiusLe (RetimedWideGeometryCm.degreeRate (B column)) hdWidePos)]
    with N hpos h64 hhalfMain hhalfGrp hhalfWide hM4Main hM4Grp hM4Wide
      hradMain hradGrp hpubCap hMainD hGrpD hWideD hP64 hP64Grp hG100 hW100
      hCMain hCGrp hCWide
  obtain ⟨hOddMainD, hd3Main, _, _⟩ := ActualFieldDegree.specification hdMainPos.le hpos
  obtain ⟨hOddGrpD, hd3Grp, _, _⟩ := ActualFieldDegree.specification hdGrpPos.le hpos
  obtain ⟨hOddWideD, hd3Wide, _, _⟩ := ActualFieldDegree.specification hdWidePos.le hpos
  have hexactGrp : Wave3GExactAuxDegree.degree N = ActualFieldDegree.degree Coppersmith.kappa_u N :=
    Wave3GExactAuxDegree.exact N hpos
  have hdnMain : nMain N + 2 = ActualFieldDegree.degree Wave3GPrivateTenMainInputs.δ N := by
    unfold nMain Wave3GPrivateTenMainInputs.degree; omega
  have hdnGrp : nGrp N + 2 = ActualFieldDegree.degree Coppersmith.kappa_u N := by
    unfold nGrp; rw [hexactGrp]; omega
  have hdnWide : nWide (B column) N + 2 =
      ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N := by
    unfold nWide; omega
  have hcountLe13 : auxCount column N ≤ LatePrivateCutoffs.units (13 / 100) N :=
    units_mono_q hauxQ N
  have hcountLe1 : auxCount column N ≤ LatePrivateCutoffs.units 1 N :=
    units_mono_q hauxQ1 N
  have hcount1 : 1 ≤ auxCount column N := Nat.pow_pos (by decide)
  have hgroups1 : 1 ≤ auxGroups N := by
    unfold auxGroups GroupedAuxNumeralsCm.groups; omega
  have hcapMono : setupCoinsCap (auxCount column N) N ≤
      setupCoinsCap (LatePrivateCutoffs.units (13 / 100) N) N := by
    unfold setupCoinsCap
    have hmul : 160 * N.size ^ 38 * (auxCount column N + 1) ≤
        160 * N.size ^ 38 * (LatePrivateCutoffs.units (13 / 100) N + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hcountLe13 1)
    omega
  have hpub16 := hpubCap ()
  have hbudgetFits : setupCoinsCap (auxCount column N) N ≤
      CofinalScheduleBudgetSplitCm.publicBudget k N := by
    have : setupCoinsCap (LatePrivateCutoffs.units (13 / 100) N) N ≤
        16 * setupCoinsCap (LatePrivateCutoffs.units (13 / 100) N) N := by omega
    exact hcapMono.trans (this.trans hpub16)
  have hradAux : FiniteGaussianCost.radius (SharedRootDrawCm.noise N) N.size ≤ N :=
    hradGrp.trans (RetimedWideExecutionArithmeticCm.heightLe Coppersmith.kappa_u hpos)
  exact {
    hpos := hpos
    h64 := h64
    hcount1 := hcount1
    hgroups1 := hgroups1
    hcountLe1 := hcountLe1
    hdnMain := hdnMain
    hdeg2Main := by rwa [hdnMain]
    hoddMain := by rwa [hdnMain]
    hM4Main := hM4Main
    hdnGrp := hdnGrp
    hdeg2Grp := by rwa [hdnGrp]
    hoddGrp := by rwa [hdnGrp]
    hM4Grp := hM4Grp
    hdnWide := hdnWide
    hdeg2Wide := by rwa [hdnWide]
    hoddWide := by rwa [hdnWide]
    hM4Wide := hM4Wide
    hradMain := hradMain
    hradAux := hradAux
    hbudgetFits := hbudgetFits
    hMainDepth := fun P hc =>
      hMainD P _ le_rfl (by rw [hdnMain]) (by rwa [hdnMain]) hc
    hGrpDepth := fun P hm hc =>
      hGrpD P _ (hm.trans (Nat.mul_le_mul_left _ hcountLe13))
        (by rw [hdnGrp]) (by rwa [hdnGrp]) hc
    hWideDepth := fun P hc =>
      hWideD P _ le_rfl (by rw [hdnWide]) (by rwa [hdnWide]) hc
    hProbe64 := fun P hm hdeg hodd hc => hP64 P hm hdeg hodd hc
    hProbe64Grp := fun P hm hc => hP64Grp P hm hc
    hGrouped100 := fun hodd hrough =>
      hG100 hodd hrough (by rw [hdnGrp]; omega) hcount1 hgroups1
    hWide100 := fun hodd hrough =>
      hW100 hodd hrough (by rw [hdnWide]; omega)
    hCoeffMain := fun base Q hQ r hr xs hxs t => hCMain hdnMain base Q hQ r hr xs hxs t
    hCoeffGrp := fun base Q hQ r hr xs hxs t => hCGrp hdnGrp base Q hQ r hr xs hxs t
    hCoeffWide := fun base Q hQ r hr xs hxs t => hCWide hdnWide base Q hQ r hr xs hxs t
  }

/-- Eventual probability bound `prob (admit ∧ setupBad) ≤ phasePrice .setup * prob admit`
for `ConcreteSetup` in a `Room`. -/
theorem setupBad_eventual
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
                setupBad rh grh column (B privateRates) (ζ privateRates)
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
    Wave3GConcreteSetupPhaseClosedCm.setup_combined_eventual rh grh
      (Bcol := B column) (Bpriv := B privateRates) (ζ := ζ privateRates)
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
  -- Tail depths for the 5 post-MainPool stages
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
    refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind _ _
      (probeFuel (u * v)) ?_).trans ?_
    · intro c4
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact rGroupedProbe_depth_le (u * v) c4.2
    · exact Nat.add_le_add_right (ht4 p) _
  have ht6 : ∀ p, (tailWideProbe column (u * v) p).depth ≤
      probeFuel (u * v) + 160 * (u * v).size ^ 38 * (auxCount column (u * v) + 1) +
        probeFuel (u * v) + 20 * (u * v).size ^ 37 := by
    intro p
    unfold tailWideProbe
    refine (Wave3GConcretePhaseChronologyCm.reader_depth_bind _ _
      (20 * (u * v).size ^ 37) ?_).trans ?_
    · intro _
      rw [Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
      exact hdWidePool
    · exact Nat.add_le_add_right (ht5 p) _
  -- Stage 2: MainProbe bound (1/64)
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
    | none =>
      simp [rMainProbe, badMainProbe, Reader.mean, indicator]
    | some rawAcc =>
      let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
      by_cases hex : ∃ (hodd : Odd (u * v)) (hM4 : 4 ≤ MMain (u * v))
          (hQ : rawAcc.1.1 ∈ FifthIncoming.fieldPrimes (MMain (u * v)))
          (hr : rawAcc.1.2 ∈ FifthIncoming.offsets (MMain (u * v))),
          ∀ i t, (((fun _ : FieldSlot 0 =>
            Wave3GConcreteProbeManySlotsCm.proposalOfDraw (n := nMain (u * v)) hodd hM4 hQ hr rawAcc.2) i).form t).natAbs ≤ u * v
      · obtain ⟨hodd', hM4', hQ', hr', hcoeff⟩ := hex
        let P : FieldSlot 0 → Proposal (u * v) (nMain (u * v)) :=
          fun _ => Wave3GConcreteProbeManySlotsCm.proposalOfDraw hodd' hM4' hQ' hr' rawAcc.2
        have hmeanEq : ((rMainProbe (u * v) (some rawAcc)).mean
            (fun w => indicator (badMainProbe rh grh (u * v) (some rawAcc) w))) =
            ((Wave3GAuxOneSlotAndProbeCm.exactBits (probeFuel (u * v))).bind fun word =>
              .done (readEvent (FreshProbeTapeCm.reader P ok)
                (Bad (LateUniformProbeFamily.Good P)) word)).mean indicator := by
          simp only [rMainProbe, Reader.mean_bind, Reader.mean]
          congr 1
          funext word
          congr 1
          apply propext
          simp only [badMainProbe]
          exact ⟨fun ⟨_, _, _, _, _, hr⟩ => hr, fun hr => ⟨hodd', hM4', hQ', hr', hcoeff, hr⟩⟩
        rw [hmeanEq, exactBits_readEvent_mean _ _ _ (hSc.hMainDepth P hcoeff)]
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
          simp [Reader.mean, indicator, hfalse]
        rw [hzero, Reader.mean_const]
        norm_num
  -- Stage 3: GroupedPool bound (1/100)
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
  -- Stage 4: GroupedProbe bound (1/64)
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
    | nil =>
      simp [rGroupedProbe, badGroupedProbe, hacc, Reader.mean, indicator]
    | cons a0 aTail =>
      let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
      let m := aTail.length
      let recAt : FieldSlot m → RoughInitializedSetupPacket.Accepted (nGrp (u * v)) :=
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
          congr 1
          funext word
          congr 1
          apply propext
          simp only [badGroupedProbe, hacc]
          exact ⟨fun ⟨_, _, _, _, _, _, hr⟩ => hr,
            fun hr => ⟨hmBound, hodd', hM4', hQ', hr', hcoeff, hr⟩⟩
        rw [hmeanEq, exactBits_readEvent_mean _ _ _ (hSc.hGrpDepth P hmBound hcoeff)]
        have hm1 : m ≤ 8 * (u * v).size * LatePrivateCutoffs.units 1 (u * v) :=
          hmBound.trans (Nat.mul_le_mul_left _ hSc.hcountLe1)
        exact hSc.hProbe64Grp P hm1 hcoeff
      · simp only [rGroupedProbe, hacc, Reader.mean_bind]
        have hzero : (fun word : List Bool =>
            (Reader.done (some word)).mean
              (fun w => indicator (badGroupedProbe rh grh column (u * v) a.2.2 w))) =
            fun _ => (0 : ℝ) := by
          funext word
          have hfalse : ¬ badGroupedProbe rh grh column (u * v) a.2.2 (some word) := by
            unfold badGroupedProbe
            rw [hacc]
            rintro ⟨hm, hodd', hM4', hQ', hr', hc, _⟩
            exact hex ⟨hm, hodd', hM4', hQ', hr', hc⟩
          simp only [Reader.mean, indicator, hfalse, ↓reduceIte]
        rw [hzero, Reader.mean_const]
        norm_num
  -- Stage 5: WidePool bound (1/100)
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
  -- Stage 6: WideProbe bound (1/64)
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
    | none =>
      simp [rWideProbe, badWideProbe, hacc, Reader.mean, indicator]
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
          congr 1
          funext word
          congr 1
          apply propext
          simp only [badWideProbe, hacc]
          exact ⟨fun ⟨_, _, _, _, _, hr⟩ => hr,
            fun hr => ⟨hodd', hM4', hQ', hr', hcoeff, hr⟩⟩
        rw [hmeanEq, exactBits_readEvent_mean _ _ _ (hSc.hWideDepth P hcoeff)]
        exact hSc.hProbe64 P (Nat.zero_le _) (fun _ => hSc.hdeg2Wide) (fun _ => hSc.hoddWide) hcoeff
      · simp only [rWideProbe, hacc, Reader.mean_bind]
        have hzero : (fun word : List Bool =>
            (Reader.done (some word)).mean
              (fun w => indicator (badWideProbe rh grh (B column) (u * v) a.2.2 w))) =
            fun _ => (0 : ℝ) := by
          funext word
          have hfalse : ¬ badWideProbe rh grh (B column) (u * v) a.2.2 (some word) := by
            unfold badWideProbe
            rw [hacc]
            rintro ⟨hodd', hM4', hQ', hr', hc, _⟩
            exact hex ⟨hodd', hM4', hQ', hr', hc⟩
          simp only [Reader.mean, indicator, hfalse, ↓reduceIte]
        rw [hzero, Reader.mean_const]
        norm_num
  exact hComb oddN roughN u v rfl s.toAdmitted.before s.toAdmitted.fresh s.hdim admit
    (eMainProbe rh grh column (B privateRates) (ζ privateRates)
      s.toAdmitted.before s.toAdmitted.fresh)
    (eGroupedPool rh grh column (B privateRates) (ζ privateRates)
      s.toAdmitted.before s.toAdmitted.fresh)
    (eGroupedProbe rh grh column (B privateRates) (ζ privateRates)
      s.toAdmitted.before s.toAdmitted.fresh)
    (eWidePool rh grh column (B privateRates) (ζ privateRates)
      s.toAdmitted.before s.toAdmitted.fresh)
    (eWideProbe rh grh column (B privateRates) (ζ privateRates)
      s.toAdmitted.before s.toAdmitted.fresh)
    hscreensFits hfieldFits s.toAdmitted.admitFloor
    (fun _ _ h => h)
    hBound2 hBound3 hBound4 hBound5 hBound6

/-- Room-specialized wrapper deriving `(value column.auxiliaryCount : ℝ) ≤ 13 / 100`
automatically from `column.auxiliaryCount = room.parameters.auxiliaryCount`. -/
theorem setupBad_room_eventual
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
            let admit := CofinalPrivateOversampleAdmissionCm.admitted rh cg
              (B privateRates) (ζ privateRates)
              s.toAdmitted.before s.toAdmitted.fresh s.toAdmitted.mask
            prob (fun x => admit x ∧
                setupBad rh grh column (B privateRates) (ζ privateRates)
                  s.toAdmitted.before s.toAdmitted.fresh x) ≤
              Wave3GConstantBatch.phasePrice .setup * prob admit := by
  have haux : (value column.auxiliaryCount : ℝ) ≤ 13 / 100 := by
    rw [auxEq, room.countValue]
    linarith [room.countHigh, room.marginPos, Wave3GProbeVisitRate.eta_room]
  exact setupBad_eventual rh grh room column privateRates z margin k zp zSmall
    colEq privateSlack marginBase hclock haux

/-! ### 8. Deterministic unpacking of `admit x ∧ ¬ setupBad ... x` -/

private lemma not_bad_unpack {S : Type*} {good : S → Prop} {o : Option S}
    (h : ¬ Bad good o) : ∃ s, o = some s ∧ good s :=
  Classical.not_not.mp h

private lemma proposalOfDraw_congr {N n M : ℕ} (hodd : Odd N) (hM4 : 4 ≤ M)
    {Q₁ Q₂ r₁ r₂ : ℕ} (hQ₁ : Q₁ ∈ FifthIncoming.fieldPrimes M)
    (hr₁ : r₁ ∈ FifthIncoming.offsets M)
    (hQ₂ : Q₂ ∈ FifthIncoming.fieldPrimes M)
    (hr₂ : r₂ ∈ FifthIncoming.offsets M)
    {xs₁ xs₂ : List (Option ℤ)}
    (hQeq : Q₁ = Q₂) (hreq : r₁ = r₂) (hxseq : xs₁ = xs₂) :
    Wave3GConcreteProbeManySlotsCm.proposalOfDraw (n := n) hodd hM4 hQ₁ hr₁ xs₁ =
      Wave3GConcreteProbeManySlotsCm.proposalOfDraw (n := n) hodd hM4 hQ₂ hr₂ xs₂ := by
  subst hQeq hreq hxseq
  rfl

section OpenedWitness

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

/-- Stages 1–2 (Main pool and Main probe) unpacked on `afterA`. -/
structure MainStageOpened (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {N : ℕ} [NeZero N] (column : Parameters) (fresh : ℕ) (afterA : List Bool) : Type where
  QMain : ℕ
  rMain : ℕ
  hQMain : QMain ∈ FifthIncoming.fieldPrimes (MMain N)
  hrMain : rMain ∈ FifthIncoming.offsets (MMain N)
  hQMainUnit : IsUnit (QMain : ZMod N)
  leafMain : RoughInitializedSetupPacket.Accepted (nMain N)
  hleafMainQ : leafMain.Q = QMain
  hleafMainR : leafMain.r = rMain
  midMain : List Bool
  afterMainPool : List Bool
  hMainAddr : (FreshAddressTapeCm.reader N (MMain N)).read afterA =
    some (MainInternalChildLoop.Outcome.row (QMain, rMain), midMain)
  hMainSlot : (RetimedMainNoiseSlotCm.reader
    (RetimedMainExactSetupCm.sigma N (B column)) N (nMain N) QMain rMain).read
      midMain = some (MainInternalChildLoop.Outcome.row leafMain, afterMainPool)
  hMainField : (rMainPool N (B column)).read afterA =
    some (some (CofinalMainPoolLawCm.raw leafMain), afterMainPool)
  hMainFieldTake : ∃ rem', (rMainPool N (B column)).read (afterA.take fresh) =
    some (some (CofinalMainPoolLawCm.raw leafMain), rem')
  PMain : FieldSlot 0 → Proposal N (nMain N)
  hPMainBase : ∀ i, (PMain i).base = BitYSetup.Field.baseForm N (nMain N) QMain rMain
  hPMainForm : ∀ i, (PMain i).form = leafMain.field
  hPMainCoeff : ∀ i t, ((PMain i).form t).natAbs ≤ N
  wordMain : List Bool
  afterMainProbe : List Bool
  tailProbeMain : List Bool
  hMainExact : (Wave3GAuxOneSlotAndProbeCm.exactBits (probeFuel N)).read afterMainPool =
    some (wordMain, afterMainProbe)
  hwordMain : wordMain = afterMainPool.take (probeFuel N)
  hafterMainProbe : afterMainProbe = afterMainPool.drop (probeFuel N)
  bookMain : LateUniformProbeFamily.Tuple PMain
  hMainProbeRead : (FreshProbeTapeCm.reader PMain
    (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh)).read wordMain =
      some (some bookMain, tailProbeMain)
  hMainProbeGood : LateUniformProbeFamily.Good PMain bookMain
  hMainProbeNotBad : ¬ Bad (LateUniformProbeFamily.Good PMain) (some bookMain)

/-- Stage 3 (GroupedAux pool) unpacked on `afterMainProbe`. -/
structure GroupedPoolOpened {N : ℕ} [NeZero N] (column : Parameters)
    (afterMainProbe : List Bool) : Type where
  gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))
  afterGroupedPool : List Bool
  hGroupedPool : (rGroupedPool column N).read afterMainProbe = some (gs, afterGroupedPool)
  hGroupedAccepted : Wave3GAuxOneSlotAndProbeCm.groupedPoolAccepted N (nGrp N) gs
  a0Grp : RoughInitializedSetupPacket.Accepted (nGrp N)
  aTailGrp : List (RoughInitializedSetupPacket.Accepted (nGrp N))
  hGroupedFields : groupedAcceptedFields N (nGrp N) gs = a0Grp :: aTailGrp
  hmGrpBound : aTailGrp.length ≤ auxGroups N * auxCount column N

/-- Stage 4 (GroupedAux probe) unpacked on `afterGroupedPool`. -/
structure GroupedProbeOpened (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {N : ℕ} [NeZero N]
    (a0Grp : RoughInitializedSetupPacket.Accepted (nGrp N))
    (aTailGrp : List (RoughInitializedSetupPacket.Accepted (nGrp N)))
    (afterGroupedPool : List Bool) : Type where
  hQGrp : ∀ i : FieldSlot aTailGrp.length,
    (SharedProbeTablesCm.field (a0Grp, aTailGrp) rfl i).Q ∈
      FifthIncoming.fieldPrimes (MGrp N)
  hrGrp : ∀ i : FieldSlot aTailGrp.length,
    (SharedProbeTablesCm.field (a0Grp, aTailGrp) rfl i).r ∈
      FifthIncoming.offsets (MGrp N)
  PGrp : FieldSlot aTailGrp.length → Proposal N (nGrp N)
  hPGrpForm : ∀ i, SharedProbeTablesCm.forms (a0Grp, aTailGrp) rfl i = (PGrp i).form
  hPGrpCoeff : ∀ i t, ((PGrp i).form t).natAbs ≤ N
  wordGrp : List Bool
  afterGroupedProbe : List Bool
  tailProbeGrp : List Bool
  hGroupedExact : (Wave3GAuxOneSlotAndProbeCm.exactBits (probeFuel N)).read afterGroupedPool =
    some (wordGrp, afterGroupedProbe)
  hwordGrp : wordGrp = afterGroupedPool.take (probeFuel N)
  hafterGroupedProbe : afterGroupedProbe = afterGroupedPool.drop (probeFuel N)
  bookGrp : LateUniformProbeFamily.Tuple PGrp
  hGroupedProbeRead : (FreshProbeTapeCm.reader PGrp
    (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh)).read wordGrp =
      some (some bookGrp, tailProbeGrp)
  hGroupedProbeGood : LateUniformProbeFamily.Good PGrp bookGrp
  hGroupedProbeNotBad : ¬ Bad (LateUniformProbeFamily.Good PGrp) (some bookGrp)

/-- Stages 5–6 (Wide pool and Wide probe) unpacked on `afterGroupedProbe`. -/
structure WideStageOpened (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {N : ℕ} [NeZero N] (column : Parameters) (afterGroupedProbe : List Bool) : Type where
  QWide : ℕ
  rWide : ℕ
  xsWide : SharedRootDrawCm.Coefficients
  hQWide : QWide ∈ FifthIncoming.fieldPrimes (MWide (B column) N)
  hrWide : rWide ∈ FifthIncoming.offsets (MWide (B column) N)
  hQWideUnit : IsUnit (QWide : ZMod N)
  leafWide : RoughInitializedSetupPacket.Accepted (nWide (B column) N)
  hleafWideQ : leafWide.Q = QWide
  hleafWideR : leafWide.r = rWide
  hleafWideCoeffs : leafWide.coefficients = xsWide
  midWide : List Bool
  afterWidePool : List Bool
  hWideAddr : (FreshAddressTapeCm.reader N (MWide (B column) N)).read
    afterGroupedProbe = some (MainInternalChildLoop.Outcome.row (QWide, rWide), midWide)
  hWideVec : (RoughDyadicCoefficientCursor.vectorReader (SharedRootDrawCm.noise N)
    N.size (nWide (B column) N + 2)).read midWide = some (xsWide, afterWidePool)
  hWideSlotRun : SharedRootDrawCm.slotRun (N := N)
    (BitYSetup.Field.baseForm N (nWide (B column) N)) QWide rWide midWide =
      some (MainInternalChildLoop.Outcome.row leafWide, afterWidePool)
  hWidePool : (rWidePool (B column) N).read afterGroupedProbe =
    some (some ((QWide, rWide), xsWide), afterWidePool)
  hWideAccepted : wideAcceptedField N (nWide (B column) N)
    (some ((QWide, rWide), xsWide)) = some leafWide
  PWide : FieldSlot 0 → Proposal N (nWide (B column) N)
  hPWideBase : ∀ i, (PWide i).base =
    BitYSetup.Field.baseForm N (nWide (B column) N) QWide rWide
  hPWideForm : ∀ i, (PWide i).form = leafWide.field
  hPWideCoeff : ∀ i t, ((PWide i).form t).natAbs ≤ N
  wordWide : List Bool
  afterWideProbe : List Bool
  tailProbeWide : List Bool
  hWideExact : (Wave3GAuxOneSlotAndProbeCm.exactBits (probeFuel N)).read afterWidePool =
    some (wordWide, afterWideProbe)
  hwordWide : wordWide = afterWidePool.take (probeFuel N)
  hafterWideProbe : afterWideProbe = afterWidePool.drop (probeFuel N)
  bookWide : LateUniformProbeFamily.Tuple PWide
  hWideProbeRead : (FreshProbeTapeCm.reader PWide
    (Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh)).read wordWide =
      some (some bookWide, tailProbeWide)
  hWideProbeGood : LateUniformProbeFamily.Good PWide bookWide
  hWideProbeNotBad : ¬ Bad (LateUniformProbeFamily.Good PWide) (some bookWide)

/-- Complete sequential 6-stage setup witness unpacked on `afterA` when no early
Main proper factor occurred and `¬ setupBad` holds. -/
structure SetupOpened (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (column : Parameters) {Bpriv ζpriv : ℚ} {before fresh : ℕ}
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh))
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool) : Type where
  main : MainStageOpened rh grh (N := u * v) column fresh afterA
  groupedPool : GroupedPoolOpened (N := u * v) column main.afterMainProbe
  groupedProbe : GroupedProbeOpened rh grh (N := u * v)
    groupedPool.a0Grp groupedPool.aTailGrp groupedPool.afterGroupedPool
  wide : WideStageOpened rh grh (N := u * v) column groupedProbe.afterGroupedProbe
  hpfxWidePool : (pfxWidePool rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) =
    some (((CofinalIdealPrivatePrefixCm.Result.complete hA,
      some (CofinalMainPoolLawCm.raw main.leafMain)),
      ((some main.wordMain, groupedPool.gs), some groupedProbe.wordGrp)),
      groupedProbe.afterGroupedProbe)
  hpfxAfterSetup : (pfxAfterSetup rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) =
    some (((CofinalIdealPrivatePrefixCm.Result.complete hA,
      some (CofinalMainPoolLawCm.raw main.leafMain)),
      ((((some main.wordMain, groupedPool.gs), some groupedProbe.wordGrp),
        some ((wide.QWide, wide.rWide), wide.xsWide)), some wide.wordWide)),
      wide.afterWideProbe)

end OpenedWitness

set_option maxHeartbeats 1600000 in
/-- Deterministic unpacking of `admit x ∧ ¬ setupBad`: either the Main pool slot
returned an early proper factor `.factor d safe`, or all 6 setup sub-stages
succeeded sequentially on `afterA` producing a full `SetupOpened` witness. -/
theorem not_setupBad_concrete_unpack
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)]
    (odd : Odd (u * v)) (column : Parameters) (Bpriv ζpriv : ℚ) (k before fresh : ℕ)
    (hSc : SetupScales rh grh column k (u * v))
    (x : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh))
    (admit : Seeded (Classes u v) (raw (u * v) Bpriv ζpriv) (before + fresh) → Prop)
    (_hadmit : admit x)
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool)
    (hscreens : (pfxScreens rh grh (x.1, x.2.1)).read (List.ofFn x.2.2) =
      some (.complete hA, afterA))
    (hnot : ¬ setupBad rh grh column Bpriv ζpriv before fresh x)
    (hcapFresh : setupCoinsCap (auxCount column (u * v)) (u * v) ≤ fresh)
    (hlen : fresh ≤ afterA.length) :
    (∃ Q r mid d safe rest,
      (FreshAddressTapeCm.reader (u * v) (MMain (u * v))).read (afterA.take fresh) =
        some (.row (Q, r), mid) ∧
      (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma (u * v) (B column))
        (u * v) (nMain (u * v)) Q r).read mid = some (.factor d safe, rest) ∧
      (FreshAddressTapeCm.reader (u * v) (MMain (u * v))).read afterA =
        some (.row (Q, r), mid ++ afterA.drop fresh) ∧
      (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma (u * v) (B column))
        (u * v) (nMain (u * v)) Q r).read (mid ++ afterA.drop fresh) =
          some (.factor d safe, rest ++ afterA.drop fresh)) ∨
    Nonempty (SetupOpened rh grh column x hA afterA) := by
  let N := u * v
  change SetupScales rh grh column k N at hSc
  change Odd N at odd
  change setupCoinsCap (auxCount column N) N ≤ fresh at hcapFresh
  let cg := Link1AcceptedClosure.production_character_grh grh
  let ok := Wave3GClosedAnalyticWitnessesCm.primeTestCorrect rh grh
  have hprime : ∀ p, NativeLiteralPrimeTest.test p = true ↔ p.Prime := ok
  obtain ⟨hnot1, hnot2, hnot3, hnot4, hnot5, hnot6⟩ :=
    (Wave3GConcreteSetupPhaseClosedCm.not_setupFaultOf _ _ _ _ _ _ x).mp hnot
  have hdMainPool : (rMainPool N (B column)).depth ≤ 20 * N.size ^ 37 :=
    rMainPool_depth_le N (B column) hSc.hpos hSc.h64
      (by have hdeg : 2 * (nMain N + 2) ≤ N.size := hSc.hdeg2Main; omega) hSc.hradMain
  have hdGrpPool : (rGroupedPool column N).depth ≤
      160 * N.size ^ 38 * (auxCount column N + 1) :=
    rGroupedPool_depth_le column N hSc.hpos hSc.h64
      (by have hdeg : 2 * (nGrp N + 2) ≤ N.size := hSc.hdeg2Grp; omega) hSc.hradAux
  have hdWidePool : (rWidePool (B column) N).depth ≤ 20 * N.size ^ 37 :=
    rWidePool_depth_le (B column) N hSc.hpos hSc.h64
      (by have hdeg : 2 * (nWide (B column) N + 2) ≤ N.size := hSc.hdeg2Wide; omega) hSc.hradAux
  have hfieldFits : (rMainPool N (B column)).depth ≤ fresh := by
    have hcapN : setupCoinsCap (auxCount column N) N ≤ fresh := hcapFresh
    unfold setupCoinsCap at hcapN
    omega
  -- Stage 1 dichotomy
  have hdich := Wave3GConcreteSetupPhaseClosedCm.not_eMainPool_dichotomy rh cg
    Bpriv ζpriv (B column) before fresh x hnot1 hA afterA hscreens hfieldFits hlen
  rcases hdich with ⟨QMain, rMain, midT, leafMain, restT, hAddrT, hSlotT, hFieldT⟩ |
      ⟨Q, r, midT, d, safe, restT, hAddrT, hSlotT⟩
  · right
    -- Lift Main pool reads from `afterA.take fresh` to `afterA`
    let midMain := midT ++ afterA.drop fresh
    let afterMainPool := restT ++ afterA.drop fresh
    have hMainAddr : (FreshAddressTapeCm.reader N (MMain N)).read afterA =
        some (.row (QMain, rMain), midMain) :=
      reader_read_of_take (FreshAddressTapeCm.reader N (MMain N)) afterA fresh
        (.row (QMain, rMain)) midT hAddrT
    have hMainSlot : (RetimedMainNoiseSlotCm.reader
        (RetimedMainExactSetupCm.sigma N (B column)) N (nMain N) QMain rMain).read midMain =
        some (.row leafMain, afterMainPool) :=
      reader_read_append (RetimedMainNoiseSlotCm.reader
        (RetimedMainExactSetupCm.sigma N (B column)) N (nMain N) QMain rMain)
        midT (afterA.drop fresh) (.row leafMain) restT hSlotT
    have hMainField : (rMainPool N (B column)).read afterA =
        some (some (CofinalMainPoolLawCm.raw leafMain), afterMainPool) :=
      reader_read_of_take _ afterA fresh (some (CofinalMainPoolLawCm.raw leafMain)) restT hFieldT
    obtain ⟨hQMain, hrMain, hQMainUnit⟩ := CofinalMainPoolAdmissionCm.address hprime hMainAddr
    have hMainSlotBind := hMainSlot
    unfold RetimedMainNoiseSlotCm.reader at hMainSlotBind
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hMainSlotBind
    obtain ⟨xsMain, afterMainPool', hMainVec, hMainDone⟩ := hMainSlotBind
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hMainDone
    obtain ⟨hMainRes, hEqAfter⟩ := hMainDone
    subst hEqAfter
    obtain ⟨hleafMainQ, hleafMainR, hleafMainCoeffs, hleafMainField⟩ := result_row_unpack hMainRes
    let PMain : FieldSlot 0 → Proposal N (nMain N) :=
      fun _ => Wave3GConcreteProbeManySlotsCm.proposalOfDraw odd hSc.hM4Main hQMain hrMain
        leafMain.coefficients
    have hPMainCoeff : ∀ i t, ((PMain i).form t).natAbs ≤ N := by
      intro i t
      rw [Wave3GConcreteProbeManySlotsCm.proposalOfDraw_form, hleafMainCoeffs]
      rw [RoughDyadicCoefficientCursor.read_eq] at hMainVec
      have hdc := listed_decode_drawCoordinate_le (n := nMain N)
        (vector_run_drawCoordinate_le hMainVec)
      exact hSc.hCoeffMain
        (BitOrderedBaseSeed.seed N (nMain N) (MMain N) odd hSc.hM4Main).base
        QMain hQMain rMain hrMain _ hdc t
    -- Remaining length after MainPool
    have hlenAfterMainPool :
        probeFuel N + 160 * N.size ^ 38 * (auxCount column N + 1) +
          probeFuel N + 20 * N.size ^ 37 + probeFuel N ≤ afterMainPool.length := by
      have hrl := Wave3GConcretePublicBudgetRoomCm.read_rest_len _ _ _ _ hMainField
      unfold setupCoinsCap at hcapFresh
      omega
    -- Stage 2: MainProbe
    let wordMain := afterMainPool.take (probeFuel N)
    let afterMainProbe := afterMainPool.drop (probeFuel N)
    have hMainExact : (Wave3GAuxOneSlotAndProbeCm.exactBits (probeFuel N)).read afterMainPool =
        some (wordMain, afterMainProbe) :=
      Wave3GAuxOneSlotAndProbeCm.exactBits_read (probeFuel N) afterMainPool (by omega)
    have hpfx2 : (pfxMainProbe rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) =
        some (((CofinalIdealPrivatePrefixCm.Result.complete hA,
          some (CofinalMainPoolLawCm.raw leafMain)), ()), afterMainPool) := by
      unfold pfxMainProbe pfxOfTail tailMainProbe
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      refine ⟨.complete hA, afterA, hscreens, ?_⟩
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      refine ⟨some (CofinalMainPoolLawCm.raw leafMain), afterMainPool, hMainField, rfl⟩
    have hrMainProbeRead : (rMainProbe N (some (CofinalMainPoolLawCm.raw leafMain))).read
        afterMainPool = some (some wordMain, afterMainProbe) := by
      unfold rMainProbe
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      exact ⟨wordMain, afterMainProbe, hMainExact, rfl⟩
    have hnotBad2 := Wave3GConcreteSetupPhaseClosedCm.not_subStageBad_good
      (pfxMainProbe rh grh column) (fun _ a => rMainProbe N a.1.2)
      (fun _ _ => True) (fun _ a w => badMainProbe rh grh N a.1.2 w)
      x ((.complete hA, some (CofinalMainPoolLawCm.raw leafMain)), ())
      afterMainPool (some wordMain) afterMainProbe hpfx2 trivial hrMainProbeRead hnot2
    have hwordMainLen : (FreshProbeTapeCm.reader PMain ok).depth ≤ wordMain.length := by
      have hd := hSc.hMainDepth PMain hPMainCoeff
      have hl : wordMain.length = probeFuel N := by
        dsimp only [wordMain]
        rw [List.length_take, Nat.min_eq_left (by omega)]
      omega
    obtain ⟨optBookMain, tailProbeMain, hMainProbeOpt⟩ :=
      Wave3GConcreteSetupPhaseClosedCm.reader_read_some_of_depth_le
        (FreshProbeTapeCm.reader PMain ok) wordMain hwordMainLen
    have hMainNotBadOpt : ¬ Bad (LateUniformProbeFamily.Good PMain) optBookMain := by
      intro hbad
      apply hnotBad2
      dsimp only [badMainProbe, CofinalMainPoolLawCm.raw]
      have hQraw : leafMain.Q ∈ FifthIncoming.fieldPrimes (MMain N) := hleafMainQ ▸ hQMain
      have hrraw : leafMain.r ∈ FifthIncoming.offsets (MMain N) := hleafMainR ▸ hrMain
      have hPeq : (fun _ : FieldSlot 0 =>
          Wave3GConcreteProbeManySlotsCm.proposalOfDraw (n := nMain N) odd hSc.hM4Main hQraw hrraw
            leafMain.coefficients) = PMain := by
        funext _
        exact proposalOfDraw_congr odd hSc.hM4Main hQraw hrraw hQMain hrMain
          hleafMainQ hleafMainR rfl
      refine ⟨odd, hSc.hM4Main, hQraw, hrraw, ?_, ?_⟩
      · intro i t
        exact (congrArg (fun Q => ((Q i).form t).natAbs ≤ N) hPeq).mpr (hPMainCoeff i t)
      · rw [hPeq]
        exact ⟨optBookMain, tailProbeMain, hMainProbeOpt, hbad⟩
    obtain ⟨bookMain, hoptMain, hMainProbeGood⟩ := not_bad_unpack hMainNotBadOpt
    rw [hoptMain] at hMainProbeOpt hMainNotBadOpt
    -- Stage 3: GroupedPool
    have hlenAfterMainProbe :
        160 * N.size ^ 38 * (auxCount column N + 1) +
          probeFuel N + 20 * N.size ^ 37 + probeFuel N ≤ afterMainProbe.length := by
      dsimp only [afterMainProbe]
      rw [List.length_drop]
      omega
    obtain ⟨gs, afterGroupedPool, hGroupedPool⟩ :=
      Wave3GConcreteSetupPhaseClosedCm.reader_read_some_of_depth_le
        (rGroupedPool column N) afterMainProbe (hdGrpPool.trans (by omega))
    have hpfx3 : (pfxGroupedPool rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) =
        some (((CofinalIdealPrivatePrefixCm.Result.complete hA,
          some (CofinalMainPoolLawCm.raw leafMain)), some wordMain),
          afterMainProbe) := by
      unfold pfxGroupedPool pfxOfTail tailGroupedPool
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      refine ⟨.complete hA, afterA, hscreens, ?_⟩
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      refine ⟨some (CofinalMainPoolLawCm.raw leafMain), afterMainPool, hMainField, ?_⟩
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      exact ⟨some wordMain, afterMainProbe, hrMainProbeRead, rfl⟩
    have hnotBad3 := Wave3GConcreteSetupPhaseClosedCm.not_subStageBad_good
      (pfxGroupedPool rh grh column) (fun _ _ => rGroupedPool column N)
      (fun _ _ => True)
      (fun _ _ gs' => ¬ Wave3GAuxOneSlotAndProbeCm.groupedPoolAccepted N (nGrp N) gs')
      x ((.complete hA, some (CofinalMainPoolLawCm.raw leafMain)), some wordMain)
      afterMainProbe gs afterGroupedPool hpfx3 trivial hGroupedPool hnot3
    have hGroupedAccepted : Wave3GAuxOneSlotAndProbeCm.groupedPoolAccepted N (nGrp N) gs :=
      Classical.not_not.mp hnotBad3
    have hGrpNeNil : groupedAcceptedFields N (nGrp N) gs ≠ [] :=
      (groupedAcceptedFields_ne_nil_iff gs).mpr hGroupedAccepted
    obtain ⟨a0Grp, aTailGrp, hGroupedFields⟩ :
        ∃ a0 aTail, groupedAcceptedFields N (nGrp N) gs = a0 :: aTail :=
      List.exists_cons_of_ne_nil hGrpNeNil
    obtain ⟨haccLenGrp, hrecGrp⟩ := grouped_pool_read_records hGroupedPool
    have hmGrpBound : aTailGrp.length ≤ auxGroups N * auxCount column N := by
      rw [hGroupedFields, List.length_cons] at haccLenGrp
      omega
    let recAt : FieldSlot aTailGrp.length → RoughInitializedSetupPacket.Accepted (nGrp N) :=
      SharedProbeTablesCm.field (a0Grp, aTailGrp) rfl
    have hrecMem : ∀ i : FieldSlot aTailGrp.length,
        recAt i ∈ groupedAcceptedFields N (nGrp N) gs := by
      intro i
      rw [hGroupedFields]
      cases i with
      | none => exact List.mem_cons_self ..
      | some j => exact List.mem_cons_of_mem _ (List.getElem_mem _)
    have hQGrp : ∀ i : FieldSlot aTailGrp.length,
        (recAt i).Q ∈ FifthIncoming.fieldPrimes (MGrp N) := by
      intro i
      obtain ⟨Q, r, _, _, _, _, _, hQi, _, _, _, haddr, _⟩ := hrecGrp (recAt i) (hrecMem i)
      rw [hQi]
      exact (CofinalMainPoolAdmissionCm.address hprime haddr).1
    have hrGrp : ∀ i : FieldSlot aTailGrp.length,
        (recAt i).r ∈ FifthIncoming.offsets (MGrp N) := by
      intro i
      obtain ⟨Q, r, _, _, _, _, _, _, hri, _, _, haddr, _⟩ := hrecGrp (recAt i) (hrecMem i)
      rw [hri]
      exact (CofinalMainPoolAdmissionCm.address hprime haddr).2.1
    let PGrp : FieldSlot aTailGrp.length → Proposal N (nGrp N) :=
      fun i => Wave3GConcreteProbeManySlotsCm.proposalOfDraw odd hSc.hM4Grp
        (hQGrp i) (hrGrp i) (recAt i).coefficients
    have hPGrpForm : ∀ i, SharedProbeTablesCm.forms (a0Grp, aTailGrp) rfl i = (PGrp i).form := by
      intro i
      obtain ⟨Q, r, xs, _, _, _, _, hQi, hri, hci, hfi, _, _⟩ := hrecGrp (recAt i) (hrecMem i)
      change (recAt i).field = (PGrp i).form
      rw [Wave3GConcreteProbeManySlotsCm.proposalOfDraw_form, hfi, hQi, hri, hci]
    have hPGrpCoeff : ∀ i t, ((PGrp i).form t).natAbs ≤ N := by
      intro i t
      obtain ⟨Q, r, xs, _, _, b3, b4, hQi, hri, hci, _, haddr, hvec⟩ :=
        hrecGrp (recAt i) (hrecMem i)
      obtain ⟨hQ, hr, _⟩ := CofinalMainPoolAdmissionCm.address hprime haddr
      rw [Wave3GConcreteProbeManySlotsCm.proposalOfDraw_form, hQi, hri, hci]
      rw [RoughDyadicCoefficientCursor.read_eq] at hvec
      have hdc := listed_decode_drawCoordinate_le (n := nGrp N)
        (vector_run_drawCoordinate_le hvec)
      exact hSc.hCoeffGrp
        (BitOrderedBaseSeed.seed N (nGrp N) (MGrp N) odd hSc.hM4Grp).base
        Q hQ r hr _ hdc t
    -- Stage 4: GroupedProbe
    have hlenAfterGrpPool :
        probeFuel N + 20 * N.size ^ 37 + probeFuel N ≤ afterGroupedPool.length := by
      have hrl := Wave3GConcretePublicBudgetRoomCm.read_rest_len _ _ _ _ hGroupedPool
      omega
    let wordGrp := afterGroupedPool.take (probeFuel N)
    let afterGroupedProbe := afterGroupedPool.drop (probeFuel N)
    have hGroupedExact : (Wave3GAuxOneSlotAndProbeCm.exactBits (probeFuel N)).read
        afterGroupedPool = some (wordGrp, afterGroupedProbe) :=
      Wave3GAuxOneSlotAndProbeCm.exactBits_read (probeFuel N) afterGroupedPool (by omega)
    have hrGroupedProbeRead : (rGroupedProbe N gs).read afterGroupedPool =
        some (some wordGrp, afterGroupedProbe) := by
      unfold rGroupedProbe
      rw [hGroupedFields, Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      exact ⟨wordGrp, afterGroupedProbe, hGroupedExact, rfl⟩
    have htail4 : (tailGroupedProbe column N
        (.complete hA, some (CofinalMainPoolLawCm.raw leafMain))).read afterMainPool =
        some ((some wordMain, gs), afterGroupedPool) := by
      unfold tailGroupedProbe
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      refine ⟨some wordMain, afterMainProbe, hrMainProbeRead, ?_⟩
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      exact ⟨gs, afterGroupedPool, hGroupedPool, rfl⟩
    have hpfx4 : (pfxGroupedProbe rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) =
        some (((.complete hA, some (CofinalMainPoolLawCm.raw leafMain)), (some wordMain, gs)),
          afterGroupedPool) := by
      unfold pfxGroupedProbe pfxOfTail
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      refine ⟨.complete hA, afterA, hscreens, ?_⟩
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      refine ⟨some (CofinalMainPoolLawCm.raw leafMain), afterMainPool, hMainField, ?_⟩
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      exact ⟨(some wordMain, gs), afterGroupedPool, htail4, rfl⟩
    have hnotBad4 := Wave3GConcreteSetupPhaseClosedCm.not_subStageBad_good
      (pfxGroupedProbe rh grh column) (fun _ a => rGroupedProbe N a.2.2)
      (fun _ _ => True) (fun _ a w => badGroupedProbe rh grh column N a.2.2 w)
      x ((.complete hA, some (CofinalMainPoolLawCm.raw leafMain)), (some wordMain, gs))
      afterGroupedPool (some wordGrp) afterGroupedProbe hpfx4 trivial hrGroupedProbeRead hnot4
    have hwordGrpLen : (FreshProbeTapeCm.reader PGrp ok).depth ≤ wordGrp.length := by
      have hd := hSc.hGrpDepth PGrp hmGrpBound hPGrpCoeff
      have hl : wordGrp.length = probeFuel N := by
        dsimp only [wordGrp]
        rw [List.length_take, Nat.min_eq_left (by omega)]
      omega
    obtain ⟨optBookGrp, tailProbeGrp, hGroupedProbeOpt⟩ :=
      Wave3GConcreteSetupPhaseClosedCm.reader_read_some_of_depth_le
        (FreshProbeTapeCm.reader PGrp ok) wordGrp hwordGrpLen
    have hGrpNotBadOpt : ¬ Bad (LateUniformProbeFamily.Good PGrp) optBookGrp := by
      intro hbad
      apply hnotBad4
      unfold badGroupedProbe
      rw [hGroupedFields]
      exact ⟨hmGrpBound, odd, hSc.hM4Grp, hQGrp, hrGrp, hPGrpCoeff,
        ⟨optBookGrp, tailProbeGrp, hGroupedProbeOpt, hbad⟩⟩
    obtain ⟨bookGrp, hoptGrp, hGroupedProbeGood⟩ := not_bad_unpack hGrpNotBadOpt
    rw [hoptGrp] at hGroupedProbeOpt hGrpNotBadOpt
    -- Stage 5: WidePool
    have hlenAfterGrpProbe :
        20 * N.size ^ 37 + probeFuel N ≤ afterGroupedProbe.length := by
      dsimp only [afterGroupedProbe]
      rw [List.length_drop]
      omega
    obtain ⟨outWide, afterWidePool, hWidePool⟩ :=
      Wave3GConcreteSetupPhaseClosedCm.reader_read_some_of_depth_le
        (rWidePool (B column) N) afterGroupedProbe (hdWidePool.trans (by omega))
    have htail5 : (tailWidePool column N
        (.complete hA, some (CofinalMainPoolLawCm.raw leafMain))).read afterMainPool =
        some (((some wordMain, gs), some wordGrp), afterGroupedProbe) := by
      unfold tailWidePool
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      refine ⟨(some wordMain, gs), afterGroupedPool, htail4, ?_⟩
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      exact ⟨some wordGrp, afterGroupedProbe, hrGroupedProbeRead, rfl⟩
    have hpfx5 : (pfxWidePool rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) =
        some (((.complete hA, some (CofinalMainPoolLawCm.raw leafMain)),
          ((some wordMain, gs), some wordGrp)), afterGroupedProbe) := by
      unfold pfxWidePool pfxOfTail
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      refine ⟨.complete hA, afterA, hscreens, ?_⟩
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      refine ⟨some (CofinalMainPoolLawCm.raw leafMain), afterMainPool, hMainField, ?_⟩
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      exact ⟨((some wordMain, gs), some wordGrp), afterGroupedProbe, htail5, rfl⟩
    have hnotBad5 := Wave3GConcreteSetupPhaseClosedCm.not_subStageBad_good
      (pfxWidePool rh grh column) (fun _ _ => rWidePool (B column) N)
      (fun _ _ => True)
      (fun _ _ ow => ¬ Wave3GAuxOneSlotAndProbeCm.slotAccepted N (nWide (B column) N) ow)
      x ((.complete hA, some (CofinalMainPoolLawCm.raw leafMain)),
        ((some wordMain, gs), some wordGrp))
      afterGroupedProbe outWide afterWidePool hpfx5 trivial hWidePool hnot5
    have hWideSlotAcc : Wave3GAuxOneSlotAndProbeCm.slotAccepted N (nWide (B column) N) outWide :=
      Classical.not_not.mp hnotBad5
    obtain ⟨leafWide, QWide, rWide, xsWide, rfl, hWideRes⟩ := hWideSlotAcc
    have hWidePoolBind := hWidePool
    unfold rWidePool FreshAuxReachedLawCm.reader at hWidePoolBind
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hWidePoolBind
    obtain ⟨addrOutW, midWide, hWideAddrRaw, hWideRest⟩ := hWidePoolBind
    cases addrOutW with
    | failed => simp [Reader.read] at hWideRest
    | factor _ _ => simp [Reader.read] at hWideRest
    | row pairW =>
      rcases pairW with ⟨QW', rW'⟩
      dsimp only at hWideRest
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hWideRest
      obtain ⟨xsW', afterW', hWideVec, hWideDone⟩ := hWideRest
      simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hWideDone
      obtain ⟨⟨⟨hQW, hrW⟩, hxsW⟩, hafterW⟩ := hWideDone
      rw [hQW, hrW] at hWideAddrRaw
      rw [hxsW, hafterW] at hWideVec
      obtain ⟨hQWide, hrWide, hQWideUnit⟩ :=
        CofinalMainPoolAdmissionCm.address hprime hWideAddrRaw
      obtain ⟨hleafWideQ, hleafWideR, hleafWideCoeffs, hleafWideField⟩ :=
        result_row_unpack hWideRes
      have hWideSlotRun : SharedRootDrawCm.slotRun (N := N)
          (BitYSetup.Field.baseForm N (nWide (B column) N)) QWide rWide midWide =
          some (.row leafWide, afterWidePool) := by
        rw [← SharedRootDrawCm.slot_read]
        unfold SharedRootDrawCm.slotReader
        rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
        exact ⟨xsWide, afterWidePool, hWideVec, by simp [Reader.read, hWideRes]⟩
      have hWideAccepted : wideAcceptedField N (nWide (B column) N)
          (some ((QWide, rWide), xsWide)) = some leafWide := by
        simp [wideAcceptedField, hWideRes]
      let PWide : FieldSlot 0 → Proposal N (nWide (B column) N) :=
        fun _ => Wave3GConcreteProbeManySlotsCm.proposalOfDraw odd hSc.hM4Wide
          hQWide hrWide xsWide
      have hPWideCoeff : ∀ i t, ((PWide i).form t).natAbs ≤ N := by
        intro i t
        rw [Wave3GConcreteProbeManySlotsCm.proposalOfDraw_form]
        have hvecRun := hWideVec
        rw [RoughDyadicCoefficientCursor.read_eq] at hvecRun
        have hdc := listed_decode_drawCoordinate_le (n := nWide (B column) N)
          (vector_run_drawCoordinate_le hvecRun)
        exact hSc.hCoeffWide
          (BitOrderedBaseSeed.seed N (nWide (B column) N) (MWide (B column) N)
            odd hSc.hM4Wide).base
          QWide hQWide rWide hrWide _ hdc t
      -- Stage 6: WideProbe
      have hlenAfterWidePool : probeFuel N ≤ afterWidePool.length := by
        have hrl := Wave3GConcretePublicBudgetRoomCm.read_rest_len _ _ _ _ hWidePool
        omega
      let wordWide := afterWidePool.take (probeFuel N)
      let afterWideProbe := afterWidePool.drop (probeFuel N)
      have hWideExact : (Wave3GAuxOneSlotAndProbeCm.exactBits (probeFuel N)).read afterWidePool =
          some (wordWide, afterWideProbe) :=
        Wave3GAuxOneSlotAndProbeCm.exactBits_read (probeFuel N) afterWidePool hlenAfterWidePool
      have hrWideProbeRead : (rWideProbe (B column) N (some ((QWide, rWide), xsWide))).read
          afterWidePool = some (some wordWide, afterWideProbe) := by
        unfold rWideProbe
        rw [hWideAccepted, Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
        exact ⟨wordWide, afterWideProbe, hWideExact, rfl⟩
      have htail6 : (tailWideProbe column N
          (.complete hA, some (CofinalMainPoolLawCm.raw leafMain))).read afterMainPool =
          some ((((some wordMain, gs), some wordGrp), some ((QWide, rWide), xsWide)),
            afterWidePool) := by
        unfold tailWideProbe
        rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
        refine ⟨((some wordMain, gs), some wordGrp), afterGroupedProbe, htail5, ?_⟩
        rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
        exact ⟨some ((QWide, rWide), xsWide), afterWidePool, hWidePool, rfl⟩
      have hpfx6 : (pfxWideProbe rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) =
          some (((.complete hA, some (CofinalMainPoolLawCm.raw leafMain)),
            (((some wordMain, gs), some wordGrp), some ((QWide, rWide), xsWide))),
            afterWidePool) := by
        unfold pfxWideProbe pfxOfTail
        rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
        refine ⟨.complete hA, afterA, hscreens, ?_⟩
        rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
        refine ⟨some (CofinalMainPoolLawCm.raw leafMain), afterMainPool, hMainField, ?_⟩
        rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
        exact ⟨(((some wordMain, gs), some wordGrp), some ((QWide, rWide), xsWide)),
          afterWidePool, htail6, rfl⟩
      have hnotBad6 := Wave3GConcreteSetupPhaseClosedCm.not_subStageBad_good
        (pfxWideProbe rh grh column) (fun _ a => rWideProbe (B column) N a.2.2)
        (fun _ _ => True) (fun _ a w => badWideProbe rh grh (B column) N a.2.2 w)
        x ((.complete hA, some (CofinalMainPoolLawCm.raw leafMain)),
          (((some wordMain, gs), some wordGrp), some ((QWide, rWide), xsWide)))
        afterWidePool (some wordWide) afterWideProbe hpfx6 trivial hrWideProbeRead hnot6
      have hwordWideLen : (FreshProbeTapeCm.reader PWide ok).depth ≤ wordWide.length := by
        have hd := hSc.hWideDepth PWide hPWideCoeff
        have hl : wordWide.length = probeFuel N := by
          dsimp only [wordWide]
          rw [List.length_take, Nat.min_eq_left hlenAfterWidePool]
        omega
      obtain ⟨optBookWide, tailProbeWide, hWideProbeOpt⟩ :=
        Wave3GConcreteSetupPhaseClosedCm.reader_read_some_of_depth_le
          (FreshProbeTapeCm.reader PWide ok) wordWide hwordWideLen
      have hWideNotBadOpt : ¬ Bad (LateUniformProbeFamily.Good PWide) optBookWide := by
        intro hbad
        apply hnotBad6
        unfold badWideProbe
        rw [hWideAccepted]
        have hQl : leafWide.Q ∈ FifthIncoming.fieldPrimes (MWide (B column) N) :=
          hleafWideQ ▸ hQWide
        have hrl : leafWide.r ∈ FifthIncoming.offsets (MWide (B column) N) :=
          hleafWideR ▸ hrWide
        have hPeq : (fun _ : FieldSlot 0 =>
            Wave3GConcreteProbeManySlotsCm.proposalOfDraw (n := nWide (B column) N)
              odd hSc.hM4Wide hQl hrl leafWide.coefficients) = PWide := by
          funext _
          exact proposalOfDraw_congr odd hSc.hM4Wide hQl hrl hQWide hrWide
            hleafWideQ hleafWideR hleafWideCoeffs
        refine ⟨odd, hSc.hM4Wide, hQl, hrl, ?_, ?_⟩
        · intro i t
          exact (congrArg (fun Q => ((Q i).form t).natAbs ≤ N) hPeq).mpr (hPWideCoeff i t)
        · rw [hPeq]
          exact ⟨optBookWide, tailProbeWide, hWideProbeOpt, hbad⟩
      obtain ⟨bookWide, hoptWide, hWideProbeGood⟩ := not_bad_unpack hWideNotBadOpt
      rw [hoptWide] at hWideProbeOpt hWideNotBadOpt
      have hpfxAfterSetup : (pfxAfterSetup rh grh column (x.1, x.2.1)).read (List.ofFn x.2.2) =
          some (((.complete hA, some (CofinalMainPoolLawCm.raw leafMain)),
            ((((some wordMain, gs), some wordGrp), some ((QWide, rWide), xsWide)),
              some wordWide)), afterWideProbe) := by
        unfold pfxAfterSetup pfxOfTail tailAfterSetup
        rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
        refine ⟨.complete hA, afterA, hscreens, ?_⟩
        rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
        refine ⟨some (CofinalMainPoolLawCm.raw leafMain), afterMainPool, hMainField, ?_⟩
        rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
        refine ⟨((((some wordMain, gs), some wordGrp), some ((QWide, rWide), xsWide)),
          some wordWide), afterWideProbe, ?_, rfl⟩
        rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
        refine ⟨(((some wordMain, gs), some wordGrp), some ((QWide, rWide), xsWide)),
          afterWidePool, htail6, ?_⟩
        rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
        exact ⟨some wordWide, afterWideProbe, hrWideProbeRead, rfl⟩
      exact ⟨{
        main := {
          QMain := QMain
          rMain := rMain
          hQMain := hQMain
          hrMain := hrMain
          hQMainUnit := hQMainUnit
          leafMain := leafMain
          hleafMainQ := hleafMainQ
          hleafMainR := hleafMainR
          midMain := midMain
          afterMainPool := afterMainPool
          hMainAddr := hMainAddr
          hMainSlot := hMainSlot
          hMainField := hMainField
          hMainFieldTake := ⟨restT, hFieldT⟩
          PMain := PMain
          hPMainBase := fun _ => Wave3GConcreteProbeManySlotsCm.proposalOfDraw_base ..
          hPMainForm := fun _ => by
            rw [Wave3GConcreteProbeManySlotsCm.proposalOfDraw_form, hleafMainField, hleafMainCoeffs]
          hPMainCoeff := hPMainCoeff
          wordMain := wordMain
          afterMainProbe := afterMainProbe
          tailProbeMain := tailProbeMain
          hMainExact := hMainExact
          hwordMain := rfl
          hafterMainProbe := rfl
          bookMain := bookMain
          hMainProbeRead := hMainProbeOpt
          hMainProbeGood := hMainProbeGood
          hMainProbeNotBad := hMainNotBadOpt
        }
        groupedPool := {
          gs := gs
          afterGroupedPool := afterGroupedPool
          hGroupedPool := hGroupedPool
          hGroupedAccepted := hGroupedAccepted
          a0Grp := a0Grp
          aTailGrp := aTailGrp
          hGroupedFields := hGroupedFields
          hmGrpBound := hmGrpBound
        }
        groupedProbe := {
          hQGrp := hQGrp
          hrGrp := hrGrp
          PGrp := PGrp
          hPGrpForm := hPGrpForm
          hPGrpCoeff := hPGrpCoeff
          wordGrp := wordGrp
          afterGroupedProbe := afterGroupedProbe
          tailProbeGrp := tailProbeGrp
          hGroupedExact := hGroupedExact
          hwordGrp := rfl
          hafterGroupedProbe := rfl
          bookGrp := bookGrp
          hGroupedProbeRead := hGroupedProbeOpt
          hGroupedProbeGood := hGroupedProbeGood
          hGroupedProbeNotBad := hGrpNotBadOpt
        }
        wide := {
          QWide := QWide
          rWide := rWide
          xsWide := xsWide
          hQWide := hQWide
          hrWide := hrWide
          hQWideUnit := hQWideUnit
          leafWide := leafWide
          hleafWideQ := hleafWideQ
          hleafWideR := hleafWideR
          hleafWideCoeffs := hleafWideCoeffs
          midWide := midWide
          afterWidePool := afterWidePool
          hWideAddr := hWideAddrRaw
          hWideVec := hWideVec
          hWideSlotRun := hWideSlotRun
          hWidePool := hWidePool
          hWideAccepted := hWideAccepted
          PWide := PWide
          hPWideBase := fun _ => Wave3GConcreteProbeManySlotsCm.proposalOfDraw_base ..
          hPWideForm := fun _ => by
            rw [Wave3GConcreteProbeManySlotsCm.proposalOfDraw_form, hleafWideField]
          hPWideCoeff := hPWideCoeff
          wordWide := wordWide
          afterWideProbe := afterWideProbe
          tailProbeWide := tailProbeWide
          hWideExact := hWideExact
          hwordWide := rfl
          hafterWideProbe := rfl
          bookWide := bookWide
          hWideProbeRead := hWideProbeOpt
          hWideProbeGood := hWideProbeGood
          hWideProbeNotBad := hWideNotBadOpt
        }
        hpfxWidePool := hpfx5
        hpfxAfterSetup := hpfxAfterSetup
      }⟩
  · left
    exact ⟨Q, r, midT, d, safe, restT, hAddrT, hSlotT,
      reader_read_of_take (FreshAddressTapeCm.reader N (MMain N)) afterA fresh
        (.row (Q, r)) midT hAddrT,
      reader_read_append (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma N (B column))
        N (nMain N) Q r) midT (afterA.drop fresh) (.factor d safe) restT hSlotT⟩

end Wave3GConcreteOpeningWiringCm

#print axioms Wave3GConcreteOpeningWiringCm.exactBits_readEvent_mean
#print axioms Wave3GConcreteOpeningWiringCm.reader_read_take_fst
#print axioms Wave3GConcreteOpeningWiringCm.reader_read_append
#print axioms Wave3GConcreteOpeningWiringCm.eMainProbe
#print axioms Wave3GConcreteOpeningWiringCm.eGroupedPool
#print axioms Wave3GConcreteOpeningWiringCm.eGroupedProbe
#print axioms Wave3GConcreteOpeningWiringCm.eWidePool
#print axioms Wave3GConcreteOpeningWiringCm.eWideProbe
#print axioms Wave3GConcreteOpeningWiringCm.setupBad
#print axioms Wave3GConcreteOpeningWiringCm.setup_scales_eventual
#print axioms Wave3GConcreteOpeningWiringCm.setupBad_eventual
#print axioms Wave3GConcreteOpeningWiringCm.setupBad_room_eventual
#print axioms Wave3GConcreteOpeningWiringCm.not_setupBad_concrete_unpack
