/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOversampleConditionalAssemblyCm
public import CofinalOversamplePointwiseCoverageCm
public import CofinalOversampleMainTrimCm
public import CofinalOddNarrowRunCm
public import CofinalPrivateOversampleAdmissionCm
public import CofinalGuardedIdealCRTCm

@[expose] public section

/-! Install the reached phase failure events and oversampled chronological
admission event (`CofinalPrivateOversampleAdmissionCm.admitted`) in the
oversampled Wide-first production floor. -/
noncomputable section
namespace CofinalOversampleProductionObservedCm

open BitTape Filter Real IntegerInputScales
open FairStoppedSuffix FairStoppedSuffix.Reader
open FixedCofinalParametersCm (Parameters privateQuery)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalSelectedNativePlanCm (knobs probe rest)
open CofinalScheduleBudgetSplitCm (publicBudget)
open ScheduledNativeClockCm (generator)
open CofinalGuardedIdealCRTCm (View)
open CofinalIdealWinningFloorCm (Seeded seedWins)
open CofinalGuardedIdealFloorCm (original priced)
open KalaiClassLaw (Reduced)
open KalaiCompositeRow (Classes classEquiv)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens fixed_body)
open ReachedPrivatePlanAgreement (fixed)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenMask (Mask)
open PrivateVirtualUniform (prob)
open AdaptiveClassDraw (ideal)
open BatchStageTraceCm (Phase)
open NumericPrivateOversamplePaidHistoryCm (fitsQuery result)

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 8900000
set_option synthInstance.maxSize 168000

def checked :=
  CofinalOversampledWideFirstCoreCm.checked CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

def source (privateRates : Parameters) (k : ℕ) (pos : 0 < u * v) :=
  CofinalHistoryWinningLandingCm.source generator (privateQuery privateRates (u * v) pos) k

def privateOut (column privateRates : Parameters) (margin : ℚ) (k : ℕ) (pos : 0 < u * v)
    (seed : Reduced (u * v)) (h : History) :=
  result (fitsQuery privateRates (u * v) pos)
    (knobs column margin) (probe column margin) (rest column margin)
    (source privateRates k pos) seed h

def failed (column privateRates : Parameters) (margin : ℚ) (k : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {fuel : ℕ} (p : Phase) (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) fuel) : Prop :=
  CofinalOversamplePointwiseCoverageCm.failed CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
    (source privateRates k pos) (publicBudget k (u * v)) (privateOut column privateRates margin k pos)
    rh grh p x

def returnedWinner (column privateRates : Parameters) (margin : ℚ) (k : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {fuel : ℕ} (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) fuel) : Prop :=
  ∃ (h : History) (after used tail : List Bool)
    (state : Store (CofinalPublicWinningTailCm.Full checked) Cell) (work : ℕ),
    (screens rh grh (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) empty).read
      (List.ofFn x.2.2) = some (.complete h, after) ∧
    after = used ++ tail ∧ work ≤ publicBudget k (u * v) ∧ state (.inl Compact.Stack.flag) = [Cell.bit true] ∧
    let land := CofinalOversampledWideFirstCoreCm.landing
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
      (source privateRates k pos) (privateOut column privateRates margin k pos (classEquiv.symm x.1) h)
    Draw.Runs checked.raw.rule land.pc land.store checked.raw.done state used work

theorem forward_win (column privateRates : Parameters) (margin : ℚ) (k : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {fuel : ℕ} {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) fuel}
    (winning : returnedWinner column privateRates margin k pos rh grh x) :
    let finish := CofinalOversampleClosedReplayCm.finish
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
      column privateRates margin (u * v) k pos
    seedWins classEquiv.symm (original (u := u) (v := v) (B privateRates) (ζ privateRates) rh grh finish) x := by
  intro finish
  obtain ⟨h, after, used, tail, state, work, seenPrivate, cut, fits, factor, ran⟩ := winning
  have pubWin := CofinalPublicForwardClockCm.winner checked
    (CofinalOversampledWideFirstCoreCm.landing CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
      (source privateRates k pos) (privateOut column privateRates margin k pos (classEquiv.symm x.1) h))
    (publicBudget k (u * v)) ran fits factor tail
  refine ⟨true, tail, ?_, rfl⟩
  unfold original
  have seenPrivate' : (screens rh grh (classEquiv.symm x.1) (⇑classEquiv.symm ∘ x.2.1) empty).read (List.ofFn x.2.2) =
      some (.complete h, after) := seenPrivate
  rw [fixed_body, Reader.execute_bind, seenPrivate']
  change (finish (classEquiv.symm x.1) h).read after = some (true, tail)
  rw [cut]
  exact pubWin

def earlyPrivateWinner (privateRates : Parameters) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {fuel : ℕ} (x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) fuel) : Prop :=
  ∃ after, (screens rh grh (classEquiv.symm x.1) (fun i => classEquiv.symm (x.2.1 i)) empty).read
    (List.ofFn x.2.2) = some (.early true, after)

theorem forward_early (column privateRates : Parameters) (margin : ℚ) (k : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {fuel : ℕ} {x : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) fuel}
    (winning : earlyPrivateWinner privateRates rh grh x) :
    let finish := CofinalOversampleClosedReplayCm.finish
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
      column privateRates margin (u * v) k pos
    seedWins classEquiv.symm (original (u := u) (v := v) (B privateRates) (ζ privateRates) rh grh finish) x := by
  intro finish
  obtain ⟨after, seen⟩ := winning
  refine ⟨true, after, ?_, rfl⟩
  unfold original
  have seen' : (screens rh grh (classEquiv.symm x.1) (⇑classEquiv.symm ∘ x.2.1) empty).read (List.ofFn x.2.2) =
      some (.early true, after) := seen
  rw [fixed_body, Reader.execute_bind, seen']
  rfl

theorem quota (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (B ζ : ℚ) (before fresh : ℕ) (mask : List Bool → Mask (u * v))
    (x : Seeded (Classes u v) (raw (u * v) B ζ) (before + fresh))
    (admit : CofinalPrivateOversampleAdmissionCm.admitted rh grh B ζ before fresh mask x) :
    Wave3GPrivateTenArray64.visitRoom B ζ x.1 x.2.1 := by
  obtain ⟨res, tail, seen, hit1, _⟩ := admit
  exact CofinalChronologicalCleanAdmissionCm.quota rh grh B ζ before fresh mask x ⟨res, tail, seen, hit1⟩

variable [NeZero (u * v)]

theorem floor [Nonempty (Reduced (u * v))]
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (before fresh budget : ℕ) (mask : List Bool → Mask (u * v))
    (odd : Odd (u * v)) (cop : u.Coprime (3 * v))
    (crt : View u v (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh) budget)
    (spill : Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh) → Prop)
    (fault : Phase → Seeded (Classes u v) (raw (u * v) (B privateRates) (ζ privateRates)) (before + fresh) → Prop) :
    let finish := CofinalOversampleClosedReplayCm.finish
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
      column privateRates margin (u * v) k pos
    let admit := CofinalPrivateOversampleAdmissionCm.admitted rh grh
      (B privateRates) (ζ privateRates) before fresh mask
    let nativeFault := failed column privateRates margin k pos rh grh (fuel := before + fresh)
    (∀ seed (draws : Fin (raw (u * v) (B privateRates) (ζ privateRates)) → Reduced (u * v)),
      (fixed (priced (u := u) (v := v) (B privateRates) (ζ privateRates) rh grh finish seed) draws).depth ≤ before + fresh) →
    (1/4 : ℝ) * exp (-((ζ privateRates : ℝ)/32) * H (u * v)) ≤ prob admit →
    (∀ x, (∃ p, nativeFault p x) → ∃ p, fault p x) →
    (∀ x, fault .reconstruction x → ∃ p, nativeFault p x) →
    (∀ p, p ≠ .reconstruction → prob (fun x => admit x ∧ fault p x) ≤ Wave3GConstantBatch.phasePrice p * prob admit) →
    (∀ x, crt.admitted x → admit x) →
    prob spill ≤ (3/50 : ℝ) * prob admit →
    (∀ x, admit x ∧ fault .reconstruction x → crt.admitted x ∨ spill x) →
    (∀ x, crt.returned x → earlyPrivateWinner privateRates rh grh x ∨
      returnedWinner column privateRates margin k pos rh grh x) →
    (1/25 : ℝ) * ((1/4 : ℝ) * exp (-((ζ privateRates : ℝ)/32) * H (u * v))) ≤
      ideal (CofinalOversampleClosedReplayCm.plan
        CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
        column privateRates margin k rh grh pos) := by
  intro finish admit nativeFault fits mass priorityCover reconSub earlier inside spillPrice ready replay
  refine CofinalGuardedIdealCRTCm.floor (B privateRates) (ζ privateRates) rh grh finish fits
    crt odd cop admit spill
    (fun x h => quota rh grh (B privateRates) (ζ privateRates) before fresh mask x h)
    fault _ mass ?_ earlier inside spillPrice ?_
  · intro x inAdmit lost
    have visits := quota rh grh (B privateRates) (ζ privateRates) before fresh mask x inAdmit
    have hasNative := CofinalOversamplePointwiseCoverageCm.covered (B privateRates) (ζ privateRates) rh grh
      CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
      (source privateRates k pos) (publicBudget k (u * v))
      (privateOut column privateRates margin k pos) fits x visits lost
    exact priorityCover x hasNative
  · intro x bad
    rcases ready x bad with crtReady | overflow
    · refine Or.inl ⟨crtReady, ?_⟩
      intro returned
      obtain ⟨p, hp⟩ := reconSub x bad.2
      have noWin := CofinalOversamplePointwiseCoverageCm.failed_no_factor
        (B privateRates) (ζ privateRates) rh grh
        CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
        (source privateRates k pos) (publicBudget k (u * v))
        (privateOut column privateRates margin k pos) hp
      rcases replay x returned with early | continued
      · exact noWin (forward_early column privateRates margin k pos rh grh early)
      · exact noWin (forward_win column privateRates margin k pos rh grh continued)
    · exact Or.inr overflow

end CofinalOversampleProductionObservedCm

#print axioms CofinalOversampleProductionObservedCm.forward_win
#print axioms CofinalOversampleProductionObservedCm.forward_early
#print axioms CofinalOversampleProductionObservedCm.floor
