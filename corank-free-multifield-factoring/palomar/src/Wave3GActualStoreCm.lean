/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOversampleProductionObservedCm
public import CofinalNativeCRTOutputCm
public import ReachedPublicBlockReadbackCm
public import Wave3GRealizedCRTViewCm
public import Batteries.Tactic.OpenPrivate
import all ReachedPublicBlockReaderCm

@[expose] public section

/-! Concrete public output store `actualStore` for the oversampled Wide-first
checked core: runs the private screen prefix on `a`, returning a winning flag
on `.early true` and otherwise running the bounded public evaluator for
`publicBudget k (u * v)` ticks from `CofinalOversampledWideFirstCoreCm.landing`. -/
noncomputable section
namespace Wave3GActualStoreCm

open BitTape
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalScheduleBudgetSplitCm (publicBudget)
open CofinalPrivateHistoryPlanCm (History empty)
open CofinalIdealPrivatePrefixCm (screens)
open CofinalOversampleProductionObservedCm (checked source privateOut earlyPrivateWinner returnedWinner)
open CofinalGuardedIdealCRTCm (Sample)
open KalaiCompositeRow (Classes classEquiv)
open ReachedCRTAdaptiveReblockCm (Draws)
open ReachedNarrowCRTFibreCm (wins)
open Wave3GPrivateTenCenteredVisit (raw)
open private follow terminal_read from ReachedPublicBlockReaderCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

/-- Concrete Compact output store extracted from the private screen prefix and
bounded public execution on `(start, draws, a)`. -/
def actualStore
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (start : Classes u v)
    (draws : Draws u v (raw (u * v) (B privateRates) (ζ privateRates)))
    (a : List Bool) : Store Compact.Stack Cell :=
  letI : DecidableEq checked.raw.PC := Classical.decEq _
  match (screens rh grh (classEquiv.symm start) (fun i => classEquiv.symm (draws i)) empty).read a with
  | some (.early true, _) => fun | .flag => [Cell.bit true] | _ => []
  | some (.complete h, after) =>
      let land := CofinalOversampledWideFirstCoreCm.landing
        CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
        (source privateRates k pos)
        (privateOut column privateRates margin k pos (classEquiv.symm start) h)
      match (FairStoppedSuffix.Reader.bounded
          (ReachedPublicBlockReaderCm.instruction checked.raw.rule checked.raw.done)
          (publicBudget k (u * v)) (land.pc, land.store)).read after with
      | some (some state, _) => fun i => state (.inl i)
      | _ => fun _ => []
  | _ => fun _ => []

/-- Any `.early true` private screen return produces a winning mounted store. -/
theorem actualStore_of_early
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (start : Classes u v)
    (draws : Draws u v (raw (u * v) (B privateRates) (ζ privateRates)))
    (a after : List Bool)
    (hearly : (screens rh grh (classEquiv.symm start)
      (fun i => classEquiv.symm (draws i)) empty).read a = some (.early true, after)) :
    wins (CofinalNativeCRTOutputCm.mount
      (actualStore column privateRates margin k pos rh grh start draws a)) := by
  rw [CofinalNativeCRTOutputCm.winner]
  unfold actualStore
  rw [hearly]

/-- Any bounded `Draw.Runs` from `landing` to `checked.raw.done` on `after = used ++ tail`
determines `actualStore` to be `fun i => state (.inl i)`. -/
theorem actualStore_of_runs
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (start : Classes u v)
    (draws : Draws u v (raw (u * v) (B privateRates) (ζ privateRates)))
    (a : List Bool) (h : History) (after used tail : List Bool)
    (state : Store (CofinalPublicWinningTailCm.Full checked) Cell) (work : ℕ)
    (hcomp : (screens rh grh (classEquiv.symm start)
      (fun i => classEquiv.symm (draws i)) empty).read a = some (.complete h, after))
    (hcut : after = used ++ tail)
    (hfits : work ≤ publicBudget k (u * v))
    (hran : Draw.Runs checked.raw.rule
      (CofinalOversampledWideFirstCoreCm.landing
        CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
        (source privateRates k pos)
        (privateOut column privateRates margin k pos (classEquiv.symm start) h)).pc
      (CofinalOversampledWideFirstCoreCm.landing
        CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
        (source privateRates k pos)
        (privateOut column privateRates margin k pos (classEquiv.symm start) h)).store
      checked.raw.done state used work) :
    actualStore column privateRates margin k pos rh grh start draws a =
      fun i => state (.inl i) := by
  letI : DecidableEq checked.raw.PC := Classical.decEq _
  obtain ⟨u0, hu0, hfol⟩ := follow checked.raw.rule checked.raw.done checked.raw.stopped hran
  have hle : u0 ≤ publicBudget k (u * v) := hu0.trans hfits
  have heval := hfol (publicBudget k (u * v) - u0) tail
  rw [Nat.add_sub_of_le hle, terminal_read, ← hcut] at heval
  unfold actualStore
  rw [hcomp]
  dsimp only
  rw [heval]

/-- Whenever `actualStore` has `.flag = [.bit true]`, the sample is either an
`earlyPrivateWinner` or a `returnedWinner`. -/
theorem actualStore_flagWins
    (column privateRates : Parameters) (margin : ℚ) (k : ℕ) (pos : 0 < u * v)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {fuel : ℕ}
    (x : Sample u v (raw (u * v) (B privateRates) (ζ privateRates)) fuel)
    (hflag : actualStore column privateRates margin k pos rh grh x.1 x.2.1 (List.ofFn x.2.2)
      Compact.Stack.flag = [Cell.bit true]) :
    earlyPrivateWinner privateRates rh grh x ∨
      returnedWinner column privateRates margin k pos rh grh x := by
  letI : DecidableEq checked.raw.PC := Classical.decEq _
  unfold actualStore at hflag
  cases hscr : (screens rh grh (classEquiv.symm x.1)
      (fun i => classEquiv.symm (x.2.1 i)) empty).read (List.ofFn x.2.2) with
  | none =>
    rw [hscr] at hflag
    cases hflag
  | some res =>
    rcases res with ⟨r, after⟩
    cases r with
    | early b =>
      cases b with
      | false =>
        rw [hscr] at hflag
        cases hflag
      | true =>
        exact Or.inl ⟨after, hscr⟩
    | complete h =>
      rw [hscr] at hflag
      dsimp only at hflag
      let land := CofinalOversampledWideFirstCoreCm.landing
        CofinalOddNarrowRunCm.block CofinalOversampleMainTrimCm.block
        (source privateRates k pos)
        (privateOut column privateRates margin k pos (classEquiv.symm x.1) h)
      cases hev : (FairStoppedSuffix.Reader.bounded
          (ReachedPublicBlockReaderCm.instruction checked.raw.rule checked.raw.done)
          (publicBudget k (u * v)) (land.pc, land.store)).read after with
      | none =>
        rw [hev] at hflag
        cases hflag
      | some ev =>
        rcases ev with ⟨mstate, tail⟩
        cases mstate with
        | none =>
          rw [hev] at hflag
          cases hflag
        | some state =>
          rw [hev] at hflag
          obtain ⟨used, work, hcut, hfits, hran⟩ :=
            ReachedPublicBlockReadbackCm.bounded_runs checked.raw.rule checked.raw.done
              (publicBudget k (u * v)) hev
          exact Or.inr ⟨h, after, used, tail, state, work, hscr, hcut, hfits, hflag, hran⟩

end Wave3GActualStoreCm

#print axioms Wave3GActualStoreCm.actualStore_of_early
#print axioms Wave3GActualStoreCm.actualStore_of_runs
#print axioms Wave3GActualStoreCm.actualStore_flagWins
