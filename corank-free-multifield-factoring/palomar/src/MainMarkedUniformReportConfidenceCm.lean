/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridNativeAlgebraicCm
public import LateInternalExecutedAlgebraic
import all LateInternalExecutedAlgebraic

@[expose] public section

/-! Instantiate the published genus and combined gate confidence
at the literal cutoffs of the corrected Main frame. -/
noncomputable section
namespace MainMarkedUniformReportConfidenceCm

open Filter Finset
open BitYSource.Rank (Request)
open CantorPointCountFibres (LPPPointCountFibres publishedFibres)
open FastEllipticTargetOnly (TargetTriples)
open MainHybridTrialLawCm (RatTape)
open MainHybridMarkedGateCm (AlgebraicBudget)
open FifthPrintedGateWiring (incompleteTrees)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 5300000

theorem numerical (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : LPPPointCountFibres)
    {ε : ℝ} (ep : 0<ε) (models : TargetTriples ε) :
    ∃ cutoff : ℕ, ∀ (N : ℕ) (r : Request N), 0<N → cutoff≤r.params.base →
      r.params.base≤r.params.Y → cutoff≤r.params.y → r.params.live=true →
      ∀ K : Finset FieldIncidences.Point,
      (∀ v∈K, SmoothIntervals.smooth r.params.Y (r.task true v).b) →
      (∀ v∈K, (r.task true v).b≤N^3) →
      (r.params.fast=true → ∀ v∈K, ∀ p, p.Prime → r.params.base<p → p∣(r.task true v).b →
        p≤r.params.Y → ¬NumericalPrimeBands.bad p) →
      (∀ x, 0<x → x≤N^3 →
        16*(incompleteTrees N r.params.y (MainExecutedRationalGate.report N r.params.y x)).card≤Fintype.card (RatTape r)) ∧
      AlgebraicBudget r K := by
  obtain ⟨bMin,yMin,fast⟩ := FastEllipticTargetTree.gateSixteenth rh (publishedFibres lpp) ep models
  obtain ⟨rMin,rational⟩ := eventually_atTop.mp (MainExecutedRationalGate.allReports rh (publishedFibres lpp))
  refine ⟨max bMin (max yMin rMin),?_⟩
  intro N r positive base yBound yReady live K smooth fit good
  have rAtY : rMin≤r.params.Y := ((le_max_right _ _).trans ((le_max_right _ _).trans base)).trans yBound
  have rAtR : rMin≤r.params.y := (le_max_right _ _).trans ((le_max_right _ _).trans yReady)
  refine ⟨fun x hx cap => rational r.params.y rAtR N x positive hx cap,?_⟩
  by_cases high : r.params.fast=true
  · apply MainHybridNativeAlgebraicCm.fast r K live high smooth fit
    intro v hv hx
    exact fast N (N^3) N.size r.params.base r.params.Y (r.task true v).b hx (fit v hv)
      ((le_max_left _ _).trans base) (((le_max_left _ _).trans ((le_max_right _ _).trans base)).trans yBound)
      yBound (Nat.size_pos.mpr positive) (MainExecutedAlgebraicGate.bitFit (fit v hv)) (good high v hv) NativeLiteralPrimeTest.test
      (fun p => Bool.eq_iff_iff.mpr ((NativeLiteralPrimeTest.correct rh grh p).trans decide_eq_true_iff.symm))
  · exact MainHybridNativeAlgebraicCm.ordinary r K live (Bool.eq_false_iff.mpr high) smooth fit
      (fun x hx cap => rational r.params.Y rAtY N x positive hx cap)

end MainMarkedUniformReportConfidenceCm

#print axioms MainMarkedUniformReportConfidenceCm.numerical
