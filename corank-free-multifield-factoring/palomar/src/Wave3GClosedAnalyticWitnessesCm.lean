/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalIdealProbeLossCm
public import BitAbsoluteProbeSupply
public import BitArithmeticVerifiedSources
public import BitGenusVerifiedHandoff
public import BitEllipticCMTrace
public import Link1AcceptedClosure
import all BitAbsoluteProbeSupply
import all BitArithmeticVerifiedSources
import all BitGenusVerifiedHandoff
import all BitEllipticCMTrace

@[expose] public section

/-! Closed in-tree analytic witnesses for Phase B:
1. `lpp` (`LPPPointCountFibres`) and `fibres` (`PublishedFibres`) from `BitGenusVerifiedHandoff.pointCount`
2. `models` (`TargetTriples EllipticEpsteinTarget.triplePrice`) from `BitVeluFamilyCompositeSource.target`
3. `primeTestCorrect` (`BitYProbeCount.Correct`) from `NativeLiteralPrimeTest.correct`
4. `probe_loss_eventual` (`≤ 1/64` probe reader loss) unconditionally from `BitArithmeticVerifiedSources.region`
   via `BitProbeWeighted.sources` and `BitAbsoluteProbeSupply.finitePrice`. -/
noncomputable section
namespace Wave3GClosedAnalyticWitnessesCm

open Filter
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open NativeProbeRejectionTable (Bad)
open BitYProbeCount (Correct)
open FairStoppedSuffix.Reader
open PrivateVirtualUniform (indicator prob)

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

def cg (grh : PaperTheorem.PrimitiveDirichletGRH) : CharacterAbel.GRH :=
  Link1AcceptedClosure.production_character_grh grh

def lpp (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) :
    CantorPointCountFibres.LPPPointCountFibres :=
  BitGenusVerifiedHandoff.pointCount rh (cg grh)

def fibres (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) :
    GuardedCantorRecognition.PublishedFibres :=
  CantorPointCountFibres.publishedFibres (lpp rh grh)

theorem triplePrice_pos : 0 < EllipticEpsteinTarget.triplePrice :=
  EllipticEpsteinTarget.triplePrice_pos

def models (grh : PaperTheorem.PrimitiveDirichletGRH) :
    FastEllipticTargetOnly.TargetTriples EllipticEpsteinTarget.triplePrice :=
  BitVeluFamilyCompositeSource.target (cg grh) BitEllipticCMTrace.existence

theorem primeTestCorrect (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) :
    BitYProbeCount.Correct :=
  NativeLiteralPrimeTest.correct rh (cg grh)

theorem probe_loss_eventual :
    ∀ᶠ N : ℕ in atTop, ∀ {k : ℕ} {n : FieldSlot k → ℕ}
      (P : (i : FieldSlot k) → Proposal N (n i)) (ok : Correct),
      k ≤ N.size → (∀ i, 2 * (n i + 2) ≤ N.size) → (∀ i, Odd (n i + 2)) →
      (∀ i t, ((P i).form t).natAbs ≤ N) →
        (FreshProbeTapeCm.reader P ok).mean
          (fun out => indicator (Bad (LateUniformProbeFamily.Good P) out)) ≤ 1/64 := by
  obtain ⟨c, cp, src⟩ := BitProbeWeighted.sources BitArithmeticVerifiedSources.region
  filter_upwards [BitAbsoluteProbeSupply.points cp src,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2048] with N point large
  intro k n P ok slots degrees odd coefficients
  change (RoughProbeFamilyReader.run P NativeLiteralPrimeTest.test ok).mean _ ≤ _
  rw [RoughProbeFamilyReader.run_mean]
  change prob (fun t : LateUniformProbeFamily.Tape P =>
    Bad (LateUniformProbeFamily.Good P) (LateUniformProbeFamily.run P t)) ≤ _
  exact PrivateVirtualUniform.prob_transfer_le
    (BitAbsoluteProbeSupply.finitePrice P (fun i => point (P i) (odd i)) large slots degrees coefficients)

end Wave3GClosedAnalyticWitnessesCm

#print axioms Wave3GClosedAnalyticWitnessesCm.lpp
#print axioms Wave3GClosedAnalyticWitnessesCm.models
#print axioms Wave3GClosedAnalyticWitnessesCm.primeTestCorrect
#print axioms Wave3GClosedAnalyticWitnessesCm.probe_loss_eventual
