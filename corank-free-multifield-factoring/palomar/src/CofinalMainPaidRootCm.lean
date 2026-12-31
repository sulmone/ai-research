/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainRootReadinessGeometryCm
public import CofinalMainRootReportReadyCm

@[expose] public section

/-! On a single measured Main sample, the reached good address,
ordinary count and clean deletion bounds pay the literal root. -/
noncomputable section
namespace CofinalMainPaidRootCm

open Filter Finset Real BitTape
open BitTape.Private.Entry (Setting)
open FifthIncoming (sourcePrimes envSize)
open FifthIncomingPublic (BaseFamily)
open FifthOwnRationalPopulation (rationalCutoff mesh bad)
open Wave3GPrivateTenMainInputs (degree fieldHeight law)
open Wave3GMainRoute10 (route10)
open MainRoutedSchedule (levelBits)
open LatePrivateCutoffs (units)
open CofinalMainRootRequestGeometryCm (request tag rootWidth rootCutoff rootSlope centre)
open CofinalMainChildDeletionMomentCm (childBad SampleAgreement)
open CofinalMainReachedCountsCm (lost)
open MainHybridFairReaderCm (root)
open MainHybridFrameDebitCm (failed)
open MainInternalDepthFirst (budgetScale)
open CantorPointCountFibres (LPPPointCountFibres)
open FastEllipticTargetOnly (TargetTriples)
open scoped Classical Polynomial

set_option autoImplicit false
set_option maxRecDepth 36500
set_option maxHeartbeats 8500000

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (lpp : LPPPointCountFibres) {ε : ℝ} (ep : 0<ε) (models : TargetTriples ε)
    {B : ℚ} (lo : (9508/10000:ℚ) ≤ B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ {k P S : ℕ} (a : Setting k N) (p : ℕ),
      let i := tag N B p
      let y := rationalCutoff N
      let r := request B a p
      let μ := centre B a p
      let reject := childBad B i a
      a.s.n+2=degree N → units B N<p → p≤2^levelBits N (route10 i) → p∈sourcePrimes P →
      MainHybridParityCm.Geometry a →
      ¬bad (mesh N) y (fieldHeight N) (rootWidth N B p) p a.s.Q a.s.r →
      y ≤ P → p ≤ S → y ≤ S → S<a.s.Q → (∀ l : ℕ,l.Prime → l ≤ S → ¬l∣N) →
      ∀ (large : 64 ≤ N.size) (env : 0<envSize (fieldHeight N))
        {g : Polynomial (ZMod 2)} (family : BaseFamily N a.s.n (fieldHeight N) g)
        (z : PhysicalRootedLaw.Tape),
      Irreducible g → g.Monic → g.natDegree=a.s.n+2 →
      z∈(law N B large env).support → SampleAgreement a family.form z →
      |((Wave3GMainRetimedIncidence.ordinaryPoints a.s.n y (rootCutoff N B p)
        (fieldHeight N) (rootWidth N B p) p a.s.Q a.s.r a.s.f a.s.xs).card:ℝ)-μ|≤μ/2 →
      ((lost r reject).card:ℝ)≤μ/4 →
      (root (MainRetimedMarkedReserveCm.plan N B) a p).mean failed≤1/(budgetScale N:ℝ) := by
  have low : (9508/10000:ℝ) ≤ B := by
    have h := (Rat.cast_le (K := ℝ)).mpr lo
    rw [show (((9508/10000:ℚ)):ℝ) = 9508/10000 by norm_num] at h
    exact h
  filter_upwards [CofinalMainRootReadinessGeometryCm.reached rh grh lo hi,
    CofinalMainRootReadinessGeometryCm.priced_counts,
    CofinalMainRootReportReadyCm.reached rh (Link1AcceptedClosure.production_character_grh grh) lpp ep models low hi]
    with N geometry counts ready
  intro k P S a p i y r μ reject deg above cap prime resident typical yP pS yS largeQ rough
    large env g family z irr monic binary support same ordinaryGood deleted
  have form : family.form a.s.Q a.s.r=a.s.f := by
    have coeff : a.s.f=family.form z.1.1 z.1.2 := same.form
    rw [same.address,same.offset]
    exact coeff.symm
  obtain ⟨shape,positive,carrier,lower⟩ := geometry a p deg above cap prime resident typical yP pS yS
    largeQ rough family irr monic binary form
  have measured := counts B a p reject same.complete positive ordinaryGood deleted carrier lower
  exact ready a p (rootSlope B a p) shape above cap deg large env family z support same measured

end CofinalMainPaidRootCm

#print axioms CofinalMainPaidRootCm.reached
