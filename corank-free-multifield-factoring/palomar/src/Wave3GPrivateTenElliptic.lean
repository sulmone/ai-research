/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenPaidProbability
public import BitArithmeticReducedSources
public import Link1AcceptedClosure
import all BitArithmeticReducedSources

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenElliptic

open Filter Real Finset IntegerInputScales
open Wave3GPrivateTenPaidBook (Book unsafeOn)
open Wave3GPrivateTenMask (Mask)
open Wave3GPrivateTenCenteredVisit (raw rawRate)
open KalaiClassLaw
open scoped Classical Topology

/-- Brown's verified CM trace construction and native Vélu quotient
calculation supply the exact elliptic target triples under the paper's
primitive Dirichlet GRH. -/
theorem target_triples (grh : PaperTheorem.PrimitiveDirichletGRH) :
    FastEllipticTargetOnly.TargetTriples EllipticEpsteinTarget.triplePrice :=
  BitVeluFamilyCompositeSource.target (Link1AcceptedClosure.production_character_grh grh)
    BitEllipticCMTrace.existence

/-- The numerical book failure estimate for the actual centered
ten-screen arrays has no separate elliptic input premise. -/
theorem numerical_failure (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B ζ : ℚ} (bp : (0:ℝ)<B) (zp : (0:ℝ)<ζ) (small : (rawRate B ζ:ℝ)<3) :
    ∀ᶠ N : ℕ in atTop,∀ (mask : Mask N) (data : Fin (raw N B ζ)→Reduced N),
      let g := (univ : Finset (Book N B (raw N B ζ))).filter (fun tape=>∃ i,unsafeOn mask data tape i)
      (g.card:ℝ)/(Fintype.card (Book N B (raw N B ζ)):ℝ)≤exp (-H N) :=
  Wave3GPrivateTenPaidProbability.numerical_failure rh
    (Link1AcceptedClosure.production_character_grh grh) EllipticEpsteinTarget.triplePrice_pos
    (target_triples grh) bp zp small

end Wave3GPrivateTenElliptic

#print axioms Wave3GPrivateTenElliptic.target_triples
#print axioms Wave3GPrivateTenElliptic.numerical_failure
