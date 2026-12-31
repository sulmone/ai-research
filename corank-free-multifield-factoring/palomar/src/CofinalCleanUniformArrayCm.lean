/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalIdealArrayMassCm

@[expose] public section

/-! State the weak half-clean floor directly on the ideal array law. -/
noncomputable section
namespace CofinalCleanUniformArrayCm

open Filter Real FiniteExpectation IntegerInputScales
open KalaiClassLaw (cap)
open KalaiCompositeRow (Classes)
open Wave3GPrivateTenCenteredVisit (raw)
open Wave3GPrivateTenMask (Mask)
open Wave3GPrivateTenReachedErasure (scarce)
open Wave3GPrivateTenReachedArray64 (hit)
open PrivateVirtualUniform (prob)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 9200000

attribute [local irreducible] Wave3GPrivateTenCenteredVisit.raw
  Wave3GPrivateTenReachedArray64.hit PrivateVirtualUniform.prob KalaiPhysicalPrivateRow.physicalEventMass

theorem floor (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B ζ : ℚ} (bp : (0:ℝ)<B) (zp : (0:ℝ)<ζ) :
    ∀ᶠ N : ℕ in atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],u*v=N →
        ∀ {k : ℕ},cap (u*v)≤2^k →
        ∀ (Ω : Type*) (P : Law Ω) (mask : Ω→Mask (u*v)),
        (1/2:ℝ)≤P.prob (fun word=>¬scarce (mask word)) →
        (1/4:ℝ)*exp (-((ζ:ℝ)/32*H N))≤P.mean (fun word=>prob (hit B ζ (mask word))) := by
  refine (ReachedTenArrayCleanCm.reached_array_clean rh grh bp zp).mono ?_
  intro N reached odd rough u v hu hv same k hK Ω P mask clean
  let event (word : Ω) : (Fin (raw (u*v) B ζ+1)→Classes u v)→Prop := hit B ζ (mask word)
  have priced := reached odd rough u v same hK Ω P mask clean
  have sameMean := CofinalIdealArrayMassCm.mean_eq (u:=u) (v:=v) (ι:=Fin (raw (u*v) B ζ+1)) hK P event
  refine priced.trans (sameMean.le.trans ?_)
  apply P.mono
  intro word _
  exact PrivateVirtualUniform.prob_transfer_le (le_refl _)

end CofinalCleanUniformArrayCm

#print axioms CofinalCleanUniformArrayCm.floor
