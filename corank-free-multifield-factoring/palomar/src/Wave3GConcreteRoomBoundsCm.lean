/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GOversampleCleanAdmissionCm
public import Wave3GConcreteRawRateBoundCm
public import Wave3GConcreteEarlySpillEventualCm
public import Wave3GConcreteAuxPoolSetupCm

@[expose] public section

/-! Clean rational/real inequalities extracted from the `IdealFloorData`
hypotheses, feeding `raw_le_exp_three`, `combined_spill_eventual`, and
`cascade_phase_eventual`. -/
noncomputable section
namespace Wave3GConcreteRoomBoundsCm

open Filter Real IntegerInputScales
open FixedCofinalParametersCm (Parameters)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open KalaiCompositeRow (Classes canonical)
open PrivateVirtualUniform (prob)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 1500000

theorem room_spill_eventual
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {target : ℝ} {g : ℕ} (room : Room target g)
    (column privateRates : Parameters) (z : ℚ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (privCap : (B privateRates : ℝ) < 1) :
    ∀ᶠ N : ℕ in Filter.atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
        ∀ {fuel : ℕ}
          (admit : CofinalIdealWinningFloorCm.Seeded
            (Classes u v) (Wave3GPrivateTenCenteredVisit.raw (u * v) (B privateRates) (ζ privateRates)) fuel → Prop),
          (1 / 4 : ℝ) * Real.exp (-((ζ privateRates : ℝ) / 32) * H (u * v)) ≤ prob admit →
          prob (fun x => admit x ∧
              (¬ IsUnit ((canonical x.1).norm : RamifiedTranslation.A u v) ∨
                ∃ i, ∃ T, x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 ∧
                  ¬ IsUnit ((canonical T).norm : RamifiedTranslation.A u v))) ≤
            (3 / 50 : ℝ) * prob admit := by
  obtain ⟨_, _, _, hbp, hzp⟩ :=
    Wave3GOversampleCleanAdmissionCm.room_bounds room column privateRates z zp colEq privateSlack marginBase
  have hzSmall' : (ζ privateRates : ℝ) ≤ 1 / 4000 := by
    change (value privateRates.slack : ℝ) ≤ 1 / 4000
    rw [privateSlack]; exact zSmall
  have hraw : ∀ᶠ N : ℕ in Filter.atTop,
      (Wave3GPrivateTenCenteredVisit.raw N (B privateRates) (ζ privateRates) : ℝ) ≤
        Real.exp ((3 : ℝ) * H N) :=
    Wave3GConcreteRawRateBoundCm.raw_le_exp_three hbp privCap hzp hzSmall'
  have hcomb := Wave3GConcreteEarlySpillEventualCm.combined_spill_eventual
    rh (Link1AcceptedClosure.production_character_grh grh) hzp hzSmall' hraw
  filter_upwards [hcomb] with N hN
  intro hOdd hRough u v hu hv huv fuel admit hadmit
  have hNpos : 0 < u * v := by
    have hu2 : 2 < u := hu.out
    have hv2 : 2 < v := hv.out
    positivity
  have hsq : ∀ a : Classes u v,
      ((Finset.univ : Finset (Classes u v)).filter (fun T => T ^ 2 = a ^ 2)).card ≤
        MainPrivateGenusLimit.squareMapCard (u * v) :=
    fun a => Wave3GConcreteAuxPoolSetupCm.sq_fibre_card_le_squareMapCard hNpos a
  exact hN hOdd hRough u v huv admit hadmit hsq

end Wave3GConcreteRoomBoundsCm

#print axioms Wave3GConcreteRoomBoundsCm.room_spill_eventual
