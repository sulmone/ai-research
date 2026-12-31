/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalOversampleClosedReplayCm
public import CofinalOversampleSelectedPlanCm
public import CofinalAdmittedArithmeticCm

@[expose] public section

/-! Select the narrower private slack from `CofinalOversampleSelectedPlanCm`
so `2 * B_priv + ζ < coefficient k`, pay the oversampled private replay,
and reduce `ChallengeShapeAudit.CoppersmithGoal` to the ideal floor of the
oversampled Wide-first continuation. -/
noncomputable section
namespace CofinalOversampleConditionalAssemblyCm

open BitTape Filter Real Coppersmith IntegerInputScales
open CofinalGeneratedRoomCm (Room)
open CofinalPrivateSizeRatesCm (B ζ)
open ScheduledNativeClockCm (gen)
open CofinalScheduledWinsCm (AdmittedWins coefficient)
open FixedCofinalParametersCm (Parameters)
open RationalBandSpecsCm (value)
open CofinalOversampleClosedReplayCm (plan)
open Wave3GPrivateTenCenteredVisit (raw)
open AdaptiveClassDraw (ideal)

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 8500000

def IdealFloor (narrow trim : Draw.Block CofinalWinningDriverCm.Tape)
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : Prop :=
  ∀ {target : ℝ} {g : ℕ} (room : Room target g) (column privateRates : Parameters)
    (z margin : ℚ) (k padding : ℕ),
      0 < (z : ℝ) → (z : ℝ) ≤ 1/4000 → 0 < (margin : ℝ) → (margin : ℝ) ≤ room.reserve →
      (margin : ℝ) ≤ 1/10000 →
      15 ≤ k → k = CofinalSplitPrivateColumnPlanCm.index column privateRates margin padding → gen k = g →
      value column.base = room.common → value column.slack = z → value privateRates.slack = z →
      (value column.base : ℝ) < value privateRates.base → column.descending = room.parameters.descending →
      column.auxiliaryCount = room.parameters.auxiliaryCount → column.algebraic = room.parameters.algebraic →
      2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient k →
      ∀ᶠ N : ℕ in atTop, BitInput.admissible N → Odd N → MainPrivateGenusLimit.Rough N →
        ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
          u.Coprime (3 * v) → ∀ pos : 0 < u * v,
          (1/25 : ℝ) * ((1/4 : ℝ) * exp (-((z : ℝ)/32) * H N)) ≤
          ideal (plan narrow trim column privateRates margin k rh grh pos)

theorem challenge (narrow trim : Draw.Block CofinalWinningDriverCm.Tape)
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (floor : IdealFloor narrow trim rh (Link1AcceptedClosure.production_character_grh grh)) :
    ChallengeShapeAudit.CoppersmithGoal := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  let C := CofinalOversampledWideFirstCoreCm.checked narrow trim
  apply CofinalScheduledWinsCm.challenge C rh grh
  intro ε ep
  let ε' := min ε (1/2500 : ℝ)
  have ep' : 0 < ε' := lt_min ep (by norm_num)
  obtain ⟨target, g, room, column, p, z, margin, k, padding, zp, small, fit', mp, mr, late, literal,
    generation, colEq, colSlack, privateSlack, marginBase, ratePlus, outer', specs, count, alg⟩ :=
    CofinalOversampleSelectedPlanCm.selected ε' ep'
  have fit : (z : ℝ) / 32 ≤ ε / 2 := by
    have hle : ε' ≤ ε := min_le_left _ _
    linarith only [fit', hle]
  have outer : coefficient k < C_m + ε / 4 := by
    have hle : ε' ≤ ε := min_le_left _ _
    linarith only [outer', hle]
  have m10000 : (margin : ℝ) ≤ 1 / 10000 := by
    have hcm : C_m = 2 * b_copp := by unfold b_copp; ring
    have hcoeff : (BitYCutoffCm.coefficient g : ℝ) = coefficient k := by
      unfold coefficient; rw [generation]
    have hroom := room.room
    have hle : ε' ≤ 1 / 2500 := min_le_right _ _
    linarith only [mr, hroom, hcoeff, outer', hle, hcm, room.narrowLower, room.wider]
  have base : (19/20 : ℝ) ≤ B p := by
    change (19/20 : ℝ) ≤ (value p.base : ℝ)
    rw [colEq] at marginBase
    linarith only [Coppersmith.b_copp_bounds.1, room.narrowLower, room.wider, marginBase]
  have zp' : (0 : ℝ) < ζ p := by change (0 : ℝ) < (value p.slack : ℝ); rwa [privateSlack]
  have small' : (ζ p : ℝ) ≤ 1/4000 := by change (value p.slack : ℝ) ≤ 1/4000; rwa [privateSlack]
  have rate : 2 * (B p : ℝ) < (BitYCutoffCm.coefficient (gen k) : ℝ) := by
    change 2 * (value p.base : ℝ) < coefficient k
    linarith only [ratePlus, zp]
  have privatePaid := CofinalOversampleClosedReplayCm.replay narrow trim column p margin k padding literal
    base zp' small' rate rh cg
  have admittedMass := floor room column p z margin k padding zp small mp mr m10000 late literal generation
    colEq colSlack privateSlack marginBase specs count alg ratePlus
  refine ⟨k, by omega, outer, ?_⟩
  filter_upwards [CofinalAdmittedArithmeticCm.split rh grh, privatePaid, admittedMass,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0, eventually_ge_atTop (4 : ℕ)]
    with N arithmetic paid mass H0 large
  intro composite admission
  obtain ⟨_, odd, rough, scale, _nonempty, u, v, same, u2, v2, cop⟩ := arithmetic composite admission
  let _ : Fact (2 < u) := ⟨u2⟩
  let _ : Fact (2 < v) := ⟨v2⟩
  subst N
  have pos : 0 < u * v := by omega
  let fuel := NumericPrivateExtractionCm.inputBits rh cg (u * v) (raw (u * v) (B p) (ζ p))
  apply CofinalSelectedNativePlanCm.admitted C rh cg ε (u * v) k _ fuel
    (plan narrow trim column p margin k rh cg pos) scale H0 z fit (mass admission odd rough u v rfl cop pos)
  intro m adequate x won
  exact paid u v rfl pos odd large (List.ofFn x) (by simpa only [List.length_ofFn] using adequate) won

end CofinalOversampleConditionalAssemblyCm

#print axioms CofinalOversampleConditionalAssemblyCm.challenge
