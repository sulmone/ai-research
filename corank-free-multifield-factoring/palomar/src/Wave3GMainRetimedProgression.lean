/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedScalar
public import Wave3GMainTerminalProgression

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedProgression

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open Wave3GPrivateTenMainInputs (degree sigma sigma_pos top width)
open FifthSourceIdealPair (scalarWidth dividedWidth center multiplier)
open OriginalMainScalarObservation (scalarConstant)
open MainRoutedOwnScalar (unmarked)
open OriginalMainOrdinaryWindows (smallWidth reflect)
open scoped Classical Topology BigOperators

set_option maxHeartbeats 3900000
set_option maxRecDepth 16500

/-- The exact unmarked retimed scalar reader uses the kernel and
deterministic central-window floor of the terminal proof, at any
reached cutoff meeting the displayed spectral and density bounds. -/
theorem point_from_spectrum (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) :
    ∀ᶠ N : ℕ in atTop,∀ (B : ℚ) (n Q r e : ℕ),n+2=degree N →
      ∀ (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ),0 < v.2 → v.1 ≤ v.2 →
        v.1.Coprime v.2 → v.2 ≤ width N B (top N) →
      ∀ (hn : multiplier Q r v≠0),
      let R := unmarked (FieldIncidences.evaluation f v) (multiplier Q r v) hn
      let h := R.h.natAbs
      let T := dividedWidth R (scalarWidth n v (sigma N B:ℝ))
      let Y := OriginalUniformSignedScales.levelY e
      let X := 8*(N.size:ℝ)^11*T
      let u := log X/Y
      let d := SmoothRatios.Ψ (2^e) X/X
      let f₀ := smallWidth N.size ⌈u⌉₊
      h ≤ N → (h.size:ℝ) ≤ 8*workScale N → H N ≤ 2*Y → Y ≤ 20*workScale N →
      rootScale N/10 ≤ u → u ≤ 3*rootScale N → |center R| ≤ X/2 →
      (PhysicalCentralRows.residue (reflect (center R)*R.x₀) h).Coprime h →
      4*exp (-H N) ≤ d →
      (workScale N+rootScale N*Y)/20 ≤ 15*log X-33*log ((h:ℝ)/f₀) →
      scalarConstant (1/512)*d ≤ FifthOwnFieldCount.finiteMean (sigma N B) N.size (n+2)
        (fun x=>ScalarPopulations.ordinary (2^e) (FifthOwnFieldCount.fieldValue n Q r f v x)) := by
  filter_upwards [Wave3GMainRetimedScalar.unmarked_point_lower,
    Wave3GMainTerminalProgression.native_progression_core_floor rh grh,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N scalar row big
  intro B n Q r e deg f v bp bv prim vMax hn R h T Y X u d f₀ hN sz yL yU uL uU c cop dens slope
  have hp : 0 < h := Int.natAbs_pos.mpr R.hn
  have Tp : 0 < T := by
    unfold T dividedWidth scalarWidth
    exact div_pos (mul_pos (mul_pos (Nat.cast_pos.mpr (sigma_pos B big))
      (mul_pos (pow_pos (Nat.cast_pos.mpr bp) _) (norm_pos_iff.mpr (EvaluationPlane.rowNonzero n _))))
      (Nat.cast_pos.mpr hp)) (Int.cast_pos.mpr R.qpos)
  have smooth := row e h R.x₀ T (center R) hp hN sz Tp yL yU uL uU c cop dens slope
  have dL : exp (-H N) ≤ d := by linarith only [dens,exp_pos (-H N)]
  exact scalar B n Q r (2^e) deg f v bp bv prim vMax hn d dL smooth

end Wave3GMainRetimedProgression

#print axioms Wave3GMainRetimedProgression.point_from_spectrum
