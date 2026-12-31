/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideScalarDensityCm
public import Wave3GMainTerminalProgression

@[expose] public section

/-! Apply the ordinary GRH progression bound to the retimed wide
window, with a separate degree for the exact smoothness threshold. -/
noncomputable section
namespace RetimedWideScalarProgressionCm

open Filter Real IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open RetimedWideGeometryCm (degreeRate)
open scoped Topology

set_option maxRecDepth 23000
set_option maxHeartbeats 4600000

theorem at_site (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B W Yc dc K ε : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (width : B ≤ W) (cut : B ≤ Yc) (cutDegree : 0 < dc)
    (positive : 0 < ε) (small : ε ≤ 1/100)
    (uLower : (7/10:ℝ) ≤ (1/degreeRate B+degreeRate B*W)/Yc)
    (uUpper : (1/degreeRate B+degreeRate B*W)/Yc ≤ 72/25)
    (spectralMargin : (1+Yc)/10+1 ≤ 15*(1/degreeRate B+degreeRate B*W)-33/degreeRate B) :
    ∀ᶠ N : ℕ in atTop, ∀ q h v p : ℕ, ∀ t c : ℝ, ∀ origin : ℤ,
    let d := degreeRate B
    0 < q → 0 < p → 0 < h →
    (height d N : ℝ)*(alphabet d W N : ℝ)/8 ≤ h →
    (h:ℝ) ≤ (height d N : ℝ)*(alphabet d W N : ℝ) →
    (alphabet d W N : ℝ)/2 ≤ v → v ≤ alphabet d W N →
    0 ≤ t → t ≤ 1 → log (q:ℝ) ≤ K*H N → log (p:ℝ) ≤ K*H N →
    let X := outer d N q h v t/(p:ℝ)
    let T := X/(8*(N.size:ℝ)^11)
    |c| ≤ X/2 →
    (PhysicalCentralRows.residue (OriginalMainOrdinaryWindows.reflect c * origin) h).Coprime h →
    (1/1024:ℝ)*exp (-(((1/d+d*W)/(3*Yc)+ε)*H N))*(T/h) ≤
      ∑ i ∈ GaussianSlice.window T h origin c 4,
        ScalarPopulations.ordinary (alphabet dc Yc N) (PhysicalCentralRows.physical origin h i).natAbs := by
  filter_upwards [
    RetimedWideScalarBoxCm.geometry lo hi width cut cutDegree uLower uUpper spectralMargin K,
    RetimedWideScalarDensityCm.density rh lo hi width cut cutDegree positive small uLower uUpper spectralMargin,
    Wave3GMainTerminalProgression.native_progression_core_floor rh grh, eventually_gt_atTop (0:ℕ),
    scaleTop.eventually_ge_atTop 0, workTop.eventually_ge_atTop 0]
    with N geo hit progression live root0 work0
  intro q h v p t c origin d qp pp hp hL hU vL vU t0 t1 qcap pcap X T center unit
  obtain ⟨_, Tp, hN, hSize, yL, yU, uL, uU, spectrum, _⟩ :=
    geo q h v p t qp pp hp hL hU vL vU t0 t1 qcap pcap
  obtain ⟨density, sharp⟩ := hit q h v p t qp pp hp hL hU vL vU t0 t1 qcap pcap
  let e := bits dc Yc N
  let Y := OriginalUniformSignedScales.levelY e
  have same : 8*(N.size:ℝ)^11*T = X := by
    dsimp only [T]
    exact mul_div_cancel₀ _ (by
      have bit : 0 < (N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr live)
      positivity)
  have y0 : 0 ≤ Y := log_nonneg (by
    exact_mod_cast Nat.one_le_pow _ _ (by decide : 0 < (2:ℕ)))
  have spectral : (workScale N + rootScale N*Y)/20 ≤
      15*log X - 33*log ((h:ℝ)/OriginalMainOrdinaryWindows.smallWidth N.size ⌈log X/Y⌉₊) := by
    have nn : 0 ≤ workScale N + rootScale N*Y :=
      add_nonneg work0 (mul_nonneg root0 y0)
    exact (div_le_div_of_nonneg_left nn (by norm_num) (by norm_num)).trans spectrum
  have bound := progression e h origin T c hp hN hSize Tp
  simp only [same] at bound
  have physical := bound yL yU uL uU center unit density spectral
  have tp : 0 ≤ T/h := div_nonneg Tp.le (Nat.cast_nonneg _)
  have scaled := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left sharp (by norm_num : (0:ℝ) ≤ 1/512)) tp
  exact ((le_of_eq (by ring)).trans scaled).trans physical

end RetimedWideScalarProgressionCm

#print axioms RetimedWideScalarProgressionCm.at_site
