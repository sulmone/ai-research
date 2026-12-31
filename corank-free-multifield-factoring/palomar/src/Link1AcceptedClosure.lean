/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Link1PrimeStripGRHGlue
public import AcceptedCountTransfer
public import CoppersmithUnaryPeeling
public import PaperTheorem
import all AcceptedCountTransfer
import all PaperTheorem

@[expose] public section

namespace Link1AcceptedClosure

open FiniteExpectation OriginalFieldLaw CoppersmithUnaryPeeling
open scoped Classical

/-- The accepted smooth law charges the loss of probe retention exactly.
The divisor estimate is on the smooth law, so the original smooth mass
does not enter the loss factor a second time. -/
theorem accepted_divisor_bound {Ω : Type*} (p : Law Ω)
    (smooth probe divisor : Ω → Prop) {q C retention : ℝ}
    (hQ : 0 < q) (hC : 0 ≤ C) (hRetention : 0 < retention)
    (hProbe : retention ≤ (conditioned p smooth).prob probe)
    (hDivisor : (conditioned p smooth).prob divisor ≤ C / q) :
    (conditioned (conditioned p smooth) probe).prob divisor ≤ (C / retention) / q := by
  let s := conditioned p smooth
  have hRestrict := AcceptedCountTransfer.restrict_test s probe divisor
  have hPrice : 0 ≤ (C / q) / retention := by positivity
  have hProbePos : 0 < s.prob probe := hRetention.trans_le hProbe
  have hMass := mul_le_mul_of_nonneg_left hProbe hPrice
  rw [div_mul_cancel₀ _ hRetention.ne'] at hMass
  have hBound : (conditioned s probe).prob divisor ≤ (C / q) / retention := by
    apply (mul_le_mul_iff_right₀ hProbePos).mp
    rw [mul_comm ((C / q) / retention)] at hMass
    exact hRestrict.trans (hDivisor.trans hMass)
  simpa only [div_div, mul_comm q retention] using hBound

/-- An unconditional deletion estimate, priced relative to smooth mass,
supplies the needed probe retention inside the smooth law. -/
theorem probe_retention_of_deletion {Ω : Type*} (p : Law Ω)
    (smooth probe : Ω → Prop) {loss : ℝ} (hSmooth : 0 < p.prob smooth)
    (hDelete : p.prob (fun x => ¬ probe x) ≤ loss * p.prob smooth) :
    1 - loss ≤ (conditioned p smooth).prob probe := by
  let s := conditioned p smooth
  have hRestrict := (AcceptedCountTransfer.restrict_test p smooth (fun x => ¬ probe x)).trans hDelete
  have hReject : s.prob (fun x => ¬ probe x) ≤ loss := by
    apply (mul_le_mul_iff_right₀ hSmooth).mp
    simpa only [mul_comm loss (p.prob smooth)] using hRestrict
  have hSplit := AcceptedCountTransfer.complement s probe
  linarith only [hReject, hSplit]

/-- Brown's recentering estimate retains at least eight ninths of the
smooth mean when the lost mass fits its explicit price. -/
theorem retained_smooth_mean {Ω : Type*} (p : Law Ω)
    (probe : Ω → Prop) (Z : Ω → ℝ) {M : ℝ}
    (hZ : ∀ ω ∈ p.support, 0 ≤ Z ω ∧ Z ω ≤ M)
    (hProbe : 0 < p.prob probe)
    (hRoom : (1 - p.prob probe) * M ≤ p.prob probe * (p.mean Z / 9)) :
    (8 / 9 : ℝ) * p.mean Z ≤ (conditioned p probe).mean Z := by
  have h := (AcceptedCountTransfer.shift p probe Z
    (fun ω hw => (hZ ω hw).1) (fun ω hw => (hZ ω hw).2)).trans hRoom
  have hAbs := (mul_le_mul_iff_right₀ hProbe).mp h
  linarith only [(abs_le.mp hAbs).1]

/-- Transfer an averaged bad mass to a tail bound on the sampled sub-pool.
A reserve δ in the mean exponent pays for the change of threshold. -/
theorem subpool_tail {Ω : Type*} (p : Law Ω) (bad : Ω → ℝ)
    (hBad : ∀ ω ∈ p.support, 0 ≤ bad ω) (rate reserve H : ℝ)
    (hMean : p.mean bad ≤ Real.exp (-(rate + reserve) * H)) :
    p.prob (fun ω => Real.exp (-rate * H) < bad ω) ≤ Real.exp (-reserve * H) := by
  let cutoff := Real.exp (-rate * H)
  have hp : 0 < cutoff := Real.exp_pos _
  have hTail : cutoff * p.prob (fun ω => cutoff < bad ω) ≤ p.mean bad := by
    unfold Law.prob
    rw [← p.mean_scale]
    apply p.mono
    intro ω hω
    by_cases hit : cutoff < bad ω
    · simpa [hit] using hit.le
    · simpa [hit] using hBad ω hω
  have ratio : p.prob (fun ω => cutoff < bad ω) ≤ p.mean bad / cutoff :=
    (le_div_iff₀ hp).2 (by rwa [mul_comm])
  apply ratio.trans
  calc
    p.mean bad / cutoff ≤ Real.exp (-(rate + reserve) * H) / cutoff :=
      div_le_div_of_nonneg_right hMean hp.le
    _ = Real.exp (-reserve * H) := by
      dsimp [cutoff]
      rw [← Real.exp_sub]
      congr 1
      ring

/-- The determinant-pair estimate and the two weighted bad-slope counts
give one normalized bound on the source population. -/
theorem normalized_aggregate_bad_mass {I : Type*} (bins : Finset I) (n : I → ℕ)
    (w : I → ℝ) (hw : ∀ i ∈ bins, 0 ≤ w i) {S A B C : ℝ}
    (hS : 0 < S) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hFirst : (∑ i ∈ bins, w i) / S ≤ A)
    (hSecond : (∑ i ∈ bins, (w i) ^ 2) ≤ B)
    (hPairs : (∑ i ∈ bins, ((n i * (n i - 1) : ℕ) : ℝ)) ≤ C * S ^ 2) :
    (∑ i ∈ bins, w i * (n i : ℝ)) / S ≤ A + Real.sqrt (B * C) := by
  have occ := Link1PrimeStripGRHGlue.weighted_occupancy_le bins n w hw
  have hBound := mul_le_mul (Real.sqrt_le_sqrt hSecond) (Real.sqrt_le_sqrt hPairs)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hCalc : Real.sqrt B * Real.sqrt (C * S ^ 2) = Real.sqrt (B * C) * S := by
    rw [Real.sqrt_mul hC, Real.sqrt_sq hS.le, ← mul_assoc, ← Real.sqrt_mul hB]
  rw [hCalc] at hBound
  calc
    _ ≤ ((∑ i ∈ bins, w i) + Real.sqrt (B * C) * S) / S :=
      div_le_div_of_nonneg_right (occ.trans (add_le_add_right hBound _)) hS.le
    _ = (∑ i ∈ bins, w i) / S + Real.sqrt (B * C) := by
      rw [add_div, mul_div_cancel_right₀ _ hS.ne']
    _ ≤ _ := add_le_add_left hFirst _

/-- The two finite character interfaces name the same primitive Dirichlet
hypothesis as Brown's production theorem. -/
theorem production_character_grh (grh : PaperTheorem.PrimitiveDirichletGRH) :
    CharacterAbel.GRH :=
  Link1PrimeStripGRHGlue.continued_grh grh

/-- Both direct slope weights have the certified margin at every band of
a checked chain. This does not halve the second margin. -/
theorem chain_weighted_margin {B k μ margin start target : ℝ}
    {steps : List PeelingStepR} (hB : 2 / 5 ≤ B)
    (chain : PeelingChainValidAt B k μ margin steps start target) :
    ∀ step ∈ steps,
      let t := 1 / (3 * k * step.pLo)
      2 * step.a1 - 3 * B + 2 * t ≤ -(2 / 5) ∧ step.a1 - 2 * B + t ≤ -(2 / 5) := by
  induction steps generalizing start with
  | nil => simp
  | cons row rest ih =>
    obtain ⟨_, valid, tail⟩ := chain
    intro step hs
    rcases List.mem_cons.mp hs with rfl | hs
    · apply Link1PrimeStripGRHGlue.weighted_slope_margin hB
      rw [← mul_div_assoc, mul_one]
      exact valid.2.2.2.2.2.2.2.2.2.2.2
    · exact ih tail step hs

/-- A valid step can have a second direct loss less than 4/5.
The square-root occupancy route cannot infer its stronger margin from
the generic validity interface alone. -/
theorem aggregate_margin_needs_more {b : ℝ} (hb : b = 51 / 50) :
    let step : PeelingStepR := ⟨b, 1021 / 1000, 126 / 125⟩
    PeelingStepValidAt b (5607 / 4000) (125033 / 1000000) (1 / 100000) step ∧
      2 * b - step.a1 - 1 / (3 * (5607 / 4000) * step.pLo) < 4 / 5 := by
  subst b
  norm_num [PeelingStepValidAt]

end Link1AcceptedClosure

#print axioms Link1AcceptedClosure.accepted_divisor_bound
#print axioms Link1AcceptedClosure.retained_smooth_mean
#print axioms Link1AcceptedClosure.subpool_tail
#print axioms Link1AcceptedClosure.normalized_aggregate_bad_mass
#print axioms Link1AcceptedClosure.probe_retention_of_deletion
#print axioms Link1AcceptedClosure.production_character_grh
#print axioms Link1AcceptedClosure.chain_weighted_margin
#print axioms Link1AcceptedClosure.aggregate_margin_needs_more
