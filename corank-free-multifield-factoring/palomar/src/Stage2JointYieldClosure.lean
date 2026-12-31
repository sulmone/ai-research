/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Stage2RelaxedDescentGlue
public import AuxiliaryUniformDensity
public import OriginalFieldLaw
public import BitAuxiliaryReportRate
import all AuxiliaryUniformDensity
import all OriginalFieldLaw
import all BitAuxiliaryReportRate

@[expose] public section

namespace Stage2JointYieldClosure

open FiniteExpectation OriginalFieldLaw Filter RelaxedAuxiliaryTree
open scoped Classical Topology

/-- Integrate the algebraic event over the successful rational population.
The coefficient law is allowed to depend on the rational candidate. -/
theorem joint_hit_floor {E F : Type*} (p : Law E) (c : E → Law F)
    (rational : E → Prop) (algebraic : E → F → Prop) {r a : ℝ}
    (hr : r ≤ p.prob rational) (ha0 : 0 ≤ a)
    (ha : ∀ x ∈ p.support, rational x → a ≤ (c x).prob (algebraic x)) :
    r * a ≤ (joint p c).prob (fun x => rational x.1 ∧ algebraic x.1 x.2) := by
  change r * a ≤ (joint p c).mean _
  rw [jointMean]
  apply (mul_le_mul_of_nonneg_right hr ha0).trans
  rw [mul_comm (p.prob rational), Law.prob, ← p.mean_scale]
  apply p.mono
  intro x hx
  by_cases hxR : rational x
  · simpa [hxR, Law.prob] using ha x hx hxR
  · simp [hxR, Law.mean_const]

/-- The product of Brown's two population bounds gives the exact relaxed
terminal exponent, with separate heights and smoothness cutoffs. -/
theorem terminal_density_product (rh : RiemannHypothesis)
    {B R d ε : ℝ} (hB : 0 < B) (hR : 0 < R) (hd : 0 < d) (hε : 0 < ε)
    (loRat hiRat loAlg hiAlg : ℕ → ℝ) (rCut aCut : ℕ → ℕ)
    (rLo : Tendsto (fun N => loRat N / FifthOwnRationalPopulation.workScale N) atTop (𝓝 (1 / d)))
    (rHi : Tendsto (fun N => hiRat N / FifthOwnRationalPopulation.workScale N) atTop (𝓝 (1 / d)))
    (aLo : Tendsto (fun N => loAlg N / FifthOwnRationalPopulation.workScale N) atTop (𝓝 (1 / d + d * B)))
    (aHi : Tendsto (fun N => hiAlg N / FifthOwnRationalPopulation.workScale N) atTop (𝓝 (1 / d + d * B)))
    (rScale : Tendsto (fun N => AuxiliaryUniformDensity.Y rCut N / IntegerInputScales.H N) atTop (𝓝 R))
    (aScale : Tendsto (fun N => AuxiliaryUniformDensity.Y aCut N / IntegerInputScales.H N) atTop (𝓝 B)) :
    ∀ᶠ N : ℕ in atTop, ∀ x y : ℝ, 0 < x → 0 < y →
      loRat N ≤ Real.log x → Real.log x ≤ hiRat N →
      loAlg N ≤ Real.log y → Real.log y ≤ hiAlg N →
      Real.exp (-(auxTerminalLoss B R d + ε) * IntegerInputScales.H N) ≤
        (SmoothRatios.Ψ (2 ^ rCut N) x / x) * (SmoothRatios.Ψ (2 ^ aCut N) y / y) := by
  have rPos : 0 < (1 : ℝ) / d := by positivity
  have aPos : 0 < 1 / d + d * B := by positivity
  filter_upwards [
    AuxiliaryUniformDensity.density rh _ _ _ rPos hR (half_pos hε)
      loRat hiRat rCut rLo rHi rScale,
    AuxiliaryUniformDensity.density rh _ _ _ aPos hB (half_pos hε)
      loAlg hiAlg aCut aLo aHi aScale] with N rBound aBound
  intro x y hx hy hxLo hxHi hyLo hyHi
  have r := rBound x hx hxLo hxHi
  have a := aBound y hy hyLo hyHi
  apply le_trans _ (mul_le_mul r a (Real.exp_pos _).le ((Real.exp_pos _).le.trans r))
  rw [← Real.exp_add]
  apply le_of_eq
  congr 1
  unfold auxTerminalLoss
  field_simp [hd.ne', hB.ne', hR.ne']
  ring

/-- Convert the two finite hit floors into a lower bound on the expected
number of accepted rows once the measured population satisfies the budget. -/
theorem terminal_joint_count_floor {E F : Type*} (p : Law E) (c : E → Law F)
    (rational : E → Prop) (algebraic : E → F → Prop)
    {B R d margin noise H population : ℝ} (hH : 0 ≤ H)
    (hPopulation : Real.exp (B * H) ≤ population)
    (hTerminal : auxTerminalLoss B R d + margin ≤ B)
    (hRat : Real.exp (-((1 / (3 * d * R)) + noise) * H) ≤ p.prob rational)
    (hAlg : ∀ x ∈ p.support, rational x →
      Real.exp (-((1 / d + d * B) / (3 * B) + noise) * H) ≤ (c x).prob (algebraic x)) :
    Real.exp ((margin - 2 * noise) * H) ≤
      population * (joint p c).prob (fun x => rational x.1 ∧ algebraic x.1 x.2) := by
  have hJoint := joint_hit_floor p c rational algebraic hRat (Real.exp_pos _).le hAlg
  apply le_trans _ (mul_le_mul hPopulation hJoint (by positivity)
    ((Real.exp_pos _).le.trans hPopulation))
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have bound := mul_le_mul_of_nonneg_right hTerminal hH
  unfold auxTerminalLoss at bound
  linarith only [bound, show (margin - 2 * noise) * H = margin * H - 2 * noise * H by ring,
    show -((1 / (3 * d * R)) + noise) * H + -((1 / d + d * B) / (3 * B) + noise) * H =
      -(1 / (3 * d * R) + (1 / d + d * B) / (3 * B) + 2 * noise) * H by ring,
    show -(1 / (3 * d * R) + (1 / d + d * B) / (3 * B) + 2 * noise) * H =
      -(1 / (3 * d * R) + (1 / d + d * B) / (3 * B)) * H - 2 * noise * H by ring,
    show (1 / (3 * d * R) + (1 / d + d * B) / (3 * B) + margin) * H =
      (1 / (3 * d * R) + (1 / d + d * B) / (3 * B)) * H + margin * H by ring]

private theorem conditioned_event_mul {Ω : Type*} (p : Law Ω) (P Q : Ω → Prop) :
    p.prob P * (conditioned p P).prob Q = p.prob (fun x => P x ∧ Q x) := by
  change p.prob P * (conditioned p P).mean _ = p.mean _
  rw [conditionalIntegral]
  apply p.congr
  intro x _
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [keep, hP, hQ]

/-- Compose three successive success events in one fixed trial. The caller
supplies the actual event law and its relation to the fixed splitter;
the stage events do not need independence. -/
theorem eventual_trial_yield {Ω : Type*} (law : ℕ → Law Ω)
    (first second third : ℕ → Ω → Prop) (success : ℕ → ℝ)
    (base ξ r₁ r₂ r₃ weight : ℝ) (hWeight : 0 < weight)
    (hRate : r₁ + r₂ + r₃ ≤ 2 * base + ξ)
    (h₁ : ∀ᶠ N : ℕ in atTop,
      Real.exp (-r₁ * IntegerInputScales.H N) ≤ (law N).prob (first N))
    (h₂ : ∀ᶠ N : ℕ in atTop,
      Real.exp (-r₂ * IntegerInputScales.H N) ≤
        (conditioned (law N) (first N)).prob (second N))
    (h₃ : ∀ᶠ N : ℕ in atTop,
      Real.exp (-r₃ * IntegerInputScales.H N) ≤
        (conditioned (law N) (fun x => first N x ∧ second N x)).prob (third N))
    (hSplitter : ∀ᶠ N : ℕ in atTop,
      weight * (law N).prob (fun x => (first N x ∧ second N x) ∧ third N x) ≤ success N) :
    ∃ w : ℝ, 0 < w ∧ ∀ᶠ N : ℕ in atTop,
      w * Real.exp (-(2 * base + ξ) * IntegerInputScales.H N) ≤ success N := by
  refine ⟨weight, hWeight, ?_⟩
  filter_upwards [h₁, h₂, h₃, hSplitter, FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0]
    with N hOne hTwo hThree hActual hH
  let H := IntegerInputScales.H N
  have hJoint := mul_le_mul hOne hTwo (Real.exp_pos _).le
    ((Real.exp_pos _).le.trans hOne)
  rw [conditioned_event_mul] at hJoint
  have hAll := mul_le_mul hJoint hThree (by positivity)
    ((mul_pos (Real.exp_pos _) (Real.exp_pos _)).le.trans hJoint)
  rw [conditioned_event_mul, ← Real.exp_add, ← Real.exp_add] at hAll
  apply le_trans _ hActual
  apply mul_le_mul_of_nonneg_left _ hWeight.le
  apply le_trans _ hAll
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right (neg_le_neg hRate) hH
  convert h using 1
  ring

/-- The price theorem for individual reports applies to both separate
cutoffs. A fixed pair of reports still costs subexponentially. -/
theorem relaxed_report_overhead (K ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ r a : ℕ,
      r + 1 ≤ N.size → a + 1 ≤ N.size →
      Real.log 2 * r ≤ K * IntegerInputScales.H N →
      Real.log 2 * a ≤ K * IntegerInputScales.H N →
      ((BitAuxiliaryPaidReport.reportAllowance N (2 ^ r) : ℕ) : ℝ) +
        (BitAuxiliaryPaidReport.reportAllowance N (2 ^ a) : ℝ) ≤
        Real.exp (ε * IntegerInputScales.H N) := by
  have hp := half_pos hε
  filter_upwards [BitAuxiliaryReportRate.actual K (ε / 2) hp,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (Real.log 2 / (ε / 2))]
    with N price enough
  intro r a hr ha hR hA
  have report (e : ℕ) (he : e + 1 ≤ N.size) (hE : Real.log 2 * e ≤ K * IntegerInputScales.H N) :
      (BitAuxiliaryPaidReport.reportAllowance N (2 ^ e) : ℝ) ≤
        Real.exp (ε / 2 * IntegerInputScales.H N) := by
    apply price e he
    simpa only [FifthHighBoxes.E, mul_comm] using hE
  have hLog : Real.log 2 ≤ ε / 2 * IntegerInputScales.H N := by
    have h := (div_le_iff₀ hp).mp enough
    simpa only [mul_comm] using h
  have hTwo : (2 : ℝ) ≤ Real.exp (ε / 2 * IntegerInputScales.H N) := calc
    2 = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    _ ≤ _ := Real.exp_le_exp.mpr hLog
  calc
    _ ≤ Real.exp (ε / 2 * IntegerInputScales.H N) +
        Real.exp (ε / 2 * IntegerInputScales.H N) := add_le_add (report r hr hR) (report a ha hA)
    _ = 2 * Real.exp (ε / 2 * IntegerInputScales.H N) := by ring
    _ ≤ Real.exp (ε / 2 * IntegerInputScales.H N) *
        Real.exp (ε / 2 * IntegerInputScales.H N) := mul_le_mul_of_nonneg_right hTwo (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Stage2JointYieldClosure

#print axioms Stage2JointYieldClosure.joint_hit_floor
#print axioms Stage2JointYieldClosure.terminal_density_product
#print axioms Stage2JointYieldClosure.terminal_joint_count_floor
#print axioms Stage2JointYieldClosure.eventual_trial_yield
#print axioms Stage2JointYieldClosure.relaxed_report_overhead
