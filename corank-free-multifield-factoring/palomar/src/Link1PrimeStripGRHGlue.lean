/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ParsevalPrimeStrip
public import NativePrimeTwistConstant
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import OriginalSmoothRationalGrid
public import GaussianFibres
public import PhysicalSmoothSieve
import all NativePrimeTwistConstant
import all OriginalSmoothRationalGrid
import all GaussianFibres
import all PhysicalSmoothSieve

@[expose] public section

/-! Finite source-to-bulk counting and the available character-prefix estimate.
The slope count uses variance and source occupancy as separate premises. -/
namespace Link1PrimeStripGRHGlue

open Finset Filter
open scoped BigOperators Topology

/-- Chebyshev bound on the source mass of bad slopes. The factor U bounds one
source fiber. It can include the additive one needed for sparse fibers. -/
theorem bad_source_count_le {S X : Type*} [DecidableEq S] [DecidableEq X]
    (slopes : Finset S) (source : Finset X) (slope : X → S)
    (hits : S → ℝ) {μ U : ℝ} (hμ : 0 < μ) (hU : 0 ≤ U)
    (hFiber : ∀ s ∈ ParsevalPrimeStrip.badSlopes slopes hits μ,
      ((source.filter fun x => slope x = s).card : ℝ) ≤ U) :
    (((ParsevalPrimeStrip.badSlopes slopes hits μ).biUnion
      (fun s => source.filter fun x => slope x = s)).card : ℝ) ≤
      U * ((∑ s ∈ slopes, (hits s - μ) ^ 2) / (μ / 2) ^ 2) := by
  classical
  let bad := ParsevalPrimeStrip.badSlopes slopes hits μ
  let fiber := fun s => source.filter fun x => slope x = s
  have hCardNat : (bad.biUnion fiber).card ≤ ∑ s ∈ bad, (fiber s).card :=
    Finset.card_biUnion_le
  have hCard : ((bad.biUnion fiber).card : ℝ) ≤ ∑ s ∈ bad, ((fiber s).card : ℝ) := by
    exact_mod_cast hCardNat
  have hBad := ParsevalPrimeStrip.badSlopes_card_mul_sq_le slopes hits μ hμ
  have hPos : 0 < (μ / 2) ^ 2 := by positivity
  have hSlopes : (bad.card : ℝ) ≤
      (∑ s ∈ slopes, (hits s - μ) ^ 2) / (μ / 2) ^ 2 :=
    (le_div_iff₀ hPos).2 hBad
  calc
    ((bad.biUnion fiber).card : ℝ) ≤ ∑ s ∈ bad, ((fiber s).card : ℝ) := hCard
    _ ≤ ∑ _s ∈ bad, U := Finset.sum_le_sum hFiber
    _ = U * bad.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hSlopes hU

/-- Count off-diagonal collisions across the prime-modulus family. The indexing
finset can be the off-diagonal pairs of smooth integers in the bulk interval. -/
theorem averaged_off_diagonal {D : Type*} (pairs : Finset D) (primes : Finset ℕ)
    (difference : D → ℕ) (M : ℕ)
    (hPrime : ∀ p ∈ primes, p.Prime ∧ M < p)
    (hDiff : ∀ d ∈ pairs, 0 < difference d ∧ difference d < (M + 1) ^ 2) :
    (∑ p ∈ primes, (pairs.filter (fun d => p ∣ difference d)).card) ≤ pairs.card := by
  classical
  have each (d : D) (hd : d ∈ pairs) : (primes.filter (· ∣ difference d)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp, dp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, dq⟩ := Finset.mem_filter.mp hq
    exact ParsevalPrimeStrip.at_most_one_prime_dvd_of_lt_sq p q (difference d) M
      (hPrime p hp).1 (hPrime q hq).1 (hPrime p hp).2 (hPrime q hq).2
      (hDiff d hd).1 (hDiff d hd).2 dp dq
  calc
    (∑ p ∈ primes, (pairs.filter (fun d => p ∣ difference d)).card) =
        ∑ p ∈ primes, ∑ d ∈ pairs, (if p ∣ difference d then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro p _
      exact (Finset.sum_boole (R := ℕ) (fun d => p ∣ difference d) pairs).symm
    _ = ∑ d ∈ pairs, ∑ p ∈ primes, (if p ∣ difference d then 1 else 0 : ℕ) :=
      Finset.sum_comm
    _ = ∑ d ∈ pairs, (primes.filter (· ∣ difference d)).card := by
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_boole (R := ℕ) (fun p => p ∣ difference d) primes
    _ ≤ pairs.card := by simpa using (Finset.sum_le_sum each)

/-- The weighted bad mass at one modulus. This retains both occupancy terms
and uses a conditional divisor weight supplied by the caller. -/
theorem weighted_bad_mass_per_modulus {q H S bad occupancy divisorWeight : ℝ}
    (hq : 0 < q) (hH : 0 < H) (hS : 0 < S)
    (ho0 : 0 ≤ occupancy) (hw0 : 0 ≤ divisorWeight)
    (hb : bad ≤ q ^ 2 / H) (ho : occupancy ≤ 1 + S / q)
    (hw : divisorWeight ≤ 1 / q) :
    bad * occupancy * divisorWeight / S ≤ q / (H * S) + 1 / H := by
  have hBadOcc := mul_le_mul hb ho ho0 (by positivity : 0 ≤ q ^ 2 / H)
  have hProduct := mul_le_mul hBadOcc hw hw0
    (by positivity : 0 ≤ q ^ 2 / H * (1 + S / q))
  apply (div_le_div_of_nonneg_right hProduct hS.le).trans_eq
  field_simp [hq.ne', hH.ne', hS.ne']

/-- The two contributions in the corrected slope union bound have
the required decay exponents. -/
theorem weighted_slope_margin {B a t : ℝ}
    (hB : 2 / 5 ≤ B) (hSchedule : 2 * a + 2 * t + 2 / 5 ≤ 3 * B) :
    2 * a - 3 * B + 2 * t ≤ -(2 / 5) ∧ a - 2 * B + t ≤ -(2 / 5) := by
  obtain ⟨h₁, h₂⟩ := ParsevalPrimeStrip.slope_coupling_both_terms_ge_two_fifths B a t hSchedule hB
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- The same primitive-character hypothesis as the OneNorm paper interface. -/
def PrimitiveDirichletGRH : Prop :=
  ∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (s : ℂ),
    χ.IsPrimitive → χ ≠ 1 → 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- Identify Brown's continuation with Mathlib's L-function on the positive
half-plane, then use the primitive hypothesis in the critical strip. -/
theorem continued_grh (grh : PrimitiveDirichletGRH) : CharacterAbel.GRH := by
  intro m hm χ hn hp z hz0 hz
  let _ : NeZero m := ⟨hm.ne'⟩
  let U : Set ℂ := {w | 0 < w.re}
  have hOpen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hConnected : IsPreconnected U :=
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hRegular : DifferentiableOn ℂ (CharacterAbel.continued χ) U :=
    fun _ hw => (CharacterAbel.regular hm χ hn hw).differentiableWithinAt
  have hTwo : (2 : ℂ) ∈ U := by norm_num [U]
  have hOneOpen : IsOpen {w : ℂ | 1 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hTwoRight : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by norm_num
  have hAgree : CharacterAbel.continued χ =ᶠ[𝓝 (2 : ℂ)] DirichletCharacter.LFunction χ := by
    filter_upwards [hOneOpen.mem_nhds hTwoRight] with w hw
    exact (CharacterAbel.agrees hm χ hw).trans (χ.LFunction_eq_LSeries hw).symm
  have hEq := (hRegular.analyticOnNhd hOpen).eqOn_of_preconnected_of_eventuallyEq
    ((DirichletCharacter.differentiable_LFunction hn).differentiableOn.analyticOnNhd hOpen)
    hConnected hTwo hAgree
  have hZero : DirichletCharacter.LFunction χ z = 0 := (hEq hz0).symm.trans hz
  by_cases h : z.re < 1
  · exact grh m χ z hp hn hz0 h hZero
  · exact False.elim (χ.LFunction_ne_zero_of_one_le_re (Or.inl hn) (le_of_not_gt h) hZero)

/-- The offset and slope map to unit ratio coordinates at Q and q.
The exceptional nonunit cells are excluded from this marked estimate. -/
noncomputable def markedCells (Q q : ℕ) [NeZero q] (offsets : Finset ℕ) : Finset (ℕ × ZMod q) := by
  classical
  exact (offsets ×ˢ Finset.univ).filter fun a =>
    IsUnit (a.1 : ZMod Q) ∧ IsUnit ((a.1 : ZMod q) - (Q : ZMod q) * a.2)

/-- Brown's centered finite large-sieve bound on one Cartesian strip with
prime denominators. The theorem uses the actual offset and slope CRT map. -/
theorem cartesian_marked_excess (grh : PrimitiveDirichletGRH) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q M lo T cap y vLo vHi bLo bLen : ℕ) [NeZero q]
        (qs rs B : Finset ℕ),
        0 < M → vLo ≤ vHi → B ⊆ Ico bLo (bLo + bLen) →
        let V := SmoothDenominatorMarginal.numerators q y vLo vHi
        (∀ Q ∈ qs, Q.Prime ∧ lo ≤ Q ∧ Q ≤ M ∧ Q.Coprime q) →
        (∀ Q ∈ qs, ∀ r ∈ rs, r < Q) →
        (∀ v ∈ V, ∀ b ∈ B, v * b ≤ T) →
        (∀ b ∈ B, b.Prime ∧ b ≤ cap) →
        (∀ Q ∈ qs, ∀ v ∈ V, v.Coprime Q ∧ v.Coprime q) →
        (∀ Q ∈ qs, ∀ b ∈ B, b.Coprime Q ∧ b.Coprime q) →
        (∀ r ∈ rs, ∀ v ∈ V, ∀ b ∈ B, v ≤ r * b) →
        (lo : ℝ) * (∑ Q ∈ qs, ∑ a ∈ markedCells Q q rs,
          (OriginalSmoothRationalGrid.excess C q Q 1 cap vHi bLen a V B) ^ 2) ≤
          ((M : ℝ) ^ 2 + 4 * Real.pi * (T + 1)) * (T.size * (V.card : ℝ) * B.card) := by
  classical
  obtain ⟨C, hC, bound⟩ :=
    OriginalSmoothRationalGrid.integrated (I := Unit) (J := Unit) (continued_grh grh)
  refine ⟨C, hC, ?_⟩
  intro q M lo T cap y vLo vHi bLo bLen _ qs rs B hM hV hB
    V hQ hR hT hDen hNumUnit hDenUnit hGeom
  let u (Q : ℕ) (a : ℕ × ZMod q) : (ZMod Q)ˣ × (ZMod q)ˣ :=
    if h : a ∈ markedCells Q q rs then
      let hUnits := (Finset.mem_filter.mp (show a ∈ (rs ×ˢ Finset.univ).filter
        (fun a => IsUnit (a.1 : ZMod Q) ∧
          IsUnit ((a.1 : ZMod q) - (Q : ZMod q) * a.2)) from h)).2
      (hUnits.1.unit, hUnits.2.unit)
    else (1, 1)
  have hCode (Q : ℕ) (a : ℕ × ZMod q) (ha : a ∈ markedCells Q q rs) :
      RationalSampling.code Q q 1 1 a = RationalSampling.embed Q q (u Q a) := by
    simp [u, ha, RationalSampling.code, RationalSampling.embed]
  have hPos (v : ℕ) (hv : v ∈ V) : 0 < v :=
    Nat.zero_lt_of_lt ((Finset.mem_Ioc.mp (Finset.mem_filter.mp hv).1).1)
  have hCells (Q : ℕ) : markedCells Q q rs ⊆ rs ×ˢ Finset.univ :=
    Finset.filter_subset _ _
  have h := bound q 1 M lo T cap y qs rs V B {()} {()} (fun _ => ()) (fun _ => ())
    (fun _ => vLo) (fun _ => vHi) (fun _ => bLo) (fun _ => bLen)
    (fun _ => 1) (fun _ => 1) (OriginalRational.unit q) (fun Q => markedCells Q q rs) u
    hM (by decide) (by simp) (by simp)
    (by
      intro i _
      cases i
      apply And.intro hV
      simp [RationalGridEnergy.cell, V])
    (by simpa [RationalGridEnergy.cell] using hB)
    hQ hR hT hPos hDen hNumUnit hDenUnit
    (fun Q hQmem => OriginalRational.unitVal (hQ Q hQmem).2.2.2)
    (by simp) (by simp) (fun Q _ => hCells Q) (fun Q _ a ha => hCode Q a ha)
    (fun Q _ a ha v hv b hb => by
      simpa using hGeom a.1 (Finset.mem_product.mp (hCells Q ha)).1 v hv b hb)
  simpa [RationalGridEnergy.cell] using h

/-- Bound the weighted source occupancy using ordered distinct pair counts
across the bad bins, without requiring a bound for each separate bin. -/
theorem weighted_occupancy_le {I : Type*} (bins : Finset I) (n : I → ℕ)
    (w : I → ℝ) (hw : ∀ i ∈ bins, 0 ≤ w i) :
    (∑ i ∈ bins, w i * (n i : ℝ)) ≤
      (∑ i ∈ bins, w i) + Real.sqrt (∑ i ∈ bins, (w i) ^ 2) *
        Real.sqrt (∑ i ∈ bins, ((n i * (n i - 1) : ℕ) : ℝ)) := by
  let pairs (i : I) := ((n i * (n i - 1) : ℕ) : ℝ)
  have hEach (i : I) : (n i : ℝ) ≤ 1 + Real.sqrt (pairs i) := by
    by_cases h : n i = 0
    · simp [h, pairs]
    have hNat : 1 ≤ n i := Nat.pos_of_ne_zero h
    have hn : (1 : ℝ) ≤ n i := by exact_mod_cast hNat
    have hPairs : pairs i = (n i : ℝ) * ((n i : ℝ) - 1) := by
      simp only [pairs, Nat.cast_mul, Nat.cast_sub hNat, Nat.cast_one]
    have hBound : (n i : ℝ) - 1 ≤ Real.sqrt (pairs i) := by
      rw [Real.le_sqrt (sub_nonneg.mpr hn) (by unfold pairs; positivity), hPairs]
      nlinarith
    linarith only [hBound]
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt bins w (fun i => Real.sqrt (pairs i))
  have hSquare (i : I) : Real.sqrt (pairs i) ^ 2 = pairs i :=
    Real.sq_sqrt (by unfold pairs; positivity)
  simp_rw [hSquare] at hCS
  calc
    (∑ i ∈ bins, w i * (n i : ℝ)) ≤ ∑ i ∈ bins, w i * (1 + Real.sqrt (pairs i)) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hEach i) (hw i hi)
    _ = (∑ i ∈ bins, w i) + ∑ i ∈ bins, w i * Real.sqrt (pairs i) := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add_right hCS _

/-- What follows from the available Brown character theorem: the interval
difference of two weighted character prefixes has a 3/5-power bound. -/
theorem weighted_character_interval (grh : PrimitiveDirichletGRH)
    {m l u : ℕ} (hm : 0 < m) (hl : 0 < l) (hu : 0 < u)
    (χ : CharacterPhases.Character m) (hn : χ ≠ 1)
    (hp : DirichletCharacter.IsPrimitive χ) :
    ‖EulerPrimeShells.mangoldtPrefix χ 0 u - EulerPrimeShells.mangoldtPrefix χ 0 l‖ ≤
      NativePrimeTwistConstant.A * EulerCutoff.size m 0 *
        (NativePrimeCharacterBound.tauBound u + NativePrimeCharacterBound.tauBound l) := by
  calc
    _ ≤ ‖EulerPrimeShells.mangoldtPrefix χ 0 u‖ +
        ‖EulerPrimeShells.mangoldtPrefix χ 0 l‖ := norm_sub_le _ _
    _ ≤ _ := (add_le_add
      (NativePrimeTwistConstant.coefficient_complete (continued_grh grh) hm hu χ hn hp)
      (NativePrimeTwistConstant.coefficient_complete (continued_grh grh) hm hl χ hn hp)).trans_eq
      (by ring)

/-- An off-diagonal difference is counted by at most one pair of prime moduli
when the two quotients meet the separate square bounds. -/
theorem unique_joint_collision {Q₁ Q₂ q₁ q₂ D M A : ℕ}
    (hQ₁ : Q₁.Prime) (hQ₂ : Q₂.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hM₁ : M < Q₁) (hM₂ : M < Q₂) (hA₁ : A < q₁) (hA₂ : A < q₂)
    (hD : 0 < D) (hBig : D < (M + 1)^2) (hSmall : D / Q₁ < (A + 1)^2)
    (hd₁ : Q₁ * q₁ ∣ D) (hd₂ : Q₂ * q₂ ∣ D) :
    Q₁ = Q₂ ∧ q₁ = q₂ := by
  have hQ : Q₁ = Q₂ := ParsevalPrimeStrip.at_most_one_prime_dvd_of_lt_sq _ _ _ _
    hQ₁ hQ₂ hM₁ hM₂ hD hBig
    ((dvd_mul_right Q₁ q₁).trans hd₁) ((dvd_mul_right Q₂ q₂).trans hd₂)
  subst Q₂
  constructor
  · rfl
  have divided (q : ℕ) (hd : Q₁ * q ∣ D) : q ∣ D / Q₁ := by
    obtain ⟨k, hk⟩ := hd
    rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hQ₁.pos]
    exact dvd_mul_right _ _
  have hDivPos : 0 < D / Q₁ := Nat.div_pos (Nat.le_of_dvd hD ((dvd_mul_right Q₁ q₁).trans hd₁)) hQ₁.pos
  exact ParsevalPrimeStrip.at_most_one_prime_dvd_of_lt_sq _ _ _ _
    hq₁ hq₂ hA₁ hA₂ hDivPos hSmall (divided q₁ hd₁) (divided q₂ hd₂)

/-- The acceptance lower bound needed to transfer a smooth divisor estimate
through an extra probe predicate. Here all three masses use the same law. -/
theorem filtered_divisor_ratio {divisorMass acceptedMass smoothMass C retention q : ℝ}
    (hAccepted : 0 < acceptedMass) (hRetention : 0 < retention)
    (hC : 0 ≤ C) (hq : 0 < q)
    (hBound : divisorMass ≤ (C / q) * smoothMass)
    (hKeep : retention * smoothMass ≤ acceptedMass) :
    divisorMass / acceptedMass ≤ (C / q) / retention := by
  have hPrice : 0 ≤ (C / q) / retention := by positivity
  apply (div_le_iff₀ hAccepted).2
  have multiplied := mul_le_mul_of_nonneg_left hKeep hPrice
  rw [← mul_assoc, div_mul_cancel₀ _ hRetention.ne'] at multiplied
  exact hBound.trans multiplied

/-- A Gaussian weight at most k indices away carries at most the explicit
multiplicative error. This bounds the block comparison before conditioning. -/
theorem gaussian_block_upper {σ H t k : ℝ} (ht : |t| ≤ k) :
    GaussianFibres.gaussian σ (H + t) ≤ GaussianFibres.gaussian σ H *
      Real.exp (Real.pi * (2 * |H| * k + k^2) / σ^2) := by
  have hk : 0 ≤ k := (abs_nonneg t).trans ht
  have hCross : -H * t ≤ |H| * k := calc
    -H * t ≤ |H| * |t| := by simpa only [abs_mul, abs_neg] using le_abs_self (-H * t)
    _ ≤ |H| * k := mul_le_mul_of_nonneg_left ht (abs_nonneg H)
  have hBase : H^2 - (H + t)^2 ≤ 2 * |H| * k + k^2 := by
    nlinarith only [hCross, sq_nonneg t, sq_nonneg k]
  simp only [GaussianFibres.gaussian, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hScaled := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hBase (sq_nonneg σ)) Real.pi_pos.le
  have hEq : -Real.pi * ((H + t) / σ)^2 - (-Real.pi * (H / σ)^2) =
      Real.pi * ((H^2 - (H + t)^2) / σ^2) := by
    ring
  rw [← hEq, ← mul_div_assoc] at hScaled
  exact sub_le_iff_le_add'.mp hScaled

/-- Brown's actual ordinary interval count gives the saddle exponent in a
finite ratio of divisible smooth values to all smooth values. -/
theorem ordinary_smooth_window_divisor (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop, ∀ e x len a : ℕ, 64 ≤ e → 0 < x → 0 < a →
      let y : ℕ := 2^e
      let Y := Real.log y
      let β := SmoothRatios.saddle e (Real.log x)
      let r := (len : ℝ) / (x : ℝ)
      u * Y = Real.log x → u ≤ Y → Y ≤ u^4 →
      Real.exp (-(TiltedLimits.eta u)) ≤ r → r ≤ 1 / u →
      Real.log a ≤ Y * (TiltedPrimeBand.L u)^5 →
      PhysicalSmoothWindow.precision u ≤ 1 / 2 →
      0 < r * SmoothRatios.Ψ y x →
      ((ScalarPopulations.segment y x len a).card : ℝ) /
          ((ScalarPopulations.segment y x len 1).card : ℝ) ≤ 3 * (a : ℝ)^(-β) := by
  filter_upwards [PhysicalSmoothSieve.segmentFrom rh] with u h
  intro e x len a he hx ha y Y β r hEq hLow hHigh hLenLow hLenHigh hA hErr hMass
  have hNum := h e x len a he hx ha hEq hLow hHigh hLenLow hLenHigh hA
  have hOne : Real.log ((1 : ℕ) : ℝ) ≤ Y * (TiltedPrimeBand.L u) ^ 5 := by
    rw [Nat.cast_one, Real.log_one]
    exact (Real.log_natCast_nonneg a).trans hA
  have hDen := h e x len 1 he hx Nat.zero_lt_one hEq hLow hHigh hLenLow hLenHigh hOne
  let B := r * SmoothRatios.Ψ y x
  let f := (a : ℝ) ^ (-β)
  have hB : 0 < B := hMass
  have hf : 0 ≤ f := Real.rpow_nonneg (Nat.cast_nonneg _) _
  change |((ScalarPopulations.segment y x len a).card : ℝ) - B*f| ≤ B*f*PhysicalSmoothWindow.precision u at hNum
  rw [Nat.cast_one] at hDen
  change |((ScalarPopulations.segment y x len 1).card : ℝ) - B*(1 : ℝ)^(-β)| ≤ B*(1 : ℝ)^(-β)*PhysicalSmoothWindow.precision u at hDen
  simp only [Real.one_rpow, mul_one] at hDen
  have smallB := mul_le_mul_of_nonneg_left hErr hB.le
  have smallBF := mul_le_mul_of_nonneg_left hErr (mul_nonneg hB.le hf)
  have lower : B / 2 ≤ ((ScalarPopulations.segment y x len 1).card : ℝ) := by
    linarith only [(abs_le.mp hDen).1, smallB]
  have upper : ((ScalarPopulations.segment y x len a).card : ℝ) ≤ (3/2) * B * f := by
    linarith only [(abs_le.mp hNum).2, smallBF]
  apply (div_le_iff₀ ((half_pos hB).trans_le lower)).2
  have comp := mul_le_mul_of_nonneg_left lower (show 0 ≤ 3*f by positivity)
  exact upper.trans (by linarith only [comp])

end Link1PrimeStripGRHGlue

#print axioms Link1PrimeStripGRHGlue.bad_source_count_le
#print axioms Link1PrimeStripGRHGlue.weighted_character_interval
#print axioms Link1PrimeStripGRHGlue.averaged_off_diagonal
#print axioms Link1PrimeStripGRHGlue.weighted_bad_mass_per_modulus
#print axioms Link1PrimeStripGRHGlue.weighted_slope_margin
#print axioms Link1PrimeStripGRHGlue.continued_grh
#print axioms Link1PrimeStripGRHGlue.weighted_occupancy_le
#print axioms Link1PrimeStripGRHGlue.cartesian_marked_excess
#print axioms Link1PrimeStripGRHGlue.unique_joint_collision
#print axioms Link1PrimeStripGRHGlue.filtered_divisor_ratio
#print axioms Link1PrimeStripGRHGlue.gaussian_block_upper
#print axioms Link1PrimeStripGRHGlue.ordinary_smooth_window_divisor
