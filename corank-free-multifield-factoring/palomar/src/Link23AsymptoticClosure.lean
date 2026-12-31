/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Link23BezoutGaussianGlue
public import AuxiliaryUniformDensity
public import AcceptedCountTransfer
public import Mathlib.Data.Nat.Factorization.Basic
public import PrimeHarmonic
public import NativePrimeCharacterBound
import all AuxiliaryUniformDensity
import all AcceptedCountTransfer
import all PrimeHarmonic
import all NativePrimeCharacterBound

@[expose] public section

namespace Link23AsymptoticClosure

open Filter Real FiniteExpectation OriginalFieldLaw
open scoped Classical Topology
open IntegerInputScales
open FifthOwnRationalPopulation (rootScale workScale timeTop)

private theorem root_log_eq {N : ℕ} (hD : 1 ≤ D N) (hLam : 1 ≤ lam N) :
    Real.log (rootScale N) = (lam N - Real.log (lam N)) / 3 := by
  have hLamPos := zero_lt_one.trans_le hLam
  have hDPos := zero_lt_one.trans_le hD
  have hN : 0 < Real.log (N : ℝ) := by
    have h : D N * lam N = Real.log (N : ℝ) := div_mul_cancel₀ _ hLamPos.ne'
    exact h ▸ mul_pos hDPos hLamPos
  change Real.log ((D N) ^ (1/3 : ℝ)) = _
  rw [Real.log_rpow hDPos, D, Real.log_div hN.ne' hLamPos.ne']
  change (1 / 3 : ℝ) * (lam N - Real.log (lam N)) = _
  ring

/-- The upper half of Brown's ordinary smooth prefix estimate, uniform
over all saddle indices in the specified range. -/
theorem prefix_upper_from_index (rh : RiemannHypothesis) {c C ε : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε) (hSmall : ε < c / 3) :
    ∃ U : ℝ, ∀ᶠ N : ℕ in atTop, ∀ (u : ℝ) (e : ℕ),
      U ≤ u → c * rootScale N ≤ u → u ≤ C * rootScale N → 64 ≤ e →
      let y : ℕ := 2 ^ e
      let Y : ℝ := Real.log y
      let X := Real.exp (u * Y)
      u ≤ Y → Y ≤ u ^ 4 →
        SmoothRatios.Ψ y X / X ≤ Real.exp (-(c / 3 - ε) * H N) := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp (PhysicalSmoothDensity.fromRH rh)
  refine ⟨max U 1, ?_⟩
  have hεc : 0 < ε / c := div_pos hε hc
  filter_upwards [geometry, lamTop.eventually_ge_atTop (2 * Real.log (8 * C)),
    FifthSharpDensity.overhead (530 - Real.log c) (ε / c / 2) (half_pos hεc),
    FifthSharpDensity.overhead 0 (ε / c / 4) (by positivity)] with N hGeo hLarge hOver hLog
  intro u e hu huLow huHigh he y Y X hLow hHigh
  have h1 : 1 ≤ u := (le_max_right _ _).trans hu
  have hup : 0 < u := zero_lt_one.trans_le h1
  have hx : 0 < rootScale N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hGeo.1) _
  have hLam := zero_lt_one.trans_le hGeo.2.1
  have lRoot := root_log_eq hGeo.1 hGeo.2.1
  have lo := Real.log_le_log (mul_pos hc hx) huLow
  have hi := Real.log_le_log hup huHigh
  rw [Real.log_mul hc.ne' hx.ne', lRoot] at lo
  rw [Real.log_mul hC.ne' hx.ne', lRoot] at hi
  have hL : TiltedPrimeBand.L u ≤ lam N := by
    unfold TiltedPrimeBand.L
    rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hup.ne']
    rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hC.ne'] at hLarge
    linarith only [hi, hLarge, hLam, Real.log_nonneg hGeo.2.1]
  have hLp : 0 < TiltedPrimeBand.L u := Real.log_pos (by linarith only [h1])
  have price : (1 / 3 - ε / c) * lam N ≤
      Real.log u - (530 + Real.log (TiltedPrimeBand.L u)) := by
    have logCompare := Real.log_le_log hLp hL
    change 530 - Real.log c + Real.log (lam N) ≤ (ε / c / 2) * lam N at hOver
    have hLog' : Real.log (lam N) ≤ (ε / c / 4) * lam N := by simpa only [zero_add] using hLog
    have ec := mul_nonneg hεc.le hLam.le
    linarith only [lo, logCompare, hOver, hLog', ec,
      show (1 / 3 - ε / c) * lam N = lam N / 3 - (ε / c) * lam N by ring,
      show (ε / c / 2) * lam N = (ε / c) * lam N / 2 by ring,
      show (ε / c / 4) * lam N = (ε / c) * lam N / 4 by ring]
  have hFactor : 0 ≤ (1 / 3 - ε / c) * lam N :=
    mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ hc).2 (by linarith only [hSmall]))) hLam.le
  have hProduct := mul_le_mul price huLow (mul_nonneg hc.le hx.le) (hFactor.trans price)
  have priceEq : ((1 / 3 - ε / c) * lam N) * (c * rootScale N) =
      (c / 3 - ε) * H N := by
    change _ = (c / 3 - ε) * (rootScale N * lam N)
    field_simp [hc.ne']
  rw [priceEq] at hProduct
  have hHT := (abs_le.mp (hU u ((le_max_left _ _).trans hu) e he hLow hHigh)).2
  have hDensity : 0 < SmoothRatios.Ψ y X / X :=
    div_pos (SmoothRatios.positive (Real.one_le_exp (mul_nonneg hup.le (hup.trans_le hLow).le)))
      (Real.exp_pos _)
  apply (Real.log_le_log_iff hDensity (Real.exp_pos _)).mp
  rw [Real.log_exp]
  linarith only [hHT, hProduct,
    show (Real.log u - (530 + Real.log (TiltedPrimeBand.L u))) * u =
      u * Real.log u - u * (530 + Real.log (TiltedPrimeBand.L u)) by ring]

/-- Two-sided RH density bounds throughout a positive residual-height
window. The constants are fixed while the point in the window may
vary with the input and with the shell. -/
theorem uniform_residual_prefix (rh : RiemannHypothesis)
    {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε)
    (lo hi : ℕ → ℝ) (cut : ℕ → ℕ)
    (hLo : Tendsto (fun N => lo N / workScale N) atTop (𝓝 a))
    (hHi : Tendsto (fun N => hi N / workScale N) atTop (𝓝 a))
    (hCut : Tendsto (fun N => AuxiliaryUniformDensity.Y cut N / H N) atTop (𝓝 b)) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℝ, 0 < X → lo N ≤ Real.log X → Real.log X ≤ hi N →
      Real.exp (-(a / (3 * b) + ε) * H N) ≤ SmoothRatios.Ψ (2 ^ cut N) X / X ∧
        SmoothRatios.Ψ (2 ^ cut N) X / X ≤ Real.exp (-(a / (3 * b) - ε) * H N) := by
  let δ := min (a / b / 2) ε
  let c := a / b - δ
  let C := a / b + ε
  let η := min (c / 6) (ε / 2)
  have hRatio := div_pos ha hb
  have hδ : 0 < δ := lt_min (half_pos hRatio) hε
  have hδLo : δ ≤ a / b / 2 := min_le_left _ _
  have hδε : δ ≤ ε := min_le_right _ _
  have hc : 0 < c := by dsimp [c]; linarith only [hRatio, hδLo]
  have hC : 0 < C := add_pos hRatio hε
  have hη : 0 < η := lt_min (by positivity) (half_pos hε)
  have hηc : η < c / 3 :=
    (min_le_left _ _).trans_lt (by linarith only [hc])
  have hηε : η ≤ ε / 2 := min_le_right _ _
  obtain ⟨U, upper⟩ := prefix_upper_from_index rh hc hC hη hηc
  have hLim : Tendsto
      (fun N => (lo N / workScale N) / (AuxiliaryUniformDensity.Y cut N / H N))
      atTop (𝓝 (a / b)) := hLo.div hCut hb.ne'
  have hFirst : ∀ᶠ N : ℕ in atTop, c < (lo N / workScale N) /
      (AuxiliaryUniformDensity.Y cut N / H N) :=
    hLim.eventually (lt_mem_nhds (sub_lt_self _ hδ))
  have hCutLow := hCut.eventually (lt_mem_nhds (half_lt_self hb))
  filter_upwards [upper, hFirst, hCutLow, geometry, timeTop.eventually_gt_atTop 0,
    AuxiliaryUniformDensity.axes a b ε U ha hb hε lo hi cut hLo hHi hCut,
    AuxiliaryUniformDensity.density rh a b ε ha hb hε lo hi cut hLo hHi hCut]
    with N hUpper hFirst hCutLow hGeo hH axes lower
  intro X hX hXLo hXHi
  refine ⟨by simpa only [neg_mul] using lower X hX hXLo hXHi, ?_⟩
  obtain ⟨hBits, hU, hCap, hFit, hFourth, hXEq⟩ := axes X hX hXLo hXHi
  let Y := AuxiliaryUniformDensity.Y cut N
  let u := AuxiliaryUniformDensity.index cut N X
  have hR : 0 < rootScale N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hGeo.1) _
  have hY : 0 < Y :=
    (mul_pos (half_pos hb) hH).trans ((lt_div_iff₀ hH).mp hCutLow)
  have hId : (lo N / workScale N) / (Y / H N) = (lo N / Y) / rootScale N := by
    change (lo N / (rootScale N * H N)) / (Y / H N) = _
    field_simp [hR.ne', hH.ne', hY.ne']
  change c < (lo N / workScale N) / (Y / H N) at hFirst
  rw [hId] at hFirst
  have hIndex : c * rootScale N ≤ u :=
    ((lt_div_iff₀ hR).mp hFirst).le.trans (div_le_div_of_nonneg_right hXLo hY.le)
  have hbnd := hUpper u (cut N) hU hIndex hCap hBits hFit hFourth
  change SmoothRatios.Ψ (2 ^ cut N) (Real.exp (u * Y)) / Real.exp (u * Y) ≤ _ at hbnd
  rw [← hXEq] at hbnd
  apply hbnd.trans (Real.exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonneg_right _ hH.le
  dsimp only [c]
  have id : a / (3 * b) = a / b / 3 := by ring
  rw [id]
  linarith only [hδε, hηε, hε]

/-- Apply Brown's signed pair energy after conditioning. The off-diagonal
bounds are on the same original coefficient law. The explicit factor
p.prob A pays for conditioning on additional acceptance. -/
theorem accepted_progression_energy {I Ω : Type*} [DecidableEq I]
    (p : Law Ω) (accept : Ω → Prop) (points : Finset I) (near : I → Finset I)
    (density : I → ℝ) (test proxy : I → Ω → ℝ) (A B E C τ : ℝ)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hτ : 0 ≤ τ)
    (hDensity : ∀ i ∈ points, 0 ≤ density i ∧ density i ≤ C)
    (hDiag : ∀ i ∈ points,
      p.mean (fun ω => (test i ω - proxy i ω) * (test i ω - proxy i ω)) ≤ A * density i)
    (hNear : ∀ i ∈ points, ∀ j ∈ points, i ≠ j → j ∈ near i →
      p.mean (fun ω => (test i ω - proxy i ω) * (test j ω - proxy j ω))
        ≤ B * (density i * density j) + τ)
    (hFar : ∀ i ∈ points, ∀ j ∈ points, i ≠ j → j ∉ near i →
      p.mean (fun ω => (test i ω - proxy i ω) * (test j ω - proxy j ω))
        ≤ E * (density i * density j)) :
    p.prob accept * (conditioned p accept).mean (fun ω =>
      (StrongConcentration.total points test ω - StrongConcentration.total points proxy ω)^2) ≤
      A * (∑ i ∈ points, density i) + (B * C^2 + τ) * StrongConcentration.thinCount points near +
        E * (∑ i ∈ points, density i)^2 := by
  have h := StrongConcentration.pairEnergy p points near density
    (fun i ω => test i ω - proxy i ω) A B E C τ hB hE hτ hDensity hDiag hNear hFar
  apply (AcceptedCountTransfer.square_restriction p accept (fun ω =>
    StrongConcentration.total points test ω - StrongConcentration.total points proxy ω)).trans
  simpa only [StrongConcentration.total, Finset.sum_sub_distrib] using h

/-- Sum the uniform per-shell density bound against the corrected shell
weights. A count of occupied shells appears explicitly in the result. -/
theorem capped_shell_sum_upper {S : Type*} (shells : Finset S) (count : S → ℝ)
    (X H α a₀ a₁ c : ℝ) (load logSize : S → ℝ) (error : ℝ)
    (hX : 0 ≤ X) (hH : 0 ≤ H) (h₀ : 0 < a₀) (h₁ : a₀ < a₁)
    (hShell : ∀ s ∈ shells, load s ≤ c ∧ logSize s ≤ α ∧ logSize s ≤ a₁ * load s)
    (hCount : ∀ s ∈ shells, count s ≤ X *
      Real.exp (-((α - logSize s) / (3 * a₀) + load s / 3 - error) * H)) :
    ∑ s ∈ shells, count s ≤ (shells.card : ℝ) * X *
      Real.exp (-(max (α / (3 * a₁)) ((α - (a₁ - a₀) * c) / (3 * a₀)) - error) * H) := by
  let rate := max (α / (3 * a₁)) ((α - (a₁ - a₀) * c) / (3 * a₀))
  calc
    _ ≤ ∑ _s ∈ shells, X * Real.exp (-(rate - error) * H) := by
      apply Finset.sum_le_sum
      intro s hs
      obtain ⟨hLoad, hSize, hRel⟩ := hShell s hs
      have hLoss := Link23BezoutGaussianGlue.shell_loss_ge_cap h₀ h₁ hLoad hSize hRel
      refine (hCount s hs).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hX)
      exact mul_le_mul_of_nonneg_right (neg_le_neg (sub_le_sub_right hLoss error)) hH
    _ = _ := by simp only [rate, Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Split an integer at the smooth cutoff. The exponent vectors use
complementary prime sets, so the split is unique, including repeated
shell primes. -/
theorem split_smooth_shell (n y : ℕ) (hn : n ≠ 0) :
    ∃! pair : ℕ × ℕ, pair.1 * pair.2 = n ∧ pair.1 ≠ 0 ∧ pair.2 ≠ 0 ∧
      pair.1.factorization = n.factorization.filter (· ≤ y) ∧
      pair.2.factorization = n.factorization.filter (fun p => y < p) := by
  let low := n.factorization.filter (· ≤ y)
  let high := n.factorization.filter (fun p => y < p)
  have hLow : low ≤ n.factorization := by
    intro p
    simp only [low, Finsupp.filter_apply]
    split <;> omega
  have hHigh : high ≤ n.factorization := by
    intro p
    simp only [high, Finsupp.filter_apply]
    split <;> omega
  let u := low.prod (· ^ ·)
  let v := high.prod (· ^ ·)
  have huDiv : u ∣ n := Nat.prod_pow_dvd_of_le_factorization hLow
  have hvDiv : v ∣ n := Nat.prod_pow_dvd_of_le_factorization hHigh
  have hu : u ≠ 0 := fun h => hn (by simpa [h] using huDiv)
  have hv : v ≠ 0 := fun h => hn (by simpa [h] using hvDiv)
  have hFu : u.factorization = low := Nat.factorization_prod_pow_eq_self_of_le_factorization hLow
  have hFv : v.factorization = high := Nat.factorization_prod_pow_eq_self_of_le_factorization hHigh
  have hMult : (u * v).factorization = n.factorization := by
    rw [Nat.factorization_mul hu hv, hFu, hFv]
    ext p
    simp only [low, high, Finsupp.add_apply, Finsupp.filter_apply]
    by_cases h : p ≤ y
    · simp [h, not_lt_of_ge h]
    · simp [h, Nat.lt_of_not_ge h]
  have hEq : u * v = n := calc
    u * v = (u * v).factorization.prod (· ^ ·) :=
      (Nat.prod_factorization_pow_eq_self (mul_ne_zero hu hv)).symm
    _ = n.factorization.prod (· ^ ·) := congrArg (fun f => f.prod (· ^ ·)) hMult
    _ = n := Nat.prod_factorization_pow_eq_self hn
  refine ⟨(u, v), ⟨hEq, hu, hv, hFu, hFv⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨_, hU, hV, hLow', hHigh'⟩
  apply Prod.ext
  · change u' = u
    exact (Nat.prod_factorization_pow_eq_self hU).symm.trans
      (congrArg (fun f : ℕ →₀ ℕ => f.prod (· ^ ·)) hLow')
  · change v' = v
    exact (Nat.prod_factorization_pow_eq_self hV).symm.trans
      (congrArg (fun f : ℕ →₀ ℕ => f.prod (· ^ ·)) hHigh')

/-- Positive smooth integers with at most cap factors in the upper
prime shell, counted with multiplicity. -/
noncomputable def cappedSmooth (X lo hi cap : ℕ) : Finset ℕ :=
  (Nat.smoothNumbersUpTo X (hi + 1)).filter fun n =>
    (n.factorization.filter (fun p => lo < p)).sum (fun _ k => k) ≤ cap

/-- Possible positive products of the primes in the upper shell. -/
noncomputable def shellProducts (X lo hi cap : ℕ) : Finset ℕ :=
  (Nat.smoothNumbersUpTo X (hi + 1)).filter fun m =>
    (∀ p ∈ m.primeFactors, lo < p) ∧ m.factorization.sum (fun _ k => k) ≤ cap

private theorem shell_filter_mul {lo u v : ℕ} (hU : u ∈ Nat.smoothNumbers (lo + 1))
    (hV : v ≠ 0) (hShell : ∀ p ∈ v.primeFactors, lo < p) :
    ((v * u).factorization.filter (fun p => lo < p)) = v.factorization := by
  have hu := Nat.ne_zero_of_mem_smoothNumbers hU
  rw [Nat.factorization_mul hV hu]
  ext p
  rw [Finsupp.filter_apply, Finsupp.add_apply]
  by_cases h : lo < p
  · have zero : u.factorization p = 0 := by
      by_contra hNZ
      have hp : p ∈ u.primeFactors := by
        rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
      obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
      exact (not_le_of_gt h) (Nat.lt_succ_iff.mp ((Nat.mem_smoothNumbers'.mp hU) p prime dvd))
    simp only [h, ite_true, zero, add_zero]
  · have zero : v.factorization p = 0 := by
      by_contra hNZ
      have hp : p ∈ v.primeFactors := by
        rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact h (hShell _ hp)
    simp only [h, ite_false, zero]

/-- Exact population identity for Proposition 4.1(a). Summing ordinary
smooth prefixes over the shell products counts every admissible integer
once, with no squarefree restriction on the capped count. -/
theorem capped_count_decomposition (X lo hi cap : ℕ) (hCut : lo ≤ hi) :
    (cappedSmooth X lo hi cap).card =
      ∑ m ∈ shellProducts X lo hi cap, (Nat.smoothNumbersUpTo (X / m) (lo + 1)).card := by
  classical
  let pairs := (shellProducts X lo hi cap).sigma (fun m => Nat.smoothNumbersUpTo (X / m) (lo + 1))
  let mult (v : Sigma (fun _ : ℕ => ℕ)) := v.1 * v.2
  have hImage : pairs.image mult = cappedSmooth X lo hi cap := by
    ext n
    constructor
    · intro hn
      obtain ⟨⟨v, u⟩, hx, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hv, hu⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hvPrefix, hvShell, hvCap⟩ := Finset.mem_filter.mp hv
      obtain ⟨_, hvSmooth⟩ := Nat.mem_smoothNumbersUpTo.mp hvPrefix
      obtain ⟨huBound, huSmooth⟩ := Nat.mem_smoothNumbersUpTo.mp hu
      have hvPos := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hvSmooth)
      have hle : v * u ≤ X := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hvPos).mp huBound
      have hSmooth : v * u ∈ Nat.smoothNumbers (hi + 1) := by
        apply Nat.mem_smoothNumbers'.mpr
        intro p hp hd
        rcases hp.dvd_mul.mp hd with hdv | hdu
        · exact (Nat.mem_smoothNumbers'.mp hvSmooth) p hp hdv
        · exact ((Nat.mem_smoothNumbers'.mp huSmooth) p hp hdu).trans_le (Nat.succ_le_succ hCut)
      refine Finset.mem_filter.mpr ⟨Nat.mem_smoothNumbersUpTo.mpr ⟨hle, hSmooth⟩, ?_⟩
      change ((v * u).factorization.filter (fun p => lo < p)).sum (fun _ k => k) ≤ cap
      rw [shell_filter_mul huSmooth hvPos.ne' hvShell]
      exact hvCap
    · intro hn
      obtain ⟨hPrefix, capOK⟩ := Finset.mem_filter.mp hn
      obtain ⟨bound, smooth⟩ := Nat.mem_smoothNumbersUpTo.mp hPrefix
      have hnz := Nat.ne_zero_of_mem_smoothNumbers smooth
      obtain ⟨⟨u, v⟩, ⟨eq, hu, hv, hFu, hFv⟩, _⟩ := split_smooth_shell n lo hnz
      have huSmooth : u ∈ Nat.smoothNumbers (lo + 1) := by
        apply Nat.mem_smoothNumbers'.mpr
        intro p hp hd
        have nz := (hp.factorization_pos_of_dvd hu hd).ne'
        change u.factorization = _ at hFu
        rw [hFu, Finsupp.filter_apply] at nz
        by_contra wrong
        have cut : ¬p ≤ lo := fun h => wrong (Nat.lt_succ_of_le h)
        simp [cut] at nz
      have vDvd : v ∣ n := ⟨u, eq.symm.trans (mul_comm _ _)⟩
      have hvSmooth : v ∈ Nat.smoothNumbers (hi + 1) := Nat.mem_smoothNumbers_of_dvd smooth vDvd
      have vBound : v ≤ X := (Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) vDvd).trans bound
      have uBound : u ≤ X / v := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hv)).mpr (eq.trans_le bound)
      have hShell : ∀ p ∈ v.primeFactors, lo < p := by
        intro p hp
        have hp' : p ∈ v.factorization.support := by simpa only [Nat.support_factorization] using hp
        have nz := Finsupp.mem_support_iff.mp hp'
        change v.factorization = _ at hFv
        rw [hFv, Finsupp.filter_apply] at nz
        by_contra wrong
        simp [wrong] at nz
      have hVC : v.factorization.sum (fun _ k => k) ≤ cap := by
        change v.factorization = _ at hFv
        rw [hFv]
        exact capOK
      refine Finset.mem_image.mpr ⟨⟨v, u⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Nat.mem_smoothNumbersUpTo.mpr ⟨vBound, hvSmooth⟩, hShell, hVC⟩
      · exact Nat.mem_smoothNumbersUpTo.mpr ⟨uBound, huSmooth⟩
      · exact (mul_comm _ _).trans eq
  have inj : Set.InjOn mult pairs := by
    rintro ⟨v, u⟩ hx ⟨v', u'⟩ hy he
    obtain ⟨hv, hu⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hv', hu'⟩ := Finset.mem_sigma.mp hy
    obtain ⟨vPrefix, hVShell, _⟩ := Finset.mem_filter.mp hv
    obtain ⟨vPrefix', hVShell', _⟩ := Finset.mem_filter.mp hv'
    have hnV := Nat.ne_zero_of_mem_smoothNumbers (Nat.mem_smoothNumbersUpTo.mp vPrefix).2
    have hnV' := Nat.ne_zero_of_mem_smoothNumbers (Nat.mem_smoothNumbersUpTo.mp vPrefix').2
    have hFu := shell_filter_mul (Nat.mem_smoothNumbersUpTo.mp hu).2 hnV hVShell
    have hFu' := shell_filter_mul (Nat.mem_smoothNumbersUpTo.mp hu').2 hnV' hVShell'
    change v * u = v' * u' at he
    rw [he] at hFu
    have hSame : v.factorization = v'.factorization := hFu.symm.trans hFu'
    have same : v = v' :=
      (Nat.prod_factorization_pow_eq_self hnV).symm.trans
        ((congrArg (fun f : ℕ →₀ ℕ => f.prod (· ^ ·)) hSame).trans
          (Nat.prod_factorization_pow_eq_self hnV'))
    subst v'
    have sameU := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hnV) he
    subst u'
    rfl
  rw [← hImage, Finset.card_image_of_injOn inj]
  exact Finset.card_sigma _ _

/-- A bounded log-scale shell has bounded total reciprocal prime weight.
This uses Brown's unconditional log-weighted prime harmonic estimate. -/
theorem prime_shell_harmonic_upper (lo hi : ℕ) (hLo : 1 < lo) (hHi : 0 < hi) :
    (∑ p ∈ (hi + 1).primesBelow.filter (fun p => lo < p), (p : ℝ)⁻¹) ≤
      (Real.log hi + Real.log 4) / Real.log lo := by
  have hLoR : 1 < (lo : ℝ) := by exact_mod_cast hLo
  have hLog := Real.log_pos hLoR
  apply (le_div_iff₀ hLog).2
  rw [Finset.sum_mul]
  apply le_trans _ (PrimeHarmonic.upper hi hHi)
  unfold PrimeHarmonic.H
  calc
    _ ≤ ∑ p ∈ (hi + 1).primesBelow.filter (fun p => lo < p), Real.log p / (p : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hlp := (Finset.mem_filter.mp hp).2
      have hpp : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      rw [inv_eq_one_div, div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (zero_lt_one.trans hLoR) (by exact_mod_cast hlp.le)) hpp.le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
      intro p hp _
      have h := Nat.prime_of_mem_primesBelow hp
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.one_lt.le)) (Nat.cast_nonneg p))

/-- Evaluate the finite Euler product at one positive argument z.
The same z works for every shell multiplicity. -/
theorem shell_generating_exponential {P : Type*} [Fintype P] [DecidableEq P]
    (w : P → ℝ) (j : ℕ) {z : ℝ} (hz : 0 < z) (hw : ∀ p, 0 ≤ w p)
    (hSmall : ∀ p, z * w p ≤ 1 / 2) :
    (∑ e ∈ (Finset.univ : Finset (P → Fin (j + 1))).filter
      (fun e => (∑ p, (e p : ℕ)) = j), ∏ p, w p ^ (e p : ℕ)) ≤
      Real.exp (2 * z * (∑ p, w p)) / z ^ j := by
  have hInterior (p : P) : z * w p < 1 := (hSmall p).trans_lt (by norm_num)
  have hBound := Link23BezoutGaussianGlue.shell_generating_upper w j hz hw hInterior
  have bound (p : P) : (1 - z * w p)⁻¹ ≤ Real.exp (2 * (z * w p)) := by
    have hu0 := mul_nonneg hz.le (hw p)
    have hPos := sub_pos.mpr (hInterior p)
    have tilt : (1 - z * w p)⁻¹ - 1 ≤ 2 * (z * w p) := by
      rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hPos]
      nlinarith only [mul_nonneg hu0 (sub_nonneg.mpr (hSmall p))]
    apply (Real.log_le_log_iff (inv_pos.mpr hPos) (Real.exp_pos _)).mp
    rw [Real.log_exp]
    exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hPos)).trans tilt
  have hProd : (∏ p, (1 - z * w p)⁻¹) ≤ Real.exp (2 * z * (∑ p, w p)) := by
    calc
      _ ≤ ∏ p, Real.exp (2 * (z * w p)) := Finset.prod_le_prod₀
        (fun p _ => (inv_pos.mpr (sub_pos.mpr (hInterior p))).le) (fun p _ => bound p)
      _ = _ := by simp only [← Real.exp_sum, mul_assoc, ← Finset.mul_sum]
  exact (le_div_iff₀ (pow_pos hz _)).2 (by rw [mul_comm]; exact hBound.trans hProd)

/-- The Euler-product bound applies to reciprocal weights of actual
integers of the given shell multiplicity. Each integer maps injectively
to its prime exponent tuple. -/
theorem integer_shell_reciprocal_upper (P integers : Finset ℕ) (j : ℕ)
    {z : ℝ} (hz : 0 < z) (hSmall : ∀ p ∈ P, z * (p : ℝ)⁻¹ ≤ 1 / 2)
    (hNZ : ∀ n ∈ integers, n ≠ 0) (hSupp : ∀ n ∈ integers, n.primeFactors ⊆ P)
    (hDegree : ∀ n ∈ integers, n.factorization.sum (fun _ e => e) = j) :
    (∑ n ∈ integers, (n : ℝ)⁻¹) ≤
      Real.exp (2 * z * (∑ p ∈ P, (p : ℝ)⁻¹)) / z ^ j := by
  classical
  let weight (p : P) := (p.val : ℝ)⁻¹
  let code (n : ℕ) (p : P) : Fin (j + 1) :=
    ⟨n.factorization p.val % (j + 1), Nat.mod_lt _ (Nat.succ_pos j)⟩
  let sector := (Finset.univ : Finset (P → Fin (j + 1))).filter
    (fun e => (∑ p, (e p : ℕ)) = j)
  have deg (n : ℕ) (hn : n ∈ integers) : ∑ p ∈ P, n.factorization p = j := by
    have support : n.factorization.support ⊆ P := by simpa only [Nat.support_factorization] using hSupp n hn
    exact ((n.factorization.sum_of_support_subset support (fun _ e => e) (by simp)).symm.trans (hDegree n hn))
  have val (n : ℕ) (hn : n ∈ integers) (p : P) :
      (code n p : ℕ) = n.factorization p.val := by
    apply Nat.mod_eq_of_lt
    have le : n.factorization p.val ≤ ∑ x ∈ P, n.factorization x :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) p.property
    rw [deg n hn] at le
    exact Nat.lt_succ_of_le le
  have code_mem (n : ℕ) (hn : n ∈ integers) : code n ∈ sector := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp_rw [val n hn]
    exact (Finset.sum_coe_sort P n.factorization).trans (deg n hn)
  have hInj : Set.InjOn code integers := by
    intro n hn m hm he
    apply Nat.eq_of_factorization_eq (hNZ n hn) (hNZ m hm)
    intro p
    by_cases hp : p ∈ P
    · have eq := congrArg (fun f : P → Fin (j + 1) => (f ⟨p, hp⟩ : ℕ)) he
      simpa only [val n hn, val m hm] using eq
    · have zero (a : ℕ) (ha : a ∈ integers) : a.factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        rw [Nat.support_factorization]
        exact fun hs => hp (hSupp a ha hs)
      rw [zero n hn, zero m hm]
  have product (n : ℕ) (hn : n ∈ integers) : ∏ p : P, weight p ^ (code n p : ℕ) = (n : ℝ)⁻¹ := by
    have hSupp' : n.factorization.support ⊆ P := by
      simpa only [Nat.support_factorization] using hSupp n hn
    have fac : ∏ p ∈ P, p ^ n.factorization p = n :=
      ((n.factorization.prod_of_support_subset hSupp' (· ^ ·) (by simp)).symm.trans
        (Nat.prod_factorization_pow_eq_self (hNZ n hn)))
    have castFac : ∏ p ∈ P, (p : ℝ) ^ n.factorization p = (n : ℝ) := by exact_mod_cast fac
    simp_rw [weight, val n hn, inv_pow]
    rw [Finset.prod_inv_distrib]
    congr 1
    exact (Finset.prod_coe_sort P (fun p : ℕ => (p : ℝ) ^ n.factorization p)).trans castFac
  have hSub : integers.image code ⊆ sector := by
    intro e he
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
    exact code_mem n hn
  calc
    _ = ∑ n ∈ integers, ∏ p : P, weight p ^ (code n p : ℕ) :=
      Finset.sum_congr rfl (fun n hn => (product n hn).symm)
    _ = ∑ e ∈ integers.image code, ∏ p : P, weight p ^ (e p : ℕ) :=
      (Finset.sum_image (f := fun e : P → Fin (j + 1) =>
        ∏ p : P, weight p ^ (e p : ℕ)) (g := code) hInj).symm
    _ ≤ ∑ e ∈ sector, ∏ p : P, weight p ^ (e p : ℕ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (by
        intro e _ _
        exact Finset.prod_nonneg (fun p _ => pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p.val)) _))
    _ ≤ _ := by
      have h := shell_generating_exponential weight j hz
        (fun p => inv_nonneg.mpr (Nat.cast_nonneg p.val)) (fun p => hSmall p.val p.property)
      have sumWeight : (∑ p : P, weight p) = ∑ p ∈ P, (p : ℝ)⁻¹ :=
        Finset.sum_coe_sort P (fun p : ℕ => (p : ℝ)⁻¹)
      rwa [sumWeight] at h

/-- Prime reciprocal mass in a doubling interval. Brown's prime-prefix
error is absorbed into the main term before passing to reciprocal weights. -/
theorem doubling_band_reciprocal_lower (rh : RiemannHypothesis)
    (grh : CharacterAbel.GRH) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ m : ℕ, M ≤ m →
      1 / (4 * Real.log ((2 * m : ℕ) : ℝ)) ≤
        ∑ p ∈ (PrivateSplitSupply.allPrimes (2 * m)).filter (m < ·), (p : ℝ)⁻¹ := by
  obtain ⟨C, hC, prefixBound⟩ := NativePrimeCharacterBound.primeSums rh grh
  have limit : Tendsto (fun x : ℕ => (x : ℝ) ^ (2 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨L, hL⟩ := eventually_atTop.mp (limit.eventually_ge_atTop (8 * C))
  refine ⟨max L 2, le_max_right _ _, ?_⟩
  have error (x : ℕ) (h : max L 2 ≤ x) :
      C * NativePrimeCharacterBound.tauBound x ≤ (x : ℝ) / 8 := by
    have xp : 0 < (x : ℝ) := by
      have : 2 ≤ x := (le_max_right _ _).trans h
      exact_mod_cast (by omega : 0 < x)
    have e := mul_le_mul_of_nonneg_right (hL x ((le_max_left _ _).trans h))
      (Real.rpow_nonneg xp.le (3 / 5 : ℝ))
    rw [← Real.rpow_add xp] at e
    norm_num at e
    unfold NativePrimeCharacterBound.tauBound
    linarith only [e, show 8 * C * (x : ℝ) ^ (3 / 5 : ℝ) =
       8 * (C * (x : ℝ) ^ (3 / 5 : ℝ)) by ring]
  intro m hm
  have m₂ := (le_max_right L 2).trans hm
  have dit : m ≤ 2 * m := by omega
  have low := (abs_le.mp (prefixBound (2 * m) (m₂.trans dit)).1).1
  have high := (abs_le.mp (prefixBound m m₂).1).2
  have eLow := error (2 * m) (hm.trans dit)
  have eHigh := error m hm
  let Q := PrivateSplitSupply.allPrimes (2 * m)
  have split := Finset.sum_filter_add_sum_filter_not Q (m < ·) (fun p => Real.log p)
  have below : Q.filter (fun p => ¬m < p) = PrivateSplitSupply.allPrimes m := by
    ext p
    simp only [Q, PrivateSplitSupply.allPrimes, Finset.mem_filter, Finset.mem_Icc, not_lt]
    constructor
    · rintro ⟨⟨⟨hOne, _⟩, prime⟩, hb⟩
      exact ⟨⟨hOne, hb⟩, prime⟩
    · rintro ⟨⟨hOne, hb⟩, prime⟩
      exact ⟨⟨⟨hOne, hb.trans dit⟩, prime⟩, hb⟩
  rw [below] at split
  have bandLog : (m : ℝ) / 2 ≤ ∑ p ∈ Q.filter (m < ·), Real.log p := by
    change _ + PrivateSplitSupply.logMass (PrivateSplitSupply.allPrimes m) =
      PrivateSplitSupply.logMass (PrivateSplitSupply.allPrimes (2*m)) at split
    push_cast at low eLow
    linarith only [split, low, high, eLow, eHigh, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  let Y := ((2 * m : ℕ) : ℝ)
  have Y1 : 1 < Y := by
    change (1 : ℝ) < ((2 * m : ℕ) : ℝ)
    exact_mod_cast (by omega : 1 < 2 * m)
  have yp := zero_lt_one.trans Y1
  have logP := Real.log_pos Y1
  have upper : (∑ p ∈ Q.filter (m < ·), Real.log p) ≤
      Y * Real.log Y * (∑ p ∈ Q.filter (m < ·), (p : ℝ)⁻¹) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hQ, hmp⟩ := Finset.mem_filter.mp hp
    have hpy : (p : ℝ) ≤ Y := by
      have t := (Finset.mem_Icc.mp (Finset.mem_filter.mp hQ).1).2
      change (p : ℝ) ≤ ((2 * m : ℕ) : ℝ)
      exact_mod_cast t
    have pp : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have plog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    rw [← div_eq_mul_inv, le_div_iff₀ pp]
    exact (mul_le_mul (Real.log_le_log pp hpy) hpy pp.le logP.le).trans_eq (mul_comm _ _)
  have hY : Y = 2 * (m : ℝ) := by simp [Y]
  have scaled := (bandLog.trans upper : (m : ℝ) / 2 ≤ _)
  have mp : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hDen : 0 < Y * Real.log Y := mul_pos yp logP
  have final : (m : ℝ) / 2 / (Y * Real.log Y) ≤
      ∑ p ∈ Q.filter (m < ·), (p : ℝ)⁻¹ := by
    apply (div_le_iff₀ hDen).2
    simpa only [mul_comm (Y * Real.log Y)] using scaled
  have hEq : (m : ℝ) / 2 / (Y * Real.log Y) = 1 / (4 * Real.log Y) := by
    field_simp [yp.ne', logP.ne']
    linarith only [hY]
  rwa [hEq] at final

/-- A prime band of fixed logarithmic width has a nonvanishing reciprocal
mass. Sum the lower bounds over disjoint doubling intervals. -/
theorem dyadic_shell_reciprocal_lower (rh : RiemannHypothesis)
    (grh : CharacterAbel.GRH) :
    ∃ M : ℕ, ∀ l u : ℕ, l < u → M ≤ 2 ^ l →
      ((u - l : ℕ) : ℝ) / (4 * (u : ℝ) * Real.log 2) ≤
        ∑ p ∈ (PrivateSplitSupply.allPrimes (2 ^ u)).filter (2 ^ l < ·), (p : ℝ)⁻¹ := by
  obtain ⟨M, _, bandFloor⟩ := doubling_band_reciprocal_lower rh grh
  refine ⟨M, ?_⟩
  intro l u hlu hM
  let band (i : ℕ) := (PrivateSplitSupply.allPrimes (2 ^ (i + 1))).filter (2 ^ i < ·)
  let slots := Finset.Ico l u
  have hpowers {i j : ℕ} (h : i ≤ j) : (2 : ℕ)^i ≤ 2^j :=
    Nat.pow_le_pow_right (by decide) h
  have ends {i p : ℕ} (h : p ∈ band i) : 2 ^ i < p ∧ p ≤ 2 ^ (i + 1) := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp h
    exact ⟨h₂, (Finset.mem_Icc.mp (Finset.mem_filter.mp h₁).1).2⟩
  have hSub : slots.biUnion band ⊆
      (PrivateSplitSupply.allPrimes (2 ^ u)).filter (2 ^ l < ·) := by
    intro p hp
    obtain ⟨i, hi, hb⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
    obtain ⟨hQ, _⟩ := Finset.mem_filter.mp hb
    obtain ⟨bounds, prime⟩ := Finset.mem_filter.mp hQ
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp bounds).1, (ends hb).2.trans (hpowers (Nat.succ_le_of_lt hhi))⟩, prime⟩,
      (hpowers hlo).trans_lt (ends hb).1⟩
  have disjoint : (slots : Set ℕ).PairwiseDisjoint band := by
    intro i _ j _ hne
    change Disjoint (band i) (band j)
    rw [Finset.disjoint_left]
    intro p hi hj
    rcases lt_or_gt_of_ne hne with h | h
    · exact (not_lt_of_ge (ends hi).2) ((ends hj).1 |> lt_of_le_of_lt (hpowers (Nat.succ_le_of_lt h)))
    · exact (not_lt_of_ge (ends hj).2) ((ends hi).1 |> lt_of_le_of_lt (hpowers (Nat.succ_le_of_lt h)))
  have hpU : 0 < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have per (i : ℕ) (hi : i ∈ slots) :
      1 / (4 * (u : ℝ) * Real.log 2) ≤ ∑ p ∈ band i, (p : ℝ)⁻¹ := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
    have b := bandFloor (2 ^ i) (hM.trans (hpowers hlo))
    rw [← pow_succ'] at b
    change 1 / (4 * Real.log ((2 ^ (i + 1) : ℕ) : ℝ)) ≤ ∑ p ∈ band i, (p : ℝ)⁻¹ at b
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at b
    have il : ((i + 1 : ℕ) : ℝ) ≤ u := by exact_mod_cast Nat.succ_le_of_lt hhi
    refine (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_).trans b
    have logTwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right il logTwo]
  calc
    _ = ∑ _i ∈ slots, 1 / (4 * (u : ℝ) * Real.log 2) := by
      simp [slots, Nat.card_Ico, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ ∑ i ∈ slots, ∑ p ∈ band i, (p : ℝ)⁻¹ := Finset.sum_le_sum per
    _ = ∑ p ∈ slots.biUnion band, (p : ℝ)⁻¹ := (Finset.sum_biUnion disjoint).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub
      (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))

/-- If the largest prime weight is small compared with the band's total,
squarefree products retain at least half of the ordered shell weight. -/
theorem squarefree_shell_retention {P : Type*} [Fintype P] [DecidableEq P]
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) {cap : ℝ} (hCap : ∀ p, w p ≤ cap)
    (n : ℕ) (hSmall : ((n + 2).choose 2 : ℝ) * cap ≤ (∑ p, w p) / 2) :
    (∑ p, w p) ^ (n + 2) / 2 ≤ ((n + 2).factorial : ℝ) *
      ∑ s ∈ (Finset.univ : Finset P).powersetCard (n + 2), ∏ p ∈ s, w p := by
  let A := ∑ p, w p
  have hA : 0 ≤ A := Finset.sum_nonneg fun p _ => hw p
  have hSq : (∑ p, w p ^ 2) ≤ cap * A := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p _ => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hCap p) (hw p))
  have chooseNonneg := Nat.cast_nonneg (α := ℝ) ((n + 2).choose 2)
  have hLoss := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hSq (pow_nonneg hA n)) chooseNonneg
  have hHalf := mul_le_mul_of_nonneg_right hSmall (mul_nonneg hA (pow_nonneg hA n))
  have eq : ((n + 2).choose 2 : ℝ) * (cap * A * A ^ n) =
      (((n + 2).choose 2 : ℝ) * cap) * (A * A ^ n) := by ring
  rw [eq] at hLoss
  have low := Link23BezoutGaussianGlue.shell_squarefree_mass_lower w hw n
  change A ^ (n + 2) / 2 ≤ _
  apply le_trans _ low
  rw [pow_add, pow_two]
  have hId : A / 2 * (A * A ^ n) = A ^ n * (A * A) / 2 := by ring
  rw [hId] at hHalf
  linarith only [hLoss, hHalf]

end Link23AsymptoticClosure

#print axioms Link23AsymptoticClosure.prefix_upper_from_index
#print axioms Link23AsymptoticClosure.accepted_progression_energy
#print axioms Link23AsymptoticClosure.capped_shell_sum_upper
#print axioms Link23AsymptoticClosure.uniform_residual_prefix
#print axioms Link23AsymptoticClosure.split_smooth_shell
#print axioms Link23AsymptoticClosure.capped_count_decomposition
#print axioms Link23AsymptoticClosure.prime_shell_harmonic_upper
#print axioms Link23AsymptoticClosure.shell_generating_exponential
#print axioms Link23AsymptoticClosure.integer_shell_reciprocal_upper
#print axioms Link23AsymptoticClosure.doubling_band_reciprocal_lower
#print axioms Link23AsymptoticClosure.dyadic_shell_reciprocal_lower
#print axioms Link23AsymptoticClosure.squarefree_shell_retention
