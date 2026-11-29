import CountStatement
import Step2.Hypotheses

/-! Estimate (6) on real cells and the Step 2 interface on natural cells. -/
noncomputable section
open Filter Set
open scoped Topology Classical

namespace Six

/-- Integer points in the real cell (X, 2X], for X ≥ 0. -/
def realCell (X : ℝ) : Finset ℕ := Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊

/-- The finite half-Hasse count in H01. The outer p + p bound is redundant for p prime. -/
def orderWindow (y : ℝ) (p : ℕ) : Finset ℕ :=
  (Finset.Ioo (p + 2) (p + p)).filter fun h : ℕ =>
    (h : ℝ) < p + Real.sqrt p / 2 ∧ h % 4 = 2 ∧ Step2.Hyp.IsSmooth y h

/-- Proposition in §8.1. One fixed set of primes works for all cells and all errors. -/
def EstimateSix (l : ℚ) : Prop :=
  ∃ S : Set ℕ, (∀ p ∈ S, Nat.Prime p) ∧
    (∃ C : ℝ, ∀ X : ℝ, 2 ≤ X →
      (((realCell X).filter (· ∈ S)).card : ℝ) ≤ C * X ^ (5 / 6 : ℝ)) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop, ∀ p ∈ realCell X, p.Prime → p ∉ S →
      Real.sqrt p * Real.exp (-(1 / (2 * (l : ℝ)) + η) * scale X) ≤
        ((orderWindow (Real.exp ((l : ℝ) * scale X)) p).card : ℝ)

@[simp] private theorem realCell_natCast (X : ℕ) :
    realCell (X : ℝ) = Finset.Ioc X (2 * X) := by
  unfold realCell
  rw [show (2 : ℝ) * X = ((2 * X : ℕ) : ℝ) by norm_num]
  simp only [Nat.floor_natCast]

/-- A distinct odd-prime product counted in Appendix A satisfies both arithmetic
conditions in the original order window. The leading factor 2 also needs y ≥ 2. -/
theorem productOrders_subset_orderWindow {X lam ε Y : ℝ} {p : ℕ}
    (h2 : 2 ≤ Y) (hY : y X lam ≤ Y) :
    productOrders X lam (1 / 2) ε p ⊆ orderWindow Y p := by
  intro h hh
  obtain ⟨hm, hlt, P, _, heq, hP⟩ := Finset.mem_filter.mp hh
  apply Finset.mem_filter.mpr
  refine ⟨by simpa [two_mul] using hm, ?_, ?_, ?_⟩
  · rwa [Real.sqrt_eq_rpow]
  · have aux (s : Finset ℕ) (hs : ∀ q ∈ s, Odd q) : Odd (∏ q ∈ s, q) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert q s hqs ih =>
        rw [Finset.prod_insert hqs]
        exact (hs q (Finset.mem_insert_self ..)).mul (ih fun r hr => hs r (Finset.mem_insert_of_mem hr))
    have ho := aux P fun q hq => (hP q hq).2.1
    obtain ⟨m, hm⟩ := ho
    omega
  · intro q hq
    have hn : ∏ r ∈ P, r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr => (hP r hr).1.ne_zero
    rw [heq, Nat.primeFactors_mul (by decide) hn, Nat.Prime.primeFactors Nat.prime_two,
      Nat.primeFactors_prod (fun r hr => (hP r hr).1)] at hq
    rcases Finset.mem_union.mp hq with hq | hq
    · simpa [Finset.mem_singleton.mp hq] using h2
    · exact (hP q hq).2.2.2.trans hY

private def dyad (p : ℕ) : ℕ := 2 ^ p.log2

private theorem dyad_bounds {p : ℕ} (hp : p ≠ 0) :
    dyad p ≤ p ∧ p < 2 * dyad p := by
  obtain ⟨ha, hb⟩ := (Nat.log2_eq_iff hp).mp (rfl : p.log2 = p.log2)
  exact ⟨ha, by simpa [dyad, pow_succ, mul_comm] using hb⟩

/-- A moving query cell meets at most two cells of the fixed dyadic partition. -/
private theorem dyad_cell {X : ℝ} (hX : 2 ≤ X) {p : ℕ} (hp : p ∈ realCell X) :
    (dyad p = dyad ⌊X⌋₊ ∨ dyad p = 2 * dyad ⌊X⌋₊) ∧
    (dyad p : ℝ) ∈ Icc (X / 2) (2 * X) ∧ (p : ℝ) ∈ Icc (dyad p : ℝ) (2 * dyad p) := by
  have hx : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  have hl := (Finset.mem_Ioc.mp hp).1
  have hu := (Finset.mem_Ioc.mp hp).2
  change ⌊X⌋₊ < p at hl
  change p ≤ ⌊2 * X⌋₊ at hu
  have hp0 : p ≠ 0 := by omega
  have hd := dyad_bounds hp0
  have hD := dyad_bounds (show ⌊X⌋₊ ≠ 0 by omega)
  have hxlt : X < p := (Nat.floor_lt (by linarith : 0 ≤ X)).mp hl
  have hple : (p : ℝ) ≤ 2 * X := (Nat.le_floor_iff (by linarith)).mp hu
  have hde : (dyad p : ℝ) ≤ p := by exact_mod_cast hd.1
  have hdl : (p : ℝ) < 2 * dyad p := by exact_mod_cast hd.2
  refine ⟨?_, ⟨by linarith, by linarith⟩, hde, hdl.le⟩
  have hpbelow : p < 2 ^ (⌊X⌋₊.log2 + 2) := by
    have := Nat.lt_floor_add_one X
    have h1 : ⌊X⌋₊ + 1 ≤ 2 * dyad ⌊X⌋₊ := hD.2
    have h1r : (⌊X⌋₊ : ℝ) + 1 ≤ 2 * dyad ⌊X⌋₊ := by exact_mod_cast h1
    rw [pow_succ, pow_succ]
    change p < dyad ⌊X⌋₊ * 2 * 2
    exact_mod_cast (show (p : ℝ) < dyad ⌊X⌋₊ * 2 * 2 by linarith)
  have ha : ⌊X⌋₊.log2 ≤ p.log2 := (Nat.le_log2 hp0).mpr (hD.1.trans hl.le)
  have hb := (Nat.log2_lt hp0).mpr hpbelow
  rcases (show p.log2 = ⌊X⌋₊.log2 ∨ p.log2 = ⌊X⌋₊.log2 + 1 by omega) with h | h
  · exact Or.inl (by simp [dyad, h])
  · exact Or.inr (by simp [dyad, h, pow_succ, mul_comm])

/-- Discard any early exceptional family larger than the desired cell bound.
Appendix A ensures this operation is the identity at all sufficiently large scales. -/
private def trimmed (B : ℝ → Finset ℕ) (D : ℝ) : Finset ℕ :=
  if ((B D).card : ℝ) ≤ D ^ (5 / 6 : ℝ) then B D else ∅

private def primeExceptions (B : ℝ → Finset ℕ) : Set ℕ :=
  {p | p.Prime ∧ p ∈ trimmed B (dyad p : ℝ)}

private theorem exceptionCount (B : ℝ → Finset ℕ) (X : ℝ) (hX : 2 ≤ X) :
    (((realCell X).filter (· ∈ primeExceptions B)).card : ℝ) ≤
      (2 * (2 : ℝ) ^ (5 / 6 : ℝ)) * X ^ (5 / 6 : ℝ) := by
  let D : ℝ := dyad ⌊X⌋₊
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hD : D ≤ X := by
    have h : 2 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
    exact (Nat.cast_le.mpr (dyad_bounds (show ⌊X⌋₊ ≠ 0 by omega)).1).trans (Nat.floor_le (by linarith))
  have hsub : (realCell X).filter (· ∈ primeExceptions B) ⊆ trimmed B D ∪ trimmed B (2 * D) := by
    intro p hp
    obtain ⟨hm, _, he⟩ := Finset.mem_filter.mp hp
    rcases (dyad_cell hX hm).1 with h | h
    · exact Finset.mem_union_left _ (by simpa [h, D] using he)
    · exact Finset.mem_union_right _ (by simpa [h, D] using he)
  have hc (d : ℝ) (hd : 0 ≤ d) : ((trimmed B d).card : ℝ) ≤ d ^ (5 / 6 : ℝ) := by
    unfold trimmed
    split <;> simp_all [Real.rpow_nonneg]
  calc
    _ ≤ ((trimmed B D).card : ℝ) + ((trimmed B (2 * D)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
    _ ≤ (2 * X) ^ (5 / 6 : ℝ) + (2 * X) ^ (5 / 6 : ℝ) := by
      gcongr
      · exact (hc D hD0).trans (Real.rpow_le_rpow hD0 (by linarith) (by norm_num))
      · exact (hc (2 * D) (by positivity)).trans (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith)]; ring

private theorem scale_atTop : Tendsto scale atTop atTop := by
  exact Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))

private theorem scale_mono {x z : ℝ} (hx : Real.exp 1 ≤ x) (hxz : x ≤ z) : scale x ≤ scale z := by
  have xpos := (Real.exp_pos _).trans_le hx
  have hlog : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos _) hx
  have hlog' : Real.log x ≤ Real.log z := Real.log_le_log xpos hxz
  unfold scale
  gcongr
  · exact Real.log_nonneg (by linarith : 1 ≤ Real.log x)
  · linarith

private theorem scale_ratio (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x => scale (c * x) / scale x) atTop (𝓝 1) := by
  have L := Real.tendsto_log_atTop
  have LL := L.comp L
  have ev := L.eventually_gt_atTop 1
  have logRatio : Tendsto (fun x => Real.log (c * x) / Real.log x) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := Real.log c)).div_atTop L
    have h' := h.add_const 1
    have hlim : Tendsto (fun x => Real.log c / Real.log x + 1) atTop (𝓝 1) := by simpa using h'
    apply hlim.congr'
    filter_upwards [ev, eventually_gt_atTop (0 : ℝ)] with x hx hx0
    rw [Real.log_mul hc.ne' hx0.ne']
    field_simp [show Real.log x ≠ 0 by linarith]
  have LLratio : Tendsto (fun x => Real.log (Real.log (c * x)) / Real.log (Real.log x)) atTop (𝓝 1) := by
    have h := (logRatio.log (by norm_num)).div_atTop LL
    have h' := h.add_const 1
    have hlim : Tendsto (fun x => Real.log (Real.log (c * x) / Real.log x) / Real.log (Real.log x) + 1) atTop (𝓝 1) := by simpa using h'
    apply hlim.congr'
    filter_upwards [ev, (L.comp (tendsto_id.const_mul_atTop hc)).eventually_gt_atTop 0] with x hx hcx
    dsimp at *
    rw [Real.log_div (by linarith) (by linarith)]
    field_simp [(Real.log_pos hx).ne']
    ring
  have hlim := (logRatio.mul LLratio).sqrt
  have hlim' : Tendsto (fun x => √(Real.log (c * x) / Real.log x * (Real.log (Real.log (c * x)) / Real.log (Real.log x)))) atTop (𝓝 1) := by simpa using hlim
  apply hlim'.congr'
  filter_upwards [ev] with x hx
  unfold scale
  rw [div_mul_div_comm, Real.sqrt_div']
  exact mul_nonneg (by linarith) (Real.log_nonneg hx.le)

private theorem uniformScale {P : ℝ → Prop} (hP : ∀ᶠ r in 𝓝 (1 : ℝ), P r) :
    ∀ᶠ X : ℝ in atTop, ∀ D ∈ Icc (X / 2) (2 * X), P (scale D / scale X) := by
  obtain ⟨u, v, huv, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hP
  have hu := (scale_ratio (1 / 2) (by norm_num)).eventually_const_lt huv.1
  have hv := (scale_ratio 2 (by norm_num)).eventually_lt_const huv.2
  filter_upwards [hu, hv, eventually_ge_atTop (2 * Real.exp 1)] with X h₁ h₂ hX
  intro D hD
  have hx : Real.exp 1 ≤ X / 2 := by linarith
  have hm := scale_mono hx hD.1
  have hn := scale_mono (hx.trans hD.1) hD.2
  have ht : 0 ≤ scale X := Real.sqrt_nonneg _
  apply hs
  constructor
  · exact (show u < scale (X / 2) / scale X by simpa [div_eq_mul_inv, mul_comm] using h₁).trans_le
      (div_le_div_of_nonneg_right hm ht)
  · exact (div_le_div_of_nonneg_right hn ht).trans_lt h₂

/-- Reparametrizing the compact interval preserves the cutoff and costs at most η / 2 in the exponent. -/
private theorem scaleConditions (l η : ℝ) (hl : 0 < l) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ D ∈ Icc (X / 2) (2 * X),
      let r := scale D / scale X
      (0 < r ∧ l / r ∈ Icc (l / 2) (2 * l) ∧ (1 / (2 * (l / r)) + η / 4) * r ≤ 1 / (2 * l) + η / 2) := by
  apply uniformScale (P := fun r => 0 < r ∧ l / r ∈ Icc (l / 2) (2 * l) ∧
    (1 / (2 * (l / r)) + η / 4) * r ≤ 1 / (2 * l) + η / 2)
  have hr : ContinuousAt (fun r : ℝ => l / r) 1 := by fun_prop (disch := norm_num)
  have he : ContinuousAt (fun r : ℝ => (1 / (2 * (l / r)) + η / 4) * r) 1 := by
    fun_prop (disch := positivity)
  have h₁ := hr.tendsto.eventually_const_lt (show l / 2 < l / (1:ℝ) by simpa using half_lt_self hl)
  have h₂ := hr.tendsto.eventually_lt_const (show l / (1:ℝ) < 2 * l by simpa using (by linarith : l < 2 * l))
  have h₃ := he.tendsto.eventually_lt_const (show (1 / (2 * (l / (1:ℝ))) + η / 4) * 1 < 1 / (2 * l) + η / 2 by simp; linarith)
  filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num), h₁, h₂, h₃] with r hh h1 h2 h3
  exact ⟨hh, ⟨h1.le, h2.le⟩, h3.le⟩

/-- The transfer from Appendix A includes choosing one exceptional set for overlapping
cells and adjusting the smoothness parameter at neighboring scales. -/
theorem estimateSix_of_appendixCount (H : AppendixCount) (l : ℚ) (hl : 0 < l) :
    EstimateSix l := by
  let l' := (l : ℝ)
  have hl' : 0 < l' := by dsimp [l']; exact_mod_cast hl
  obtain ⟨B, hB⟩ := H (1 / 2) (by norm_num) (by norm_num) (l' / 2) (2 * l')
    (by positivity) (by linarith)
  refine ⟨primeExceptions B, fun p hp => hp.1, ⟨_, exceptionCount B⟩, ?_⟩
  intro η hη
  have hc : ∀ᶠ D : ℝ in atTop, ((B D).card : ℝ) ≤ D ^ (5 / 6 : ℝ) := by
    filter_upwards [hB (1 / 3) (by norm_num)] with D h
    convert h.1 using 2
    norm_num
  have hb := (hB (η / 4) (by positivity)).and hc
  obtain ⟨Dmin, hmin⟩ := eventually_atTop.mp hb
  have hlarge := (scale_atTop.const_mul_atTop (show 0 < η / 2 by positivity)).eventually_ge_atTop (Real.log 2)
  have hcut := (scale_atTop.const_mul_atTop hl').eventually_ge_atTop (Real.log 2)
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (2 * Dmin),
    scaleConditions l' η hl' hη, hlarge, hcut, scale_atTop.eventually_gt_atTop 0] with X hX hminX hcond hslack hcutX hscale
  intro p hp hprime hgood
  let D : ℝ := dyad p
  obtain ⟨_, hD, hpD⟩ := dyad_cell hX hp
  have hminD : Dmin ≤ D := by linarith [hD.1]
  obtain ⟨⟨_, hcnt⟩, hcard⟩ := hmin D hminD
  have hnot : p ∉ B D := by
    intro hmem
    apply hgood
    refine ⟨hprime, ?_⟩
    change p ∈ trimmed B D
    rw [trimmed, ite_eq_left hcard]
    exact hmem
  let r := scale D / scale X
  -- At scale D this parameter gives exactly the cutoff requested at scale X.
  let lam := l' / r
  obtain ⟨hr, hlam, hcoeff⟩ := hcond D hD
  have hcount := (hcnt lam hlam).2 p hpD hnot
  have hscaleD : r * scale X = scale D := div_mul_cancel₀ _ hscale.ne'
  have hy : y D lam = Real.exp (l' * scale X) := by
    unfold y
    rw [← hscaleD, ← mul_assoc, show lam * r = l' from div_mul_cancel₀ _ hr.ne']
  have hY : 2 ≤ Real.exp (l' * scale X) := (Real.log_le_iff_le_exp (by norm_num)).mp hcutX
  have hsub := productOrders_subset_orderWindow (ε := η / 4) (p := p) hY hy.le
  have hsqrt : Real.sqrt p ≤ 2 * Real.sqrt D := by
    have := Real.sqrt_le_sqrt hpD.2
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) D] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by norm_num : Real.sqrt 2 ≤ 2) (Real.sqrt_nonneg D))
  have hmove : 2 * Real.exp (-(1 / (2 * l') + η) * scale X) ≤
      Real.exp (-(1 / (2 * lam) + η / 4) * scale D) := by
    have hexp : 2 ≤ Real.exp ((η / 2) * scale X) :=
      (Real.log_le_iff_le_exp (by norm_num)).mp hslack
    calc
      _ ≤ Real.exp ((η / 2) * scale X) * Real.exp (-(1 / (2 * l') + η) * scale X) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp, ← hscaleD]
        have hc' : (1 / (2 * lam) + η / 4) * r ≤ 1 / (2 * l') + η / 2 := hcoeff
        nlinarith [mul_le_mul_of_nonneg_right hc' hscale.le]
  calc
    _ ≤ (2 * Real.sqrt D) * Real.exp (-(1 / (2 * l') + η) * scale X) :=
      mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos _).le
    _ = Real.sqrt D * (2 * Real.exp (-(1 / (2 * l') + η) * scale X)) := by ring
    _ ≤ Real.sqrt D * Real.exp (-(1 / (2 * lam) + η / 4) * scale D) :=
      mul_le_mul_of_nonneg_left hmove (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow]
      exact hcount.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))

/-- Restrict the real cell statement to natural cell starts and the actual r09 scalar. -/
theorem theoremSix_to_H01 (H : EstimateSix Ledger.scalar) :
    Step2.Hyp.SmoothOrders (Ledger.scalar : ℝ) := by
  rcases H with ⟨S, _, ⟨C, hC⟩, hgood⟩
  refine ⟨S, ⟨C, ?_⟩, ?_⟩
  · intro X hX
    simpa using hC X (by exact_mod_cast hX)
  · intro η hη
    have ev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (hgood η hη)
    filter_upwards [ev] with X hX
    intro p hp hpprime hpS
    have h := hX p (by simpa only [realCell_natCast] using hp) hpprime hpS
    exact h

end Six
