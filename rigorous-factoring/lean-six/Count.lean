import Centre
import Multiplicity
import CountStatement
import ScaleCosts
import Asymp

noncomputable section
open Set Filter MeasureTheory
open scoped Classical ENNReal
namespace Six

set_option maxHeartbeats 1000000 in
/-- The prime band and support of ψ put each contributing product in the open
order window. Its weight, including the kernel, is O((C a/w)^k/(X δ)). -/
theorem singleTupleBound (φ : Phi) (ψ : Psi) {lo hi θ : ℝ}
    (hlo : 0 < lo) (hrange : lo ≤ hi) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ lam ∈ Icc lo hi, 0 < a X lam ∧ 0 < w X lam ∧ 0 < k X lam ∧
      ∀ n : ℕ, (n : ℝ) ∈ Icc X (2 * X) → ∀ x ∈ Ico (n : ℝ) (n + 1),
        let wt := tupleWeight φ ψ X lam θ (Real.log (x / 2))
        ∀ f, wt f ≠ 0 → wt f ≤ K / (X * δ X θ * (w X lam / (C * a X lam)) ^ k X lam) ∧
          Function.Injective f ∧ 2 * (∏ i, (f i : ℕ)) ∈ productOrders X lam θ ε n := by
  obtain ⟨Mφ, hMφ, hφM⟩ := φ.bdd
  obtain ⟨Mψ, hMψ, hψM⟩ := ψ.bdd
  refine ⟨2 * Mψ, 2 * Mφ, by positivity, by positivity, ?_⟩
  intro ε hε
  obtain ⟨K, hK, hbasic⟩ := paramBasic hlo hrange
  have hhi : 0 < hi := hlo.trans_le hrange
  have hD : Tendsto d atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hsqrt : ∀ᶠ X : ℝ in atTop, 4 * K * Real.log 2 < Real.sqrt (Real.log X) :=
    eventually_logX (Real.tendsto_sqrt_atTop.eventually_gt_atTop _)
  have hθpow : ∀ᶠ X : ℝ in atTop, 128 ≤ X ^ θ := (tendsto_rpow_atTop hθ0).eventually_ge_atTop _
  filter_upwards [hbasic, hD.eventually_ge_atTop (max 2 (6 / ε)),
    scale_le (ε / (4 * hi)) (by positivity), hsqrt, hθpow] with X hb hdD hsc hsq hXθ lam hlam
  obtain ⟨hX3, hd1, hk1, hkK, hL1, hL2, ha0, hscale⟩ := hb lam hlam
  have hX0 : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hl : 0 < lam := hlo.trans_le hlam.1
  have hd2 : 2 ≤ d X := (le_max_left _ _).trans hdD
  have hdε : 6 / ε ≤ d X := (le_max_right _ _).trans hdD
  have hdpos : 0 < d X := by linarith
  have hkpos : (0:ℝ) < k X lam := by exact_mod_cast hk1
  have hsqpos : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos.mpr hlogX
  have ha : 0 < a X lam := lt_of_lt_of_le (by positivity) ha0
  have hw : 0 < w X lam := div_pos ha hdpos
  have haw : a X lam = d X * w X lam := by unfold w; field_simp
  have hy : Real.log (y X lam) = lam * scale X := by unfold y; rw [Real.log_exp]
  have hypos : 0 < Real.log (y X lam) := by rw [hy]; positivity
  have hLpos : 0 < L X := by linarith
  have hka : (k X lam : ℝ) * a X lam = L X := by unfold a; field_simp
  have hceil1 : (1 + 2 / d X) * L X / Real.log (y X lam) ≤ k X lam := Nat.le_ceil _
  have hceil2 : (k X lam : ℝ) < (1 + 2 / d X) * L X / Real.log (y X lam) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  -- upper end of the prime band
  have hup : a X lam + w X lam ≤ Real.log (y X lam) := by
    have h1 := (div_le_iff₀ hypos).mp hceil1
    have h2 : (1 + 1 / d X) * L X ≤ (1 + 2 / d X) * L X := by
      apply mul_le_mul_of_nonneg_right _ hLpos.le
      gcongr; norm_num
    have h3 : (a X lam + w X lam) * k X lam = (1 + 1 / d X) * L X := by
      rw [← hka]; unfold w; field_simp
    nlinarith
  -- lower end of the prime band
  have hlow : (1 - ε) * Real.log (y X lam) < a X lam - w X lam := by
    have hpos : 0 < a X lam - w X lam := by
      have : w X lam ≤ a X lam / 2 := by
        rw [haw]; nlinarith
      linarith
    rcases le_or_gt (1 - ε) 0 with hr | hr
    · nlinarith
    have h1 := (lt_div_iff₀ hypos).mp (show (k X lam : ℝ) - 1 < (1 + 2 / d X) * L X /
      Real.log (y X lam) by linarith)
    have hyL : Real.log (y X lam) ≤ ε / 2 * L X := by
      rw [hy]
      calc lam * scale X ≤ hi * scale X := mul_le_mul_of_nonneg_right hlam.2 hscale.le
        _ ≤ hi * (ε / (4 * hi) * Real.log X) := mul_le_mul_of_nonneg_left hsc hhi.le
        _ = ε / 4 * Real.log X := by field_simp
        _ ≤ ε / 2 * L X := by nlinarith
    obtain ⟨u, hu⟩ : ∃ u, u = 1 / d X := ⟨_, rfl⟩
    have hu6 : u ≤ ε / 6 := by
      rw [hu, div_le_iff₀ hdpos]; rw [div_le_iff₀ hε] at hdε; linarith
    have hu0 : 0 < u := by rw [hu]; positivity
    have h2d : 2 / d X = 2 * u := by rw [hu]; ring
    have hwu : w X lam = a X lam * u := by rw [hu]; unfold w; ring
    rw [h2d] at h1
    have hkl : (k X lam : ℝ) * Real.log (y X lam) < (1 + 2 * u + ε / 2) * L X := by
      have e : ((k X lam : ℝ) - 1) * Real.log (y X lam) =
          (k X lam : ℝ) * Real.log (y X lam) - Real.log (y X lam) := by ring
      have e2 : (1 + 2 * u + ε / 2) * L X = (1 + 2 * u) * L X + ε / 2 * L X := by ring
      linarith
    have hfin : (1 - ε) * ((k X lam : ℝ) * Real.log (y X lam)) < (k X lam : ℝ) * (a X lam - w X lam) := by
      have e1 : (k X lam : ℝ) * (a X lam - w X lam) = (1 - u) * L X := by
        rw [hwu, ← hka]; ring
      rw [e1]
      calc (1 - ε) * ((k X lam : ℝ) * Real.log (y X lam)) < (1 - ε) * ((1 + 2 * u + ε / 2) * L X) :=
            mul_lt_mul_of_pos_left hkl hr
        _ ≤ (1 - u) * L X := by
            rw [← mul_assoc]
            apply mul_le_mul_of_nonneg_right _ hLpos.le
            have : (1 - ε) * (1 + 2 * u + ε / 2) = 1 - ε / 2 + 2 * u - 2 * ε * u - ε ^ 2 / 2 := by ring
            rw [this]
            linarith [mul_nonneg hε.le hu0.le, sq_nonneg ε]
    have hfin' : (k X lam : ℝ) * ((1 - ε) * Real.log (y X lam)) < (k X lam : ℝ) * (a X lam - w X lam) :=
      calc (k X lam : ℝ) * ((1 - ε) * Real.log (y X lam))
          = (1 - ε) * ((k X lam : ℝ) * Real.log (y X lam)) := by ring
        _ < _ := hfin
    exact lt_of_mul_lt_mul_left hfin' hkpos.le
  have hp2 : Real.log 2 < a X lam - w X lam := by
    have h1 : w X lam ≤ a X lam / 2 := by
      rw [haw]; nlinarith only [hd2, hw]
    have h2 : Real.log 2 < Real.sqrt (Real.log X) / (2 * K) / 2 := by
      rw [div_div, lt_div_iff₀ (by positivity)]; linarith only [hsq]
    linarith only [h1, h2, ha0]
  have hδ : 0 < δ X θ := by unfold δ; positivity
  have hδ1 : δ X θ ≤ 1 / 64 := by
    unfold δ
    have : X ^ (θ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    linarith
  have hXδ : X * δ X θ = X ^ θ / 64 := by
    unfold δ
    rw [← mul_div_assoc, mul_comm X, ← Real.rpow_add_one hX0.ne']
    ring_nf
  refine ⟨ha, hw, Nat.lt_of_lt_of_le Nat.zero_lt_one hk1, ?_⟩
  intro n hn x hx
  dsimp only
  intro f hf
  have hx0 : X ≤ x := hn.1.trans hx.1
  have hxpos : 0 < x := by linarith
  unfold tupleWeight at hf ⊢
  split_ifs at hf ⊢ with hinj
  swap
  · exact absurd rfl hf
  have hprime (i : Fin (k X lam)) : ((f i : ℕ)).Prime := (Finset.mem_filter.mp (f i).2).2
  have hbpne (i : Fin (k X lam)) : bp φ X lam (f i : ℕ) ≠ 0 := by
    intro h0
    apply hf
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0]
    simp
  have hψne : ψ.f ((∑ i, Real.log ((f i : ℕ) : ℝ) - Real.log (x / 2)) / δ X θ) ≠ 0 := by
    intro h0; apply hf; rw [h0]; simp
  have hband (i : Fin (k X lam)) := bp_band φ hw (hbpne i)
  obtain ⟨hs1, hs2⟩ := ψ.mem_of_ne hψne
  rw [lt_div_iff₀ hδ] at hs1
  rw [div_lt_iff₀ hδ] at hs2
  have hprodexp : (∏ i, ((f i : ℕ) : ℝ)) = Real.exp (∑ i, Real.log ((f i : ℕ) : ℝ)) := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.exp_log]
    exact_mod_cast (hprime i).pos
  have hz : Real.exp (Real.log (x / 2)) = x / 2 := Real.exp_log (by positivity)
  have hPlow : x / 2 * Real.exp (δ X θ) < ∏ i, ((f i : ℕ) : ℝ) := by
    rw [hprodexp, ← hz, ← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    linarith
  have hPup : ∏ i, ((f i : ℕ) : ℝ) < x / 2 * Real.exp (2 * δ X θ) := by
    rw [hprodexp, ← hz, ← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    linarith
  have hexp1 : 1 + δ X θ ≤ Real.exp (δ X θ) := by linarith [Real.add_one_le_exp (δ X θ)]
  have hexp2 : Real.exp (2 * δ X θ) ≤ 1 + 4 * δ X θ := by
    have h := Real.exp_bound_div_one_sub_of_interval (show 0 ≤ 2 * δ X θ by positivity)
      (by linarith only [hδ1])
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith only [hδ1])]
    nlinarith only [hδ, hδ1]
  have hPpos : 0 < ∏ i, ((f i : ℕ) : ℝ) := by rw [hprodexp]; exact Real.exp_pos _
  have hlowR : (n : ℝ) + 2 < 2 * ∏ i, ((f i : ℕ) : ℝ) := by
    have h1 : x * (1 + δ X θ) ≤ x * Real.exp (δ X θ) := mul_le_mul_of_nonneg_left hexp1 hxpos.le
    have h2 : X * δ X θ ≤ x * δ X θ := mul_le_mul_of_nonneg_right hx0 hδ.le
    linarith only [hPlow, h1, h2, hXδ, hXθ, hx.1]
  have hupR : 2 * ∏ i, ((f i : ℕ) : ℝ) < n + 1 + 3 * X ^ θ / 16 := by
    have h1 : x * Real.exp (2 * δ X θ) ≤ x * (1 + 4 * δ X θ) :=
      mul_le_mul_of_nonneg_left hexp2 hxpos.le
    have h2 : x * δ X θ ≤ (2 * X + 1) * δ X θ :=
      mul_le_mul_of_nonneg_right (by linarith [hx.2, hn.2]) hδ.le
    have h3 : (2 * X + 1) * δ X θ ≤ 3 * (X * δ X θ) := by nlinarith only [hδ, hX3]
    linarith only [hPup, h1, h2, h3, hXδ, hx.2]
  have hnθ : X ^ θ ≤ (n : ℝ) ^ θ := Real.rpow_le_rpow hX0.le hn.1 hθ0.le
  have hcast : ((2 * ∏ i, (f i : ℕ) : ℕ) : ℝ) = 2 * ∏ i, ((f i : ℕ) : ℝ) := by push_cast; ring
  have hfi : Function.Injective (fun i => (f i : ℕ)) := Subtype.val_injective.comp hinj
  refine ⟨?_, hinj, ?_⟩
  · -- weight
    have hprodbp : ∏ i, bp φ X lam (f i : ℕ) ≤
        ((d X + 1) * Mφ) ^ k X lam / ∏ i, ((f i : ℕ) : ℝ) := by
      calc ∏ i, bp φ X lam (f i : ℕ) ≤ ∏ i, ((d X + 1) * Mφ / ((f i : ℕ) : ℝ)) :=
            Finset.prod_le_prod₀ (fun i _ => bp_nonneg φ hw.le _)
              (fun i _ => bp_le φ hφM hw hdpos (hprime i).pos)
        _ = _ := by rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin]
    have hinvP : 1 / ∏ i, ((f i : ℕ) : ℝ) ≤ 2 / X := by
      rw [div_le_div_iff₀ hPpos hX0]
      have : x / 2 ≤ x / 2 * Real.exp (δ X θ) := le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp hδ.le)
      linarith only [hPlow, this, hx0]
    have hratio : w X lam / (2 * Mφ * a X lam) = 1 / (2 * Mφ * d X) := by
      rw [haw]; field_simp
    rw [hratio, one_div_pow, mul_one_div, div_div_eq_mul_div]
    have hcd : ((d X + 1) * Mφ) ^ k X lam ≤ (2 * Mφ * d X) ^ k X lam := by
      apply pow_le_pow_left₀ (by positivity)
      have := mul_le_mul_of_nonneg_left hd1 hMφ.le
      linarith only [this]
    have hψ := hψM ((∑ i, Real.log ((f i : ℕ) : ℝ) - Real.log (x / 2)) / δ X θ)
    calc (∏ i, bp φ X lam (f i : ℕ)) / δ X θ *
          ψ.f ((∑ i, Real.log ((f i : ℕ) : ℝ) - Real.log (x / 2)) / δ X θ)
        ≤ (((d X + 1) * Mφ) ^ k X lam / ∏ i, ((f i : ℕ) : ℝ)) / δ X θ * Mψ := by
          gcongr
          exact ψ.nonneg _
    _ ≤ ((2 * Mφ * d X) ^ k X lam * (2 / X)) / δ X θ * Mψ := by
          gcongr
          rw [div_eq_mul_one_div]
          gcongr
    _ = 2 * Mψ * (2 * Mφ * d X) ^ k X lam / (X * δ X θ) := by field_simp
  · -- membership in the order window
    unfold productOrders
    rw [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have h := hlowR; rw [← hcast] at h; exact_mod_cast h
    · have h : 2 * ∏ i, ((f i : ℕ) : ℝ) < 2 * (n : ℝ) := by
        have e1 : 3 * X ^ θ / 16 ≤ 3 * (X * δ X θ) * 4 := by rw [hXδ]; linarith only []
        have e2 := mul_le_mul_of_nonneg_left hδ1 hX0.le
        have e3 : 1 + 3 * (X * δ X θ) * 4 < X := by linarith only [e2, hX3]
        linarith only [hupR, e1, e3, hn.1]
      rw [← hcast] at h; exact_mod_cast h
    · rw [hcast]; linarith only [hupR, hnθ, hXθ]
    · refine ⟨Finset.univ.image (fun i => (f i : ℕ)), ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.prod_image (fun i _ j _ hij => hfi hij)]
      · intro p hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        have hpr := hprime i
        have hpos : (0:ℝ) < ((f i : ℕ) : ℝ) := by exact_mod_cast hpr.pos
        have hl1 := (hband i).1
        have hl2 := (hband i).2
        have hne2 : (f i : ℕ) ≠ 2 := by
          intro h2
          rw [h2] at hl1
          push_cast at hl1
          linarith only [hl1, hp2]
        refine ⟨hpr, hpr.odd_of_ne_two hne2, ?_, ?_⟩
        · rw [y, ← Real.exp_mul, ← Real.exp_log hpos]
          apply Real.exp_lt_exp.mpr
          rw [hy] at hlow
          linarith only [hlow, hl1]
        · rw [← Real.log_le_log_iff hpos (by unfold y; positivity)]
          linarith only [hl2, hup]

/-- Transfer one good real centre to distinct integers in the required open window. -/
theorem countAtGoodCentre (φ : Phi) (ψ : Psi) {lo hi θ c : ℝ}
    (hlo : 0 < lo) (hrange : lo ≤ hi) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc : 0 < c) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ lam ∈ Icc lo hi, ∀ n : ℕ, (n : ℝ) ∈ Icc X (2 * X) →
        ∀ x ∈ Ico (n : ℝ) (n + 1), x ∉ badReal φ ψ X lam θ c →
          rawCount X lam θ A C ≤ ((productOrders X lam θ ε n).card : ℝ) := by
  obtain ⟨K, C, hK, hC, hweight⟩ := singleTupleBound φ ψ hlo hrange hθ0 hθ1
  refine ⟨c / K, C, div_pos hc hK, hC, ?_⟩
  intro ε hε
  filter_upwards [hweight ε hε, eventually_gt_atTop (0 : ℝ)] with X h Xpos lam hlam
  obtain ⟨ha, hw, hk, hb⟩ := h lam hlam
  intro n hn x hx hgood
  let wt := tupleWeight φ ψ X lam θ (Real.log (x / 2))
  let gain := (w X lam / (C * a X lam)) ^ k X lam
  have hgain : 0 < gain := by dsimp [gain]; positivity
  have hδ : 0 < δ X θ := by unfold δ; positivity
  have hfac : 0 < ((k X lam).factorial : ℝ) := by positivity
  have hsqrt : 0 < Real.sqrt (k X lam) := Real.sqrt_pos_of_pos (by exact_mod_cast hk)
  have hsum := primeProductWeight_le (primes X lam) (fun _ hp => (Finset.mem_filter.mp hp).2)
    (k X lam) (productOrders X lam θ ε n) wt (div_nonneg hK.le (by positivity : 0 ≤ X * δ X θ * gain))
    (fun f hf => (hb n hn x hx f hf).1) (fun f hf => (hb n hn x hx f hf).2)
  have hfloor : threshold c X lam ≤ discreteDensity φ ψ X lam θ (Real.log (x / 2)) := by
    apply le_of_not_gt
    intro hsmall
    exact hgood ⟨⟨hn.1.trans hx.1, by linarith [hx.2, hn.2]⟩, hsmall⟩
  have htotal := hfloor.trans hsum
  change c / (w X lam * Real.sqrt (k X lam)) ≤
    K / (X * δ X θ * gain) * (k X lam).factorial * (productOrders X lam θ ε n).card at htotal
  change c / K * (X * δ X θ / (w X lam * Real.sqrt (k X lam) * (k X lam).factorial)) * gain ≤ _
  field_simp at htotal ⊢
  linarith only [htotal]

private def representative (X lo hi : ℝ) (j : ℕ) : ℝ :=
  if h : ∃ lam ∈ Icc lo hi, k X lam = j then h.choose else lo

private theorem representative_mem {X lo hi : ℝ} (hr : lo ≤ hi) (j : ℕ) :
    representative X lo hi j ∈ Icc lo hi := by
  unfold representative
  split_ifs with h
  · exact h.choose_spec.1
  · exact left_mem_Icc.mpr hr

private theorem representative_size {X lo hi lam : ℝ} (hlam : lam ∈ Icc lo hi) :
    k X (representative X lo hi (k X lam)) = k X lam := by
  have h : ∃ t ∈ Icc lo hi, k X t = k X lam := ⟨lam, hlam, rfl⟩
  simpa only [representative, dite_eq_left h] using h.choose_spec.2

private theorem badReal_eq {φ : Phi} {ψ : Psi} {X lam lam' θ c : ℝ}
    (h : k X lam = k X lam') : badReal φ ψ X lam θ c = badReal φ ψ X lam' θ c := by
  unfold badReal discreteDensity tupleWeight bp primes threshold w a
  generalize k X lam = m at h ⊢
  rw [h]

private def badUnits (φ : Phi) (ψ : Psi) (X lam θ c : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter fun n =>
    Ico (n : ℝ) (n + 1) ⊆ badReal φ ψ X lam θ c

private theorem badUnits_bound {φ : Phi} {ψ : Psi} {X lam θ c T : ℝ} (hT : 0 ≤ T)
    (h : volume (badReal φ ψ X lam θ c) ≤ ENNReal.ofReal T) :
    ((badUnits φ ψ X lam θ c).card : ℝ) ≤ T := by
  have bound := (badIntegerCount (badUnits φ ψ X lam θ c)
    (fun _ hn => (Finset.mem_filter.mp hn).2)).trans h
  simpa [hT] using ENNReal.toReal_mono ENNReal.ofReal_ne_top bound

/-- Real-to-integer conversion and union over k. The same exceptional finite
set works for all λ and all error tolerances, including at endpoints. -/
theorem appendixCount_of_realExceptions (φ : Phi) (ψ : Psi)
    (realEx : ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
      RealExceptions φ ψ lo hi θ) : AppendixCount := by
  intro θ hθ0 hθ1 lo hi hlo hrange
  obtain ⟨c, hc, hvol⟩ := realEx θ hθ0 hθ1 lo hi hlo hrange
  obtain ⟨A, C, hA, hC, counts⟩ := countAtGoodCentre φ ψ hlo hrange hθ0 hθ1 hc
  obtain ⟨_, _, params⟩ := factorialAndScale hlo hrange hθ0 hθ1 hA hC
  let B (X : ℝ) := (Finset.range (k X lo + 1)).biUnion fun j =>
    badUnits φ ψ X (representative X lo hi j) θ c
  refine ⟨B, ?_⟩
  intro ε hε
  have he : 0 < ε / 2 := half_pos hε
  filter_upwards [hvol _ he, params _ he, params _ hε, counts _ hε, eventually_ge_atTop (1 : ℝ)]
    with X hB hkhalf hk hcount hX
  have hpos : 0 < X := by linarith
  constructor
  · calc
      ((B X).card : ℝ) ≤
          ∑ j ∈ Finset.range (k X lo + 1),
            ((badUnits φ ψ X (representative X lo hi j) θ c).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range (k X lo + 1), X ^ (1 - θ + ε / 2) :=
        Finset.sum_le_sum fun j _ => badUnits_bound (by positivity) (hB _ (representative_mem hrange j))
      _ = ((k X lo + 1 : ℕ) : ℝ) * X ^ (1 - θ + ε / 2) := by simp
      _ ≤ X ^ (ε / 2) * X ^ (1 - θ + ε / 2) := by gcongr; exact hkhalf.2.1
      _ = _ := by rw [← Real.rpow_add hpos]; congr 1; ring
  · intro lam hlam
    obtain ⟨hsize, hasym, hloss⟩ := hk.2.2 lam hlam
    refine ⟨hasym, ?_⟩
    intro n hn hnB
    have hncell : n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊ :=
      Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hn.1, Nat.le_floor hn.2⟩
    have hx : ¬ Ico (n : ℝ) (n + 1) ⊆ badReal φ ψ X lam θ c := by
      intro h
      apply hnB
      apply Finset.mem_biUnion.mpr
      refine ⟨k X lam, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hncell, ?_⟩⟩
      rwa [badReal_eq (representative_size hlam)]
    obtain ⟨x, hx, hgood⟩ := Set.not_subset.mp hx
    exact hloss.trans (hcount lam hlam n hn x hx hgood)

end Six
