/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteNonUnitSuperexpCm
public import Wave3GConcreteEarlyFibreBoundCm
public import Wave3GConcreteEarlyFibreSpillCm
public import MainPrivateGenusLimit
public import Wave3GPrivateTenCenteredVisit
import all MainPrivateGenusLimit

@[expose] public section

/-! Eventual `(3 / 50) * prob admit` combined spill bound covering both
non-unit `start` and early-fibre non-unit slots. -/
noncomputable section
namespace Wave3GConcreteEarlySpillEventualCm

open Filter Real IntegerInputScales
open KalaiCompositeRow (Classes canonical classEquiv)
open PrivateVirtualUniform (prob prob_mono prob_equiv)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 1500000

theorem combined_spill_eventual
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {Bpriv ζ : ℚ} (zp : (0 : ℝ) < ζ) (zSmall : (ζ : ℝ) ≤ 1 / 4000)
    (hraw : ∀ᶠ N in Filter.atTop,
      (Wave3GPrivateTenCenteredVisit.raw N Bpriv ζ : ℝ) ≤
        Real.exp ((3 : ℝ) * H N)) :
    ∀ᶠ N : ℕ in Filter.atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ, ∀ [Fact (2 < u)] [Fact (2 < v)], u * v = N →
        ∀ {fuel : ℕ}
          (admit : CofinalIdealWinningFloorCm.Seeded
            (Classes u v) (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) fuel → Prop),
          (1 / 4 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H (u * v)) ≤ prob admit →
          (∀ a : Classes u v,
            ((Finset.univ : Finset (Classes u v)).filter (fun T => T ^ 2 = a ^ 2)).card ≤
              MainPrivateGenusLimit.squareMapCard (u * v)) →
          prob (fun x => admit x ∧
              (¬ IsUnit ((canonical x.1).norm : RamifiedTranslation.A u v) ∨
                ∃ i, ∃ T, x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 ∧
                  ¬ IsUnit ((canonical T).norm : RamifiedTranslation.A u v))) ≤
            (3 / 50 : ℝ) * prob admit := by
  have hNU := Wave3GConcreteNonUnitSuperexpCm.nonunit_reduced_le_exp_neg5 rh cg
  have hcap := MainPrivateGenusLimit.eventualCap (ε := 1 / 10) (by norm_num)
  have hHlarge : ∀ᶠ N : ℕ in atTop, Real.log 200 ≤ H N :=
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (Real.log 200)
  filter_upwards [hNU, hraw, hcap, hHlarge] with N hNU_N hraw_N hcap_N hH200
  intro hOdd hRough u v hu hv huv fuel admit hadmit hsq
  subst huv
  have hNpos : 0 < u * v := by
    have hu2 : 2 < u := hu.out
    have hv2 : 2 < v := hv.out
    positivity
  letI : NeZero (u * v) := ⟨hNpos.ne'⟩
  letI : Nonempty (KalaiClassLaw.Reduced (u * v)) := KalaiClassLaw.nonempty_reduced hNpos
  have hNUprob : prob (fun c : Classes u v => ¬ IsUnit ((canonical c).norm : RamifiedTranslation.A u v)) =
      prob (fun x : KalaiClassLaw.Reduced (u * v) => ¬ IsUnit (x.a : ZMod (u * v))) := by
    rw [← prob_equiv (classEquiv (u := u) (v := v))
      (fun c : Classes u v => ¬ IsUnit ((canonical c).norm : RamifiedTranslation.A u v))]
    apply congrArg prob
    funext x
    apply propext
    have hnorm : (canonical (classEquiv (u := u) (v := v) x)).norm = x.a := by
      rw [KalaiCompositeRow.canonical_norm, Equiv.symm_apply_apply]
    change ¬ IsUnit ((canonical (classEquiv (u := u) (v := v) x)).norm : ZMod (u * v)) ↔ _
    rw [hnorm]
  have hNUbound : prob (fun c : Classes u v => ¬ IsUnit ((canonical c).norm : RamifiedTranslation.A u v)) ≤
      Real.exp (-(5 : ℝ) * H (u * v)) := by
    rw [hNUprob]
    exact hNU_N hOdd hRough
  have hK : (MainPrivateGenusLimit.squareMapCard (u * v) : ℝ) ≤
      Real.exp ((1 / 10 : ℝ) * H (u * v)) :=
    hcap_N hRough
  have hHpos : 0 ≤ H (u * v) := by
    have hlog200 : (0 : ℝ) ≤ Real.log 200 := Real.log_nonneg (by norm_num)
    linarith only [hlog200, hH200]
  have hexp200 : Real.exp (-(1 : ℝ) * H (u * v)) ≤ (1 / 200 : ℝ) := by
    have h1 : (200 : ℝ) ≤ Real.exp (H (u * v)) :=
      (Real.log_le_iff_le_exp (by norm_num)).mp hH200
    have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 200) h1
    rw [one_div, ← Real.exp_neg] at h2
    simpa only [neg_one_mul] using h2
  have hsmall : Real.exp (-(19 / 10 : ℝ) * H (u * v)) ≤
      (1 / 200 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H (u * v)) := by
    have hsplit : Real.exp (-(19 / 10 : ℝ) * H (u * v)) ≤
        Real.exp (-(1 : ℝ) * H (u * v)) * Real.exp (-((ζ : ℝ) / 32) * H (u * v)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [zSmall, hHpos]
    exact hsplit.trans (mul_le_mul_of_nonneg_right hexp200 (Real.exp_pos _).le)
  have hNU_admit : prob (fun x : CofinalIdealWinningFloorCm.Seeded (Classes u v)
        (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) fuel =>
      admit x ∧ ¬ IsUnit ((canonical x.1).norm : RamifiedTranslation.A u v)) ≤
      (1 / 50 : ℝ) * prob admit := by
    have h1 : prob (fun x : CofinalIdealWinningFloorCm.Seeded (Classes u v)
          (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) fuel =>
        admit x ∧ ¬ IsUnit ((canonical x.1).norm : RamifiedTranslation.A u v)) ≤
        prob (fun x : KalaiClassLaw.Reduced (u * v) => ¬ IsUnit (x.a : ZMod (u * v))) := by
      have hm := prob_mono
        (p := fun x : CofinalIdealWinningFloorCm.Seeded (Classes u v)
          (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) fuel =>
          admit x ∧ ¬ IsUnit ((canonical x.1).norm : RamifiedTranslation.A u v))
        (q := fun x => ¬ IsUnit ((canonical x.1).norm : RamifiedTranslation.A u v))
        (fun _ h => h.2)
      rwa [Wave3GSharedUnitSpillCm.prob_nonunit_eq_reduced] at hm
    have h2 : Real.exp (-(5 : ℝ) * H (u * v)) ≤ Real.exp (-(19 / 10 : ℝ) * H (u * v)) :=
      Real.exp_le_exp.mpr (by linarith only [hHpos])
    calc _ ≤ prob (fun x : KalaiClassLaw.Reduced (u * v) => ¬ IsUnit (x.a : ZMod (u * v))) := h1
      _ ≤ Real.exp (-(5 : ℝ) * H (u * v)) := hNU_N hOdd hRough
      _ ≤ Real.exp (-(19 / 10 : ℝ) * H (u * v)) := h2
      _ ≤ (1 / 200 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H (u * v)) := hsmall
      _ = (1 / 50 : ℝ) * ((1 / 4 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H (u * v))) := by ring
      _ ≤ (1 / 50 : ℝ) * prob admit := mul_le_mul_of_nonneg_left hadmit (by norm_num)
  have hEF_admit : prob (fun x : CofinalIdealWinningFloorCm.Seeded (Classes u v)
        (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) fuel =>
      admit x ∧ ∃ i, ∃ T, x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 ∧
        ¬ IsUnit ((canonical T).norm : RamifiedTranslation.A u v)) ≤
      (1 / 50 : ℝ) * prob admit := by
    have h1 := prob_mono
      (p := fun x : CofinalIdealWinningFloorCm.Seeded (Classes u v)
        (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) fuel =>
        admit x ∧ ∃ i, ∃ T, x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 ∧
          ¬ IsUnit ((canonical T).norm : RamifiedTranslation.A u v))
      (q := fun x => ∃ i, ∃ T, x.1 * T ^ 2 = x.1 * (x.2.1 i) ^ 2 ∧
        ¬ IsUnit ((canonical T).norm : RamifiedTranslation.A u v))
      (fun _ h => h.2)
    have h2 := Wave3GConcreteEarlyFibreBoundCm.early_fibre_union_bound
      (u := u) (v := v) (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) fuel
      (fun c => ¬ IsUnit ((canonical c).norm : RamifiedTranslation.A u v))
      (Real.exp (-(5 : ℝ) * H (u * v))) hNUbound
      (MainPrivateGenusLimit.squareMapCard (u * v)) hsq
    have h3 : (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ : ℝ) *
          (MainPrivateGenusLimit.squareMapCard (u * v) : ℝ) *
          Real.exp (-(5 : ℝ) * H (u * v)) ≤
        Real.exp (-(19 / 10 : ℝ) * H (u * v)) := by
      have hm1 : (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ : ℝ) *
            (MainPrivateGenusLimit.squareMapCard (u * v) : ℝ) ≤
          Real.exp ((3 : ℝ) * H (u * v)) * Real.exp ((1 / 10 : ℝ) * H (u * v)) :=
        mul_le_mul hraw_N hK (Nat.cast_nonneg _) (Real.exp_pos _).le
      have hm2 := mul_le_mul_of_nonneg_right hm1 (Real.exp_pos (-(5 : ℝ) * H (u * v))).le
      refine hm2.trans ?_
      rw [← Real.exp_add ((3 : ℝ) * H (u * v)), ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ Real.exp (-(19 / 10 : ℝ) * H (u * v)) := h3
      _ ≤ (1 / 200 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H (u * v)) := hsmall
      _ = (1 / 50 : ℝ) * ((1 / 4 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H (u * v))) := by ring
      _ ≤ (1 / 50 : ℝ) * prob admit := mul_le_mul_of_nonneg_left hadmit (by norm_num)
  exact Wave3GConcreteEarlyFibreSpillCm.combined_spill_bound admit _ _ hNU_admit hEF_admit

end Wave3GConcreteEarlySpillEventualCm

#print axioms Wave3GConcreteEarlySpillEventualCm.combined_spill_eventual
