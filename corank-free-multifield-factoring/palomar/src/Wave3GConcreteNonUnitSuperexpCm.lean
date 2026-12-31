/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSharedUnitSpillCm
public import MainPrivateGenusLimit
import all MainPrivateGenusLimit

@[expose] public section

noncomputable section
namespace Wave3GConcreteNonUnitSuperexpCm

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8500000
set_option linter.style.haveILetI false

open Finset Filter Real IntegerInputScales
open KalaiClassLaw (Reduced disc cap)
open KalaiDyadicProposal (Proposal labels denominator indexed)
open KalaiProposalNormalization (Box Raw)
open KalaiOuterAcceptance (scale scale_covers)
open PrivateVirtualUniform (prob prob_mono prob_prod prob_equiv indicator)
open FifthOwnRationalPopulation (workScale rootScale mainRanges workTop timeTop rootIdentity)
open scoped Classical BigOperators Topology

/-! ## Step 1: `(D N)^(1/3) → ∞` -/

private theorem tendsto_rootScale_atTop :
    Tendsto (fun N : ℕ => rootScale N) atTop atTop := by
  have hpow : Tendsto (fun N : ℕ => (D N) ^ (1 / 3 : ℝ)) atTop atTop := by
    have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp IntegerInputScales.Dtop
    simpa only [Function.comp_def] using h
  simpa only [rootScale] using hpow

/-! ## Step 2: eventual lower bound `(3 / 5) * workScale N ≥ 6 * H N` -/

private theorem eventually_workScale_ge (c : ℝ) (_hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, c * H N ≤ workScale N := by
  have hroot : ∀ᶠ N : ℕ in atTop, c ≤ rootScale N :=
    (tendsto_rootScale_atTop.eventually (eventually_ge_atTop c))
  filter_upwards [hroot, IntegerInputScales.geometry] with N hN geo
  have hDp : 0 < D N := zero_lt_one.trans_le geo.1
  have hroot_pos : 0 < rootScale N := Real.rpow_pos_of_pos hDp _
  have hid := rootIdentity geo.1 geo.2.1
  have hlog_eq : log (N : ℝ) = D N * lam N := by
    unfold D
    exact (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
  have hH : H N = rootScale N * lam N := by
    unfold H rootScale
    ring
  have hW : workScale N = rootScale N * H N := by
    have h1 : rootScale N * workScale N = D N * lam N := by
      rw [← hlog_eq]; exact hid
    have h2 : rootScale N * (rootScale N * H N) = D N * lam N := by
      rw [hH]
      unfold rootScale
      have hpow : (D N) ^ (1 / 3 : ℝ) * ((D N) ^ (1 / 3 : ℝ) * (D N) ^ (1 / 3 : ℝ)) = D N := by
        rw [← Real.rpow_add hDp, ← Real.rpow_add hDp]
        have h13 : (1 / 3 : ℝ) + ((1 / 3 : ℝ) + 1 / 3) = 1 := by norm_num
        rw [h13, Real.rpow_one]
      calc (D N) ^ (1 / 3 : ℝ) * ((D N) ^ (1 / 3 : ℝ) * ((D N) ^ (1 / 3 : ℝ) * lam N))
          = ((D N) ^ (1 / 3 : ℝ) * ((D N) ^ (1 / 3 : ℝ) * (D N) ^ (1 / 3 : ℝ))) * lam N := by ring
        _ = D N * lam N := by rw [hpow]
    exact mul_left_cancel₀ hroot_pos.ne' (h1.trans h2.symm)
  rw [hW]
  have hH0 : 0 ≤ H N := by rw [hH]; exact mul_nonneg hroot_pos.le (zero_le_one.trans geo.2.1)
  exact mul_le_mul_of_nonneg_right hN hH0

/-! ## Step 3: eventual super-exponential dominance of `H N` over `(N.size + 1)^4` -/

private theorem eventually_poly_le_exp_H :
    ∀ᶠ N : ℕ in atTop, 2240 * ((N.size : ℝ) + 1) ^ 4 ≤ Real.exp (H N) := by
  filter_upwards [LateInternalOverhead.polynomial (1 : ℝ) 2240 (by norm_num) (by norm_num) 4] with N hN
  simpa only [one_mul] using hN

/-! ## Step 4: main theorem -/

theorem nonunit_reduced_le_exp_neg5 (rh : RiemannHypothesis) (cg : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in Filter.atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ [NeZero N], PrivateVirtualUniform.prob
        (fun x : KalaiClassLaw.Reduced N => ¬ IsUnit (x.a : ZMod N)) ≤
        Real.exp (-(5 : ℝ) * IntegerInputScales.H N) := by
  filter_upwards [eventually_workScale_ge (10 : ℝ) (by norm_num),
    eventually_poly_le_exp_H,
    FifthOwnRationalPopulation.mainRanges,
    IntegerInputScales.geometry,
    KalaiOuterAcceptance.eventually_acceptance_poly rh cg,
    eventually_ge_atTop (16 : ℕ)] with N hW hpoly hmain geo hacc_ev N16
  intro odd rough hNZ
  have hacc : 1 / (448 * ((scale N : ℝ) + 1) ^ 3) ≤ KalaiClassLaw.proposalSuccess (scale N) (scale_covers N) :=
    hacc_ev odd
  let K := scale N
  have hK : cap N ≤ 2 ^ K := scale_covers N
  have hR : KalaiClassLaw.RootBound N := KalaiRootBound.class_root_bound N
  have hNpos : 0 < N := by omega
  letI : Nonempty (Reduced N) := KalaiClassLaw.nonempty_reduced hNpos
  have hden_pos : (0 : ℝ) < denominator K := by
    unfold denominator
    exact mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr (KalaiDyadicProposal.labels_nonempty K)))
      (by positivity)
  have hcard_eq : (Fintype.card (Reduced N) : ℝ) =
      4 * denominator K * KalaiClassLaw.proposalSuccess K hK := by
    rw [KalaiClassLaw.proposal_success hK hR]
    field_simp [hden_pos.ne']
  have hcard_pos : (0 : ℝ) < Fintype.card (Reduced N) := Nat.cast_pos.mpr Fintype.card_pos
  -- Each prime `p ∈ N.primeFactors` satisfies `2 ^ topBits N < p`
  have hper_prime : ∀ p ∈ N.primeFactors,
      (((univ : Finset (Reduced N)).filter (fun x => p ∣ x.a)).card : ℝ) /
        (Fintype.card (Reduced N) : ℝ) ≤
      2240 * ((K : ℝ) + 1) ^ 3 / ((2 : ℝ) ^ FifthWindowCase.topBits N) := by
    intro p hp
    obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp_gt : (2 : ℝ) ^ FifthWindowCase.topBits N ≤ (p : ℝ) := by
      have hlt : 2 ^ FifthWindowCase.topBits N < p := by
        by_contra hle
        exact rough p hp_prime (Nat.le_of_not_lt hle) hp_dvd
      exact_mod_cast hlt.le
    have hnum := Wave3GSharedUnitSpillCm.card_filter_dvd_le hK hp_prime
    have hacc' : 1 / (448 * ((K : ℝ) + 1) ^ 3) ≤ KalaiClassLaw.proposalSuccess K hK := hacc
    have hcard_lo : 4 * denominator K / (448 * ((K : ℝ) + 1) ^ 3) ≤
        (Fintype.card (Reduced N) : ℝ) := by
      rw [hcard_eq]
      have := mul_le_mul_of_nonneg_left hacc' (by positivity : (0 : ℝ) ≤ 4 * denominator K)
      simpa only [mul_one_div] using this
    have h1 : (((univ : Finset (Reduced N)).filter (fun x => p ∣ x.a)).card : ℝ) /
        (Fintype.card (Reduced N) : ℝ) ≤
        (20 * denominator K / (p : ℝ)) /
          (4 * denominator K / (448 * ((K : ℝ) + 1) ^ 3)) := by
      apply div_le_div₀ (by positivity) hnum (by positivity) hcard_lo
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
    have hsimp : (20 * denominator K / (p : ℝ)) /
          (4 * denominator K / (448 * ((K : ℝ) + 1) ^ 3)) =
        2240 * ((K : ℝ) + 1) ^ 3 / (p : ℝ) := by
      field_simp [hden_pos.ne', hp_pos.ne']
      ring
    rw [hsimp] at h1
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hp_gt)
  -- Union over `p ∈ N.primeFactors`
  have hunion_prob : prob (fun x : Reduced N => ¬ IsUnit (x.a : ZMod N)) ≤
      (N.primeFactors.card : ℝ) *
        (2240 * ((K : ℝ) + 1) ^ 3 / ((2 : ℝ) ^ FifthWindowCase.topBits N)) := by
    unfold prob
    have hsub : (univ : Finset (Reduced N)).filter (fun x => ¬ IsUnit (x.a : ZMod N)) ⊆
        N.primeFactors.biUnion (fun p => (univ : Finset (Reduced N)).filter (fun x => p ∣ x.a)) := by
      intro x hx
      obtain ⟨p, hp, hpa⟩ :=
        (Wave3GSharedUnitSpillCm.nonunit_iff_exists_prime_dvd hNpos x).mp
          (Finset.mem_filter.mp hx).2
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa⟩⟩
    have hsum_ind : (∑ x : Reduced N, indicator (¬ IsUnit (x.a : ZMod N))) =
        (((univ : Finset (Reduced N)).filter (fun x => ¬ IsUnit (x.a : ZMod N))).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : IsUnit (x.a : ZMod N) <;> simp [indicator, h]
    rw [hsum_ind]
    have hcard_u : (((univ : Finset (Reduced N)).filter
          (fun x => ¬ IsUnit (x.a : ZMod N))).card : ℝ) ≤
        ∑ p ∈ N.primeFactors,
          (((univ : Finset (Reduced N)).filter (fun x => p ∣ x.a)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc (((univ : Finset (Reduced N)).filter
            (fun x => ¬ IsUnit (x.a : ZMod N))).card : ℝ) /
            (Fintype.card (Reduced N) : ℝ)
        ≤ (∑ p ∈ N.primeFactors,
            (((univ : Finset (Reduced N)).filter (fun x => p ∣ x.a)).card : ℝ)) /
            (Fintype.card (Reduced N) : ℝ) := div_le_div_of_nonneg_right hcard_u hcard_pos.le
      _ = ∑ p ∈ N.primeFactors,
            (((univ : Finset (Reduced N)).filter (fun x => p ∣ x.a)).card : ℝ) /
              (Fintype.card (Reduced N) : ℝ) := Finset.sum_div _ _ _
      _ ≤ ∑ _p ∈ N.primeFactors,
            (2240 * ((K : ℝ) + 1) ^ 3 / ((2 : ℝ) ^ FifthWindowCase.topBits N)) :=
          Finset.sum_le_sum hper_prime
      _ = (N.primeFactors.card : ℝ) *
            (2240 * ((K : ℝ) + 1) ^ 3 / ((2 : ℝ) ^ FifthWindowCase.topBits N)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Bound `N.primeFactors.card ≤ N.size + 1` and `K + 1 ≤ N.size + 1`
  have hpf_le : (N.primeFactors.card : ℝ) ≤ (N.size : ℝ) + 1 := by
    have h1 : N.primeFactors.card ≤ N.primeFactorsList.length := by
      have hsub_pf : N.primeFactors ⊆ N.primeFactorsList.toFinset := by
        intro p hp
        obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
        exact List.mem_toFinset.mpr ((Nat.mem_primeFactorsList hNpos.ne').mpr ⟨hpp, hpd⟩)
      exact (Finset.card_le_card hsub_pf).trans (List.toFinset_card_le N.primeFactorsList)
    have h2 : 2 ^ N.primeFactorsList.length ≤ N := by
      have hall : ∀ p ∈ N.primeFactorsList, 2 ≤ p := fun p hp =>
        ((Nat.mem_primeFactorsList hNpos.ne').mp hp).1.two_le
      have hprod : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons p t ih =>
          rw [List.length_cons, pow_succ', List.prod_cons]
          exact Nat.mul_le_mul (hl p List.mem_cons_self)
            (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)))
      exact (hprod N.primeFactorsList hall).trans_eq (Nat.prod_primeFactorsList hNpos.ne')
    have h3 : N.primeFactorsList.length < N.size :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h2.trans_lt (Nat.lt_size_self N))
    exact_mod_cast (h1.trans h3.le).trans (Nat.le_succ _)
  have hcap_le : cap N ≤ 2 ^ N.size := by
    have hN4 : 4 ≤ N := by omega
    have h4 : cap N ≤ N := (Nat.sqrt_le_sqrt (Nat.mul_le_mul_right N hN4)).trans_eq (Nat.sqrt_eq N)
    exact h4.trans (Nat.lt_size_self N).le
  have hK_le : K ≤ N.size := Nat.clog_le_of_le_pow hcap_le
  have hK1_le : (K : ℝ) + 1 ≤ (N.size : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hK_le 1
  -- Compare `workScale N` and `H N`
  have hH_le_W : H N ≤ workScale N := by
    have hD1 : 1 ≤ D N := geo.1
    have hDp : 0 < D N := zero_lt_one.trans_le hD1
    have hroot : rootScale N = (D N) ^ (1 / 3 : ℝ) := rfl
    have hroot_pos : 0 < rootScale N := Real.rpow_pos_of_pos hDp _
    have hid := rootIdentity geo.1 geo.2.1
    have hlog_eq : log (N : ℝ) = D N * lam N := by
      unfold D
      exact (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
    have hD_pow : (D N) ^ (1 / 3 : ℝ) * (D N) ^ (1 / 3 : ℝ) ≤ D N := by
      rw [← Real.rpow_add hDp]
      have hle := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num : (1 / 3 : ℝ) + 1 / 3 ≤ 1)
      rwa [Real.rpow_one] at hle
    have hmul : rootScale N * H N ≤ rootScale N * workScale N := by
      calc rootScale N * H N
          = ((D N) ^ (1 / 3 : ℝ) * (D N) ^ (1 / 3 : ℝ)) * lam N := by
              unfold H; rw [hroot]; ring
        _ ≤ D N * lam N := mul_le_mul_of_nonneg_right hD_pow (zero_le_one.trans geo.2.1)
        _ = rootScale N * workScale N := by rw [← hlog_eq, hid]
    exact le_of_mul_le_mul_left hmul hroot_pos
  -- Now `(2 : ℝ) ^ topBits N ≥ exp ((3 / 5) * workScale N) ≥ exp (6 * H N)`
  have h2top : Real.exp ((6 : ℝ) * H N) ≤ (2 : ℝ) ^ FifthWindowCase.topBits N := by
    have ht : (6 : ℝ) * H N ≤ (FifthWindowCase.topBits N : ℝ) * Real.log 2 := by
      have h6 : (6 : ℝ) * H N ≤ (3 / 5 : ℝ) * workScale N := by linarith only [hW]
      exact h6.trans hmain.1
    have hexp := Real.exp_le_exp.mpr ht
    have hpow : Real.exp ((FifthWindowCase.topBits N : ℝ) * Real.log 2) =
        (2 : ℝ) ^ FifthWindowCase.topBits N := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rwa [hpow] at hexp
  have hpoly_num : (N.primeFactors.card : ℝ) * (2240 * ((K : ℝ) + 1) ^ 3) ≤
      2240 * ((N.size : ℝ) + 1) ^ 4 := by
    have hp3 : ((K : ℝ) + 1) ^ 3 ≤ ((N.size : ℝ) + 1) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hK1_le 3
    calc (N.primeFactors.card : ℝ) * (2240 * ((K : ℝ) + 1) ^ 3)
        ≤ ((N.size : ℝ) + 1) * (2240 * ((N.size : ℝ) + 1) ^ 3) :=
          mul_le_mul hpf_le (mul_le_mul_of_nonneg_left hp3 (by norm_num))
            (by positivity) (by positivity)
      _ = 2240 * ((N.size : ℝ) + 1) ^ 4 := by ring
  have hfinal_num : prob (fun x : Reduced N => ¬ IsUnit (x.a : ZMod N)) ≤
      Real.exp (-(5 : ℝ) * H N) := by
    refine hunion_prob.trans ?_
    rw [← mul_div_assoc]
    have hd : (N.primeFactors.card : ℝ) * (2240 * ((K : ℝ) + 1) ^ 3) /
          ((2 : ℝ) ^ FifthWindowCase.topBits N) ≤
        2240 * ((N.size : ℝ) + 1) ^ 4 / Real.exp ((6 : ℝ) * H N) :=
      div_le_div₀ (by positivity) hpoly_num (Real.exp_pos _) h2top
    refine hd.trans ?_
    have h1 : 2240 * ((N.size : ℝ) + 1) ^ 4 / Real.exp ((6 : ℝ) * H N) ≤
        Real.exp (H N) / Real.exp ((6 : ℝ) * H N) :=
      div_le_div_of_nonneg_right hpoly (Real.exp_pos _).le
    refine h1.trans ?_
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    linarith
  exact hfinal_num

end Wave3GConcreteNonUnitSuperexpCm

#print axioms Wave3GConcreteNonUnitSuperexpCm.nonunit_reduced_le_exp_neg5
