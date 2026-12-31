/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CoppersmithConstants
public import LatePrivateCutoffs
public import PhysicalUnmarkedLaw
import all LatePrivateCutoffs
import all PhysicalUnmarkedLaw

@[expose] public section

noncomputable section
namespace Wave3GSelectedSourcePool

open Real Filter IntegerInputScales Coppersmith FiniteExpectation
open FifthOwnRationalPopulation (timeTop)
open scoped Classical Topology
set_option maxHeartbeats 1000000

theorem good_mass {M : ℕ} (env : 0<FifthIncoming.envSize M) (bad : ℕ→ℕ→Prop)
    (fee : FifthIncoming.originalMean M (fun Q r => if bad Q r then (1:ℝ) else 0)≤1/4) :
    (3/4:ℝ)≤(PhysicalUnmarkedLaw.rational M env).prob (fun e => ¬bad e.1 e.2) := by
  let p := PhysicalUnmarkedLaw.rational M env
  have right : p.prob (fun e => bad e.1 e.2)≤1/4 :=
    (PhysicalUnmarkedLaw.rationalMean M env (fun Q r => if bad Q r then (1:ℝ) else 0)).trans_le fee
  have total : p.prob (fun e => ¬bad e.1 e.2)+p.prob (fun e => bad e.1 e.2)=1 := by
    unfold Law.prob
    rw [←p.mean_add]
    apply Eq.trans _ (p.mean_const 1)
    apply p.congr
    intro e _
    by_cases h : bad e.1 e.2 <;> simp [h]
  linarith only [right,total]

/-- Integrate the one-field success event over the selected physical
rational addresses, retaining a strict exponent margin. -/
theorem average (margin : ℝ) (mp : 0 < margin) :
    ∀ᶠ N : ℕ in atTop,∀{A F : Type} (p : Law A) (coef : Law F)
      (good selected : A→Prop) (hit : A→F→Prop),
    (3/4:ℝ)≤p.prob good →
    p.prob good-4*exp (-(H N/50))≤p.prob selected →
    (∀e∈p.support,selected e → exp (-((eta_copp-margin/2)*H N))≤coef.prob (hit e)) →
    exp (-((eta_copp-7*margin/16)*H N))≤p.mean (fun e => coef.prob (hit e)) := by
  filter_upwards [timeTop.eventually_ge_atTop (50*log 16),
    timeTop.eventually_ge_atTop (log 2/(margin/16))] with N sel large
  intro A F p coef good selected hit goodMass selection siteHit
  let r := exp (-((eta_copp-margin/2)*H N))
  let out := exp (-((eta_copp-7*margin/16)*H N))
  have l16 : log 16≤H N/50 := by linarith only [sel]
  have error : 4*exp (-(H N/50))≤1/4 := by
    calc
      _ ≤ 4*exp (-log 16) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg l16)) (by norm_num)
      _ = _ := by rw [exp_neg,exp_log (by norm_num : (0:ℝ)<16)];norm_num
  have mass : (1/2:ℝ)≤p.prob selected := by linarith only [goodMass,selection,error]
  have base (e : A) (he : e∈p.support) : (if selected e then r else 0)≤coef.prob (hit e) := by
    by_cases h : selected e
    · rw [ite_eq_left h]
      exact siteHit e he h
    · rw [ite_eq_right h]
      apply coef.mean_nonneg
      intro xs _
      split <;> norm_num
  have toMean := p.mono base
  have meanEq : p.mean (fun e => if selected e then r else 0)=r*p.prob selected := by
    unfold Law.prob
    rw [←p.mean_scale]
    apply p.congr
    intro e _
    by_cases h : selected e <;> simp [h]
  rw [meanEq] at toMean
  have halfR : out≤r/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have pay : log 2≤(margin/16)*H N :=
      by simpa only [mul_comm (H N)] using
        (div_le_iff₀ (by positivity : 0 < margin/16)).mp large
    calc
      _ = exp (-((eta_copp-7*margin/16)*H N)+log 2) := by
        rw [exp_add (-((eta_copp-7*margin/16)*H N)) (log 2),exp_log (by norm_num : (0:ℝ)<2)]
      _ ≤ r := exp_le_exp.mpr (by nlinarith only [pay])
  have halfMass : r/2≤r*p.prob selected := by
    rw [div_eq_mul_inv,inv_eq_one_div]
    exact mul_le_mul_of_nonneg_left mass (exp_pos _).le
  exact halfR.trans (halfMass.trans toMean)

/-- The executable independent field count absorbs the address
averaging loss as well as every fixed exponential miss target. -/
theorem miss {η : ℚ} {margin : ℝ} (ep : 0<(η:ℝ)) (mp : 0 < margin)
    (lift : eta_copp-3*margin/8≤(η:ℝ)) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀p : ℝ,p≤1 →
      exp (-((eta_copp-7*margin/16)*H N))≤p →
      (1-p)^LatePrivateCutoffs.units η N≤exp (-(K*H N)) := by
  have cut : (η:ℝ)-margin/32<η := by linarith only [mp]
  filter_upwards [(LatePrivateCutoffs.units_limit ep).eventually (Ioi_mem_nhds cut),timeTop.eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop (2*K/(margin/32)^2)] with N limit Hpos Hbig
  intro p p1 hit
  have unitPos : 0<(LatePrivateCutoffs.units η N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have slots : exp (((η:ℝ)-margin/32)*H N)≤(LatePrivateCutoffs.units η N:ℝ) := by
    rw [←exp_log unitPos,exp_le_exp]
    exact ((lt_div_iff₀ Hpos).mp limit).le
  have effective : exp ((margin/32)*H N)≤(LatePrivateCutoffs.units η N:ℝ)*p := by
    calc
      _ ≤ exp (((η:ℝ)-margin/32)*H N)*exp (-((eta_copp-7*margin/16)*H N)) := by
        rw [←exp_add,exp_le_exp]
        have h := mul_le_mul_of_nonneg_right lift Hpos.le
        linarith only [h]
      _ ≤ _ := mul_le_mul slots hit (exp_pos _).le unitPos.le
  have growth : K*H N≤exp ((margin/32)*H N) := by
    have m0 : 0 < margin/32 := by positivity
    have coeff : 2*K≤(margin/32)^2*H N := by
      have room := (div_le_iff₀ (sq_pos_of_pos m0)).mp Hbig
      simpa only [mul_comm] using room
    have paid := mul_le_mul_of_nonneg_right coeff Hpos.le
    have quad := quadratic_le_exp_of_nonneg (mul_nonneg m0.le Hpos.le)
    nlinarith only [paid,quad,mul_nonneg m0.le Hpos.le]
  have each : 1-p≤exp (-p) := by linarith only [add_one_le_exp (-p)]
  calc
    _ ≤ (exp (-p))^LatePrivateCutoffs.units η N := pow_le_pow_left₀ (sub_nonneg.mpr p1) each _
    _ ≤ _ := by
      rw [←exp_nat_mul,exp_le_exp]
      have h := growth.trans effective
      linarith only [h]

end Wave3GSelectedSourcePool

#print axioms Wave3GSelectedSourcePool.average
#print axioms Wave3GSelectedSourcePool.miss
