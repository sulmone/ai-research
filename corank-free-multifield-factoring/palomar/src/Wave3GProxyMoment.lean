/- SPDX-License-Identifier: Apache-2.0 -/
module

public import OriginalMainProxyConcentration
import all OriginalMainProxyConcentration

@[expose] public section

noncomputable section
namespace Wave3GProxyMoment

open Real Filter IntegerInputScales OriginalMainProxyConcentration
open scoped Classical Topology
set_option maxHeartbeats 800000

/-- Brown's exceptional probability and proxy cap pay the full
centered moment at the ordinary reference. -/
theorem centered : ∀ᶠ N : ℕ in atTop,∀{Ω : Type} (p : FiniteExpectation.Law Ω)
    (bad : Ω→Prop) (V : Ω→ℝ) (k : ℕ), 0<k → k≤order N →
    (∀i∈p.support,¬bad i → |V i-1|≤error N/4) →
    (∀i∈p.support,0≤V i ∧ V i≤exp (9000*L N)) →
    p.prob bad≤53*exp (-OriginalMainScalarBad.rate N) →
    p.mean (fun i => |V i-1|^k)≤(error N)^k := by
  filter_upwards [reserve,Ltop.eventually_ge_atTop 4,geometry] with N pay large geo
  intro Ω p bad V k kp ko good capV small
  let K := exp (9000*L N)
  let c := cap N
  let δ := error N
  have K0 : 0≤K := (exp_pos _).le
  have δ0 : 0≤δ := rpow_nonneg (zero_le_one.trans geo.1) _
  have K1 : 1≤K := one_le_exp (by linarith only [large])
  have L4 : 4≤exp (L N) := by linarith only [add_one_le_exp (L N),large]
  have tight : 1+K≤c/2 := by
    dsimp only [c,cap]
    have eq : exp (9001*L N)=K*exp (L N) := by dsimp only [K];rw [←exp_add];congr 1;ring
    rw [eq]
    linarith only [K1,mul_le_mul_of_nonneg_left L4 K0]
  have output := GaussianProxyMoment.moment p bad V k (div_nonneg δ0 (by norm_num))
    K0 good capV small
  have badPrice : (1+K)^k*(53*exp (-OriginalMainScalarBad.rate N))≤δ^k/(2:ℝ)^k := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) tight k) (by positivity)).trans
    rw [div_pow,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (pay k ko).2 (by positivity)
  have near : (δ/4)^k≤δ^k/(2:ℝ)^k := by
    rw [←div_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [δ0]
  have den : (2:ℝ)≤2^k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) kp
  have both : δ^k/(2:ℝ)^k+δ^k/(2:ℝ)^k≤δ^k := by
    have a := div_le_div_of_nonneg_left (pow_nonneg δ0 k) (by norm_num : (0:ℝ)<2) den
    linarith only [a]
  exact output.trans ((add_le_add near badPrice).trans both)

theorem scale {N : ℕ} (d : 0<D N) :
    error N=1/((D N)^(1/8:ℝ))^2 := by
  unfold error
  rw [←rpow_natCast,←rpow_mul d.le]
  rw [show (1/8:ℝ)*(2:ℕ)=1/4 by norm_num,rpow_neg d.le]
  simp only [one_div]

end Wave3GProxyMoment

#print axioms Wave3GProxyMoment.centered
