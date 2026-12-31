/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSourceGuardPrice
public import Wave3GGuardedFieldSelection

@[expose] public section

noncomputable section
namespace Wave3GSourceAddressSelection

open Filter Real Finset FiniteExpectation IntegerInputScales Coppersmith CoppersmithUnaryPeeling
open FifthOwnRationalPopulation (timeTop)
open scoped Topology Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000

/-- Normalize the averaged bad-label bill by the actual ordinary
source floor before opening the independent field-slot pool. -/
theorem select {B margin ε L : ℝ} {s : PeelingStepR}
    (valid : PeelingStepValidAt B kappa_u eta_copp margin s)
    (stepGap : s.pHi-s.pLo+eta_copp  ≤  3/10) (small : 13*ε  ≤  1/20) :
    ∀ᶠ N in atTop, ∀ {E J : Type} (p : Law E) (good : E  →  Prop) (raw lost : E  →  ℝ)
    (Jset : Finset J) (cost : J  →  E  →  ℝ),
    let b := 1/(3*(kappa_u*s.pLo))
    let W := (s.pHi+B)/2
    let a := B-eta_copp
    let r := exp (((B-b-3*ε)-(L+3*ε))*H N)
    let payment := (6*exp ((2*W-s.pLo-a+4*ε)*H N)+3)*
      (3*exp (-((L-2*ε)*H N)))*
      exp (-((2*B-s.a1-b-2*ε)*H N))
    (∀x∈p.support,good x  →  r  ≤  raw x)   →  
    (∀x∈p.support,0  ≤  lost x ∧ lost x  ≤  ∑q∈Jset,cost q x)   →  
    (Jset.card:ℝ)  ≤  exp ((s.a1+ε)*H N)   →  
    (∀q∈Jset,p.mean (cost q)  ≤  payment)   →  
    p.prob good-4*exp (-(H N/50))  ≤  p.prob (fun x=>good x ∧ lost x  ≤  raw x/4) := by
  filter_upwards [timeTop.eventually_ge_atTop 0,timeTop.eventually_ge_atTop (100*log 27)]
    with N H0 big
  intro E J p good raw lost Jset cost b W a r payment rawFloor dominated card per
  have payment0 : 0  ≤  payment := by dsimp only [payment]; positivity
  have total := p.mono (fun x hx=>(dominated x hx).2)
  rw [p.mean_sum] at total
  have budget : p.mean lost  ≤  exp ((s.a1+ε)*H N)*payment := by
    apply total.trans
    have sum := sum_le_sum (s:=Jset) per
    simp only [sum_const,nsmul_eq_mul] at sum
    exact sum.trans (mul_le_mul_of_nonneg_right card payment0)
  have price := Wave3GSourceGuardPrice.debit (L:=L) valid stepGap small (H N) H0
  have priced : exp ((s.a1+ε)*H N)*payment≤
      27*exp (((B-b-3*ε)-(L+ε)-1/20)*H N) := by
    dsimp only [payment]
    simpa only [mul_assoc] using price
  have cut : 27*exp (((B-b-3*ε)-(L+ε)-1/20)*H N)  ≤  exp (-(H N/50))*r := by
    dsimp only [r]
    rw [←exp_log (by norm_num : (0:ℝ)  <  27),←exp_add,←exp_add,exp_le_exp]
    have w : 2*ε  ≤  1/100 := by linarith only [small]
    have scaled := mul_le_mul_of_nonneg_right w H0
    linarith only [scaled,big,H0]
  exact Wave3GGuardedFieldSelection.retained p good raw lost r _ (exp_pos _) rawFloor
    (fun x hx => (dominated x hx).1) ((budget.trans priced).trans cut)

end Wave3GSourceAddressSelection

#print axioms Wave3GSourceAddressSelection.select
