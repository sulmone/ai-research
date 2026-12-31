/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GProjectedEndpoint
public import Wave3GPeelingRanges

@[expose] public section

noncomputable section
namespace Wave3GBulkMass

open Real Finset Coppersmith CoppersmithUnaryPeeling IntegerInputScales
open scoped Classical

/-- The actual bulk density and the retained rational population
leave a strictly positive exponential reference reserve. -/
theorem charge {B margin ε : ℝ} {step : PeelingStepR}
    (valid : PeelingStepValidAt B kappa_u eta_copp margin step)
    (small : 4*ε ≤ margin/2) (N : ℕ) (H0 : 0≤H N)
    {I : Type*} (P : Finset I) (d : I→ℝ)
    (count : exp ((2*B-1/(3*kappa_u*step.pLo)-step.a1-3*ε)*H N)≤(P.card:ℝ))
    (point : ∀i∈P,exp (-(((1/kappa_u+kappa_u*B)/(3*(B-eta_copp))+ε)*H N))≤d i) :
    exp ((margin/2)*H N)≤∑i∈P,d i := by
  let l := (1/kappa_u+kappa_u*B)/(3*(B-eta_copp))
  let a := 2*B-1/(3*kappa_u*step.pLo)-step.a1
  obtain ⟨_,_,_,_,_,_,_,_,bulk,_,_,_⟩ := valid
  have gap : margin/2≤a-3*ε-(l+ε) := by dsimp only [a,l];linarith only [bulk,small]
  have p : (P.card:ℝ)*exp (-((l+ε)*H N))≤∑i∈P,d i := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s:=P) (f:=fun _ => exp (-((l+ε)*H N))) (g:=d) (fun i hi => point i hi))
  calc
    _ ≤ exp ((a-3*ε-(l+ε))*H N) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right gap H0)
    _ = exp ((a-3*ε)*H N)*exp (-((l+ε)*H N)) := by rw [←exp_add];congr 1;ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right count (exp_pos _).le).trans p

end Wave3GBulkMass

#print axioms Wave3GBulkMass.charge
