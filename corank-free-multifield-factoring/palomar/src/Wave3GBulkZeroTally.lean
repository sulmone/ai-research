/- SPDX-License-Identifier: Apache-2.0 -/
module

public import StrongConcentration
import all StrongConcentration

@[expose] public section

noncomputable section
namespace Wave3GBulkZeroTally

open Finset Real FiniteExpectation StrongConcentration
open scoped Classical
set_option maxHeartbeats 1300000

/-- The signed residual energy and centered proxy moment bound the
actual event that the score vanishes at every retained bulk site. -/
theorem zero {α Ω : Type*} [DecidableEq α] (p : Law Ω) (P : Finset α) (c : α→ℝ)
    (f u : α→Ω→ℝ) (q : ℝ) (q8 : 8≤q) (B : ℕ) (bp : 0<B)
    (cp : ∀i∈P,0<c i) (mp : 0<∑i∈P,c i)
    (one : ∀i∈P,p.mean (fun ω => |u i ω/c i-1|^(1000*B))≤(1/q^2)^(1000*B))
    (energy : p.mean (fun ω => (total P (fun i a => f i a-u i a) ω)^2)≤
      (∑i∈P,c i)^2/q^(56*B)) :
    p.prob (fun ω => ∀i∈P,f i ω=0)≤1/(q^8)^(6*B) := by
  let m := ∑i∈P,c i
  let Y := fun ω => total P f ω/m
  let V := fun ω => total P u ω/m
  let a := 1/q^(28*B)
  let b := 1/q^2
  let k := 500*B
  have qp : 0<q := by linarith only [q8]
  have a0 : 0≤a := div_nonneg zero_le_one (pow_nonneg qp.le _)
  have b0 : 0≤b := div_nonneg zero_le_one (sq_nonneg _)
  have kpos : 0<k := Nat.mul_pos (by decide) bp
  have k2 : 2*k=1000*B := by dsimp only [k]; omega
  have δ (ω) : (Y ω-V ω)^2=(total P (fun i a => f i a-u i a) ω)^2/m^2 := by
    dsimp only [Y,V]
    rw [←sub_div,congrFun (residual P f u) ω,div_pow]
  have err : p.mean (fun ω => (Y ω-V ω)^2)≤a^2 := by
    simp_rw [δ]
    simp only [Law.mean,←mul_div_assoc,←sum_div]
    have top := div_le_div_of_nonneg_right energy (sq_nonneg m)
    apply top.trans_eq
    dsimp only [a]
    rw [one_div_pow,←pow_mul,show 28*B*2=56*B by omega]
    change (m^2/q^(56*B))/m^2=_
    field_simp [show m≠0 from mp.ne',qp.ne']
  have Veq (ω) : V ω-1=(total P u ω-m)/m := by
    dsimp only [V]
    rw [sub_div,div_self mp.ne']
  have proxy := proxyMoment p P c u (1000*B) b cp mp one
  have e : p.mean (fun ω => |V ω-1|^(2*k))≤b^(2*k) := by simpa only [k2,Veq] using proxy
  have powers := powers q8 bp
  have final := centered p Y V a0 b0 k kpos powers.1 err e
  have μp : 0<p.mean Y := by
    have a := (abs_le.mp final.1).1
    linarith only [a,powers.1]
  apply (p.prob_mono (B:=fun ω => p.mean Y/2 < |Y ω-p.mean Y|) ?_).trans
    (final.2.1.trans (by simpa only [k2] using powers.2))
  intro ω _ zero
  have cut : total P f ω=0 := sum_eq_zero zero
  dsimp only [Y] at μp ⊢
  rw [cut,zero_div,zero_sub,abs_neg,abs_of_pos μp]
  exact half_lt_self μp

end Wave3GBulkZeroTally

#print axioms Wave3GBulkZeroTally.zero
