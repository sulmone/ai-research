/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedReaderStepCm
public import Wave3GMainRetimedMarkMass
public import OriginalWeightedExcess
import all OriginalWeightedExcess

@[expose] public section

/-! Pay the numerical recognition exceptions as their actual marked
reciprocal prime mass on the original Main field. -/
noncomputable section
namespace MainMarkedRecognitionDebitCm

open Filter Finset Real IntegerInputScales FifthIncoming FiniteExpectation
open FifthOwnRationalPopulation (timeTop)
open FifthWindowCase (topBits)
open FifthHighBoxes (E)
open MainRetimedCutRecurrenceCm (base floor_eq)
open Wave3GPrivateTenMainInputs (law degree fieldHeight)
open MainMarkedLateTotalErasureCm (children)
open MainMarkedReaderStepCm (label)
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 7300000

theorem paid (rh : RiemannHypothesis) {B : ℚ} (lo : (9508/10000:ℝ)  ≤  B) :
    ∀ᶠ N : ℕ in atTop,∀ e  ≤  topBits N,∀ n,n+2=degree N →
    ∀ (big : 64  ≤  N.size) (env : 0<envSize (fieldHeight N))
      (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      (∑p∈children B N e,label (law N B big env) f (fun (_ _ : ℕ) (_ : ZMod p) _=>NumericalPrimeBands.bad p))  ≤  
        (D N)^(-6*IntegerInputScales.B N) := by
  let C := 65536/(1-NumericalPrimeBands.ratio)
  have C0 : 0  ≤  C := div_nonneg (by norm_num) (by
    unfold NumericalPrimeBands.ratio
    rw [sub_nonneg,exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
      (by norm_num : (0:ℝ) ≤ 4))
  have bp : 0 < (B:ℝ) := (by norm_num : (0:ℝ)<9508/10000).trans_le lo
  obtain ⟨Cmin,reciprocal⟩ := eventually_atTop.mp (NumericalPrimeBands.reciprocal rh)
  filter_upwards [(LatePrivateCutoffs.units_limit bp).eventually
      (Ioi_mem_nhds (show (94/100:ℝ)<B by linarith only [lo])),
    timeTop.eventually_ge_atTop (2*(Cmin:ℝ)+100),Wave3GMainRetimedMarkMass.mark_mass,
    OriginalWeightedExcess.exponentialReserve 7 0 (1/8) (by norm_num) (by norm_num) (by norm_num),
    Dtop.eventually_ge_atTop (3*C),IntegerInputScales.schedule 1] with N scale time marked expPay cD sched
  intro e top n deg big env f
  let S := children B N e
  let d := D N
  let b := IntegerInputScales.B N
  have H0 : 0 < H N := by linarith only [time,Nat.cast_nonneg (α:=ℝ) Cmin]
  have cutoff : 2^base N B=LatePrivateCutoffs.units B N := by rw [floor_eq,Wave3GMainRetimedStop.cutoff]
  have size : (94/100:ℝ)*H N  ≤  E (base N B) := by
    have r := ((lt_div_iff₀ H0).mp scale).le
    rw [←cutoff,Nat.cast_pow,Nat.cast_ofNat,log_pow] at r
    exact r
  have bLarge : Cmin  ≤  base N B := by
    have logs := mul_le_mul_of_nonneg_left (show log 2  ≤  1 by
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) (Nat.cast_nonneg (α:=ℝ) (base N B))
    change (94/100:ℝ)*H N  ≤  (base N B:ℝ)*log 2 at size
    exact_mod_cast (show (Cmin:ℝ)  ≤  base N B by
      linarith only [logs,size,time,Nat.cast_nonneg (α:=ℝ) Cmin])
  have cap (p : ℕ) (hp : p∈S) : (2^base N B:ℕ)  ≤  p ∧ p  ≤  2^e := by
    obtain ⟨r,_⟩ := mem_filter.mp hp
    exact ⟨by rw [cutoff]; exact (mem_Ioc.mp r).1.le,(mem_Ioc.mp r).2⟩
  have s := reciprocal (base N B) bLarge e S cap
  have counted :
      (∑p∈S,label (law N B big env) f (fun (_ _ : ℕ) (_ : ZMod p) _=>NumericalPrimeBands.bad p))  ≤  
        3*∑p∈S.filter NumericalPrimeBands.bad,(1:ℝ)/p := by
    rw [mul_sum,sum_filter]
    apply sum_le_sum
    intro p hp
    have prime := (mem_filter.mp hp).2
    let _ : Fact p.Prime := ⟨prime⟩
    unfold label
    rw [dite_eq_left prime]
    by_cases h : NumericalPrimeBands.bad p
    · simp only [h,ite_true]
      have p2 : 2 < p := by
        have qcap := (mem_Ioc.mp (mem_filter.mp hp).1).1
        have big : 1  ≤  base N B := by
          have z := (mul_pos (by norm_num : (0:ℝ)<94/100) H0).trans_le size
          by_contra! no
          have zero : base N B=0 := by omega
          simp [E,zero] at z
        rw [←cutoff] at qcap
        exact ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) big).trans_lt qcap)
      have mk := marked B big env n p deg p2 ((cap p hp).2.trans (Nat.pow_le_pow_right (by decide) top)) f
      exact (div_le_div_of_nonneg_right mk (Nat.cast_nonneg _)).trans_eq (by ring)
    · simp only [h,ite_false]
      unfold PhysicalRootedLaw.count
      simp only [ite_self,sum_const_zero,FiniteExpectation.Law.mean_const,zero_div,le_refl]
  have ratio : NumericalPrimeBands.ratio^(base N B)=exp (-(E (base N B)/4)) := by
    rw [NumericalPrimeBands.ratio,←exp_nat_mul]
    congr 1
    unfold E
    ring
  have powPay : NumericalPrimeBands.ratio^(base N B)  ≤  d^(-7*b) := by
    rw [ratio]
    have z : -(E (base N B)/4)  ≤  (-(1/8:ℝ))*H N := by linarith only [size,H0.le]
    have w : exp ((-(1/8:ℝ))*H N) ≤ d^(-(7*b)) := by
      simpa only [zero_mul,add_zero] using expPay
    rw [show -(7*b)=-7*b by ring] at w
    exact (exp_le_exp.mpr z).trans w
  have d1 : 1  ≤  d := (by norm_num : (1:ℝ)  ≤  8000000).trans sched.1
  have d0 := zero_lt_one.trans_le d1
  have hB : 1  ≤  b := sched.2.2.2.2.1
  have bigC : 3*C  ≤  d^b := cD.trans ((rpow_one d).symm.le.trans (rpow_le_rpow_of_exponent_le d1 hB))
  calc
    _   ≤   3*(∑p∈S.filter NumericalPrimeBands.bad,(1:ℝ)/p) := counted
    _   ≤   3*(C*NumericalPrimeBands.ratio^(base N B)) := mul_le_mul_of_nonneg_left s (by norm_num)
    _   ≤   _ := by
      rw [←mul_assoc]
      exact (mul_le_mul bigC powPay (pow_nonneg (exp_pos _).le _) (rpow_nonneg d0.le _)).trans_eq
        (by rw [←rpow_add d0]; congr 1; ring)

end MainMarkedRecognitionDebitCm

#print axioms MainMarkedRecognitionDebitCm.paid
