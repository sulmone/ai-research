/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideOctaveAxisCm
public import LateAuxiliaryRates
import all LateAuxiliaryRates

@[expose] public section

/-! The surviving parent primes in a reached octave give a positive
reference on the actual retimed scalar axis. -/
noncomputable section
namespace RetimedWideOctaveReferenceCm

open Filter Real Finset IntegerInputScales PhysicalPointTest
open FifthOwnRationalPopulation (timeTop)
open OriginalMainCalibration (Mode)
open Wave3GMainRetimedIdealPair (AxisBounds)
open scoped Classical Topology BigOperators

set_option maxRecDepth 17000
set_option maxHeartbeats 6600000

theorem lower (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {η K : ℝ}
    (ηp : 0<η) (K0 : 0≤K) :
    ∀ᶠ N : ℕ in atTop,∀ e e' P h : ℕ,∀ X : ℝ,
      2≤X → 0<h → h≤N → exp (η*H N)≤(P:ℝ) → log (P:ℝ)≤K*H N →
      AxisBounds N e e' X →
      ∀ lo : 2^e'≤P,∀ hi : 2*P≤2^e,
      let o : Mode e e' 1 (by norm_num) := .octave P (fun _=>1) lo hi (fun _ _=>⟨le_rfl,le_rfl⟩)
      exp (-H N)≤ref o.ask ⌊X⌋₊ h := by
  obtain ⟨P₀,pop⟩ := eventually_atTop.mp (PhysicalParentBand.population rh grh)
  let M := max 2 P₀
  have pay : 0<16*(K+1) := by linarith only [K0]
  filter_upwards [IntegerInputScales.geometry,IntegerInputScales.schedule 2,
    timeTop.eventually_ge_atTop (max 1 (log (M:ℝ)/η)),
    LateAuxiliaryRates.expPrice 8 2 η (by norm_num) (by norm_num) ηp,
    LateAuxiliaryRates.expPrice (16*(K+1)) 2 (34/1000) pay (by norm_num) (by norm_num)] with
    N geo sched big enough ratio
  intro e e' P h X X2 hp hN exponent cap axis lo hi o
  have Dp := zero_lt_one.trans_le geo.1
  have H1 := (le_max_left _ _).trans big
  have post : (M:ℝ)≤exp (η*H N) := by
    have Mpos : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<2).trans_le (le_max_left _ _))
    apply (log_le_iff_le_exp Mpos).mp
    have h := (div_le_iff₀ ηp).mp ((le_max_right _ _).trans big)
    linarith only [h,mul_comm η (H N)]
  have MP : M≤P := Nat.cast_le.mp (post.trans exponent)
  have P2 : 2≤P := (le_max_left _ _).trans MP
  have Ppos : 0<(P:ℝ) := Nat.cast_pos.mpr ((by decide : 0<2).trans_le P2)
  have lg2 : log (2:ℝ)≤1 := (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by norm_num)
  have d7 : (D N)^(-7*B N)≤1 :=
    rpow_le_one_of_one_le_of_nonpos geo.1 (by linarith only [sched.2.2.2.2.1])
  have Hcap : H N≤(D N)^2 := by
    unfold H
    rw [pow_two]
    have root : (D N)^(1/3:ℝ)≤D N :=
      (rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (1/3:ℝ)≤1)).trans_eq (rpow_one _)
    exact mul_le_mul root geo.2.2.2.2 (zero_le_one.trans geo.2.1) Dp.le
  have hlog : log (h:ℝ)≤(D N)^2 := by
    have npos : 0<N := hp.trans_le hN
    have logEq : log (N:ℝ)=D N*lam N := by
      unfold D
      field_simp [((zero_lt_one.trans_le geo.2.1).ne')]
    rw [pow_two]
    exact (log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hN)).trans
      (logEq ▸ mul_le_mul_of_nonneg_left geo.2.2.2.2 Dp.le)
  have hsmall : log (h:ℝ)≤(P:ℝ)/8 := by
    have calc1 := enough.trans d7
    rw [neg_mul,exp_neg,←div_eq_mul_inv] at calc1
    have mul1 := (div_le_iff₀ (exp_pos (η*H N))).mp calc1
    have pcap := mul1.trans (by simpa only [one_mul] using exponent)
    have same : (D N)^(2:ℝ)=(D N)^(2:ℕ) := by
      rw [←rpow_natCast]; norm_num
    change 8*(D N)^(2:ℝ)≤(P:ℝ) at pcap
    rw [same] at pcap
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mpr
      ((mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ)≤8)).trans pcap))
  let J := CompleteBandMoment.allowed P h
  let d := exp (-(966/1000:ℝ)*H N)
  let logP := log ((2*P:ℕ):ℝ)
  have logPp : 0<logP := log_pos (Nat.one_lt_cast.mpr (by omega : 1<2*P))
  have cardinal : (P:ℝ)/(8*logP)≤J.card := by
    change (P:ℝ)/(8*logP)≤(CompleteBandMoment.allowed P h).card
    rw [CompleteBandMoment.allowedEq]
    exact pop P ((le_max_right _ _).trans MP) h hp hsmall
  have point (p : ℕ) (hpJ : p∈J) : d≤FixedContentBand.dens e' ⌊X⌋₊ p := by
    have pp := (mem_filter.mp (mem_filter.mp hpJ).1).2.pos
    have pcap := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hpJ).1).1).2.trans hi
    have y1 : (1:ℝ)≤((2^e':ℕ):ℝ) := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    have floor : X/2≤(⌊X⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one X,X2]
    have crop : X/(2*(((2^e':ℕ):ℝ)^(256:ℝ)))≤(⌊X⌋₊:ℝ) :=
      (div_le_div_of_nonneg_left (zero_le_two.trans X2) (by norm_num : (0:ℝ)<2)
        (le_mul_of_one_le_right (by norm_num : (0:ℝ)≤2) (one_le_rpow y1 (by norm_num)))).trans floor
    exact (axis.cropped ⌊X⌋₊ p pp pcap crop (Nat.floor_le (zero_le_two.trans X2))).2.2.2.2
  have lower : d/(16*logP)≤ref o.ask ⌊X⌋₊ h := by
    have bound (p : ℕ) (hpJ : p∈J) : d/(2*(P:ℝ))≤FixedContentBand.dens e' ⌊X⌋₊ p/(p:ℝ) := by
      have mem := mem_filter.mp (mem_filter.mp hpJ).1
      have hcap : (p:ℝ)≤((2*P:ℕ):ℝ) := Nat.cast_le.mpr (mem_Ioc.mp mem.1).2
      exact (div_le_div_of_nonneg_left (exp_pos _).le (Nat.cast_pos.mpr mem.2.pos)
        (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hcap)).trans
          (div_le_div_of_nonneg_right (point p hpJ) (Nat.cast_nonneg _))
    have b := sum_le_sum (s:=J) bound
    rw [sum_const,nsmul_eq_mul] at b
    have z := mul_le_mul_of_nonneg_right cardinal (div_nonneg (exp_pos (-(966/1000:ℝ)*H N)).le (show 0≤2*(P:ℝ) by positivity))
    change d/(16*logP)≤∑p∈J,1*FixedContentBand.dens e' ⌊X⌋₊ p/(p:ℝ)
    simp only [one_mul]
    exact (show d/(16*logP)=(P:ℝ)/(8*logP)*(d/(2*(P:ℝ))) by field_simp [Ppos.ne',logPp.ne']; ring).le.trans
      (z.trans b)
  have logBound : logP≤(K+1)*H N := by
    unfold logP
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) Ppos.ne']
    linarith only [cap,lg2,H1]
  have charged : 16*logP≤exp ((34/1000:ℝ)*H N) := by
    have p0 := ratio.trans d7
    rw [neg_mul,exp_neg,←div_eq_mul_inv] at p0
    have rhs := (div_le_iff₀ (exp_pos ((34/1000:ℝ)*H N))).mp p0
    have a := mul_le_mul_of_nonneg_left
      (logBound.trans (mul_le_mul_of_nonneg_left Hcap (by linarith only [K0]))) (by norm_num : (0:ℝ)≤16)
    have same : (D N)^(2:ℝ)=(D N)^(2:ℕ) := by rw [←rpow_natCast]; norm_num
    change 16*(K+1)*(D N)^(2:ℝ)≤1*exp ((34/1000:ℝ)*H N) at rhs
    rw [same,one_mul] at rhs
    exact (a.trans_eq (by ring)).trans rhs
  have left : exp (-H N)≤d/(16*logP) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) logPp)).mpr
    refine (mul_le_mul_of_nonneg_left charged (exp_pos _).le).trans_eq ?_
    unfold d
    rw [←exp_add]
    congr 1
    ring
  exact left.trans lower

end RetimedWideOctaveReferenceCm

#print axioms RetimedWideOctaveReferenceCm.lower
