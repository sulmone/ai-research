/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedRationalScaleCm
public import MainMarkedRationalProfileCm

@[expose] public section

/-! The actual phase-pruned numerator count retains at least half
of the smooth numerators and pays the cell allowance. -/
noncomputable section
namespace MainMarkedRationalDeletionCm

open Filter Finset Real IntegerInputScales FifthIncoming
open FifthOwnRationalPopulation (nums rationalCutoff timeTop)
open Wave3GPrivateTenMainInputs (fieldHeight width)
open MainRetimedCutRecurrenceCm (base)
open FifthWindowCase (topBits)

set_option autoImplicit false
set_option maxRecDepth 27500
set_option maxHeartbeats 5500000

private theorem denominator_card (q V : ℕ) : (childDenominatorsAt q V).card≤V := by
  have sub : childDenominatorsAt q V ⊆ Ioc 0 V := by
    intro v hv
    have d := (mem_filter.mp hv).1
    exact mem_Ioc.mpr ⟨(denominatorData d).1.pos,denominatorLe d⟩
  simpa only [Nat.card_Ioc,Nat.sub_zero] using card_le_card sub

theorem reached (rh : RiemannHypothesis) {B : ℚ} (lo : (9508/10000:ℝ)≤B) :
    ∀ᶠ N : ℕ in atTop, ∀ e q : ℕ, base N B≤e → e≤topBits N → q.Prime →
      LatePrivateCutoffs.units B N<q →
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      let A := childNumerators q y M V
      ((nums y M V 1).card:ℝ) ≤ 2*A.card ∧
      (numeratorEnd M V:ℝ)*exp (-(4*H N)) ≤ 2*A.card := by
  filter_upwards [MainMarkedRationalScaleCm.relative rh lo,MainMarkedRationalProfileCm.reached lo 32,
    timeTop.eventually_ge_atTop 10000] with N price profile time
  intro e q elo ehi prime cutoff M V y A
  obtain ⟨wide,geo⟩ := profile e q elo ehi cutoff
  let D := childDenominatorsAt q V
  let X := numeratorEnd M V
  let r := (1/4096:ℝ)*exp (-((6/10000:ℝ)*H N))
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr prime.pos
  have mp : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le geo.height)
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le wide)
  have xp : 0<(X:ℝ) := Nat.cast_pos.mpr geo.positiveX
  have h := price e q elo ehi prime cutoff
  change ((V:ℝ)^2/q)*r ≤ (A.card:ℝ)*D.card/((q:ℝ)*M) at h
  have hp := (le_div_iff₀ (mul_pos qp mp)).mp h
  have whole : (M:ℝ)*V*r≤A.card := by
    apply (mul_le_mul_iff_right₀ vp).mp
    have hd := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (denominator_card q V)) (Nat.cast_nonneg (α:=ℝ) A.card)
    have eq : ((V:ℝ)^2/q*r)*(q*M)=(M:ℝ)*V*r*V := by field_simp [qp.ne']
    rw [eq] at hp
    simpa only [mul_comm (V:ℝ)] using hp.trans hd
  have xmax : (X:ℝ)≤(M:ℝ)*V := by dsimp only [X,numeratorEnd]; exact_mod_cast Nat.div_le_self (M*V) 8
  have abs : (X:ℝ)*r≤A.card := (mul_le_mul_of_nonneg_right xmax (by dsimp only [r]; positivity)).trans whole
  have log2 : log 2≤1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have log4096 : log 4096≤12 := by rw [show (4096:ℝ)=2^12 by norm_num,log_pow]; norm_num; linarith only [log2]
  have qr : 4096*exp ((6/10000:ℝ)*H N)≤(q:ℝ) := by
    apply (log_le_log_iff (by positivity) qp).mp
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
    linarith only [geo.logq,time,log4096]
  have inv : 1/(q:ℝ)≤r := by
    dsimp only [r]
    rw [exp_neg,←one_div,one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) qr
  have deletion : ((nums y M V 1).card:ℝ)≤(A.card:ℝ)+((X/q:ℕ):ℝ) := by
    exact_mod_cast MainInternalRational.deleteOne q y M V prime
  have drop : ((X/q:ℕ):ℝ)≤(A.card:ℝ) := by
    apply Nat.cast_div_le.trans _
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left inv xp.le).trans abs
  have slack : exp (-(4*H N))≤r := by
    have eq : (1/4096:ℝ)=exp (-log 4096) := by rw [one_div,exp_neg,exp_log (by norm_num)]
    dsimp only [r]
    rw [eq,←exp_add]
    apply exp_le_exp.mpr
    linarith only [log4096,time]
  exact ⟨by linarith only [deletion,drop],(mul_le_mul_of_nonneg_left slack xp.le).trans (abs.trans (by
    linarith only [Nat.cast_nonneg (α:=ℝ) A.card] : (A.card:ℝ)≤2*A.card))⟩

end MainMarkedRationalDeletionCm

#print axioms MainMarkedRationalDeletionCm.reached
