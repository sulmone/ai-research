/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideGeometryCm
public import Stage2RelaxedCarrier
public import LatePrivateCutoffs
import all LatePrivateCutoffs

@[expose] public section

/-! Instantiate the relaxed rational carrier bound on the wide source. -/
noncomputable section
namespace RetimedWideCarrierCm

open Real Filter IntegerInputScales AuxiliaryPrintedScales FifthOwnRationalPopulation
open RetimedWideGeometryCm
open Stage2RelaxedCarrier (relaxed_carrier_concentration)
open scoped Topology

set_option maxRecDepth 24000
set_option maxHeartbeats 6300000

private theorem loss_bound {B : ℝ} (lo : 95/100 ≤ B) :
    1/degreeRate B/(3*rationalCap) ≤ 1/4 := by
  have d : (57/40:ℝ) ≤ degreeRate B := by unfold degreeRate; linarith only [lo]
  have dp : 0 < degreeRate B := (by norm_num : (0:ℝ)<57/40).trans_le d
  rw [div_div]
  unfold rationalCap
  apply (div_le_iff₀ (by positivity : 0 < degreeRate B*(3*(1029/1000:ℝ)))).mpr
  linarith only [d]

theorem source (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {B ε : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25) (eps0 : 0 ≤ ε) (epsHi : ε ≤ 1/10000) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, 0 < p → p ≤ alphabet (83/100) sourceCap N →
      let M := height (degreeRate B) N
      let V := alphabet (degreeRate B) (sourceWidth B ε) N
      let y := alphabet (degreeRate B) rationalCap N
      AuxiliaryOriginalMoment.avg 1 M (AuxiliaryActualRationalLaw.failures 1 p y M V) ≤
        16*exp (-((1/2:ℝ)*H N)) := by
  obtain ⟨dp, _, _, _, _, sp, _⟩ := bounds lo hi eps0 epsHi
  have Bp : 0 < B := (by norm_num : (0:ℝ) < 95/100).trans_le lo
  have wp : 0 < sourceWidth B ε := by unfold sourceWidth sourceCap; positivity
  have rate : (1/2:ℝ) < 2*sourceWidth B ε-(sourceCap+1/100) -
      1/degreeRate B/(3*rationalCap)-1/100 := by
    unfold sourceWidth
    linarith only [lo,eps0,sp,loss_bound lo]
  have count := relaxed_carrier_concentration rh grh
    (d:=degreeRate B) (W:=sourceWidth B ε) (dA:=degreeRate B) (A:=rationalCap)
    (dP:=83/100) (P:=sourceCap) (dQ:=degreeRate B) (Q:=1/2)
    (dUpper:=degreeRate B) (Upper:=B) (Z:=sourceCap+1/100) (ε:=1/100) (τ:=1/2)
    dp wp dp (by norm_num [rationalCap]) (by norm_num) (by norm_num [sourceCap]) dp (by norm_num) dp Bp
    (by norm_num) (by norm_num) ((loss_bound lo).trans_lt (by norm_num)) rate
  filter_upwards [count,
    (alphabetScale (83/100) sourceCap (by norm_num) (by norm_num [sourceCap])).eventually
      (Iio_mem_nhds (show sourceCap < sourceCap+1/100 by linarith)), timeTop.eventually_gt_atTop 0]
    with N result large Hp
  intro p pp top M V y
  have logCap := ((div_lt_iff₀ Hp).mp large).le
  have pLog := (log_le_log (Nat.cast_pos.mpr pp) (Nat.cast_le.mpr top)).trans logCap
  exact result 1 p pp (Nat.coprime_one_right _) top (Nat.one_le_pow _ _ (by decide)) (Or.inl rfl)
    (by simpa only [Nat.cast_one,log_one,add_zero] using pLog)

theorem internal (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {B : ℚ} {ε P : ℝ} (lo : (95/100:ℝ) ≤ B) (eps0 : 0 ≤ ε) (parent : (B:ℝ) ≤ P) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, ∀ prime : q.Prime, LatePrivateCutoffs.units B N < q →
      q ≤ alphabet (degreeRate B) P N →
      let M := height (degreeRate B) N
      let V := alphabet (degreeRate B) (innerWidth B ε P) N
      let y := alphabet (degreeRate B) rationalCap N
      let _ : NeZero q := ⟨prime.ne_zero⟩
      AuxiliaryOriginalMoment.avg q M (AuxiliaryActualRationalLaw.failures q 1 y M V) ≤
        16*exp (-((1/2:ℝ)*H N)) := by
  have Bp : (0:ℝ) < B := (by norm_num : (0:ℝ) < 95/100).trans_le lo
  have Pp := Bp.trans_le parent
  have dp : 0 < degreeRate B := by unfold degreeRate; positivity
  have wp : 0 < innerWidth B ε P := by unfold innerWidth; positivity
  have rate : (1/2:ℝ) < 2*innerWidth B ε P-(P+1/100) -
      1/degreeRate B/(3*rationalCap)-1/100 := by
    unfold innerWidth
    linarith only [lo,eps0,loss_bound lo]
  have count := relaxed_carrier_concentration rh grh
    (d:=degreeRate B) (W:=innerWidth B ε P) (dA:=degreeRate B) (A:=rationalCap)
    (dP:=degreeRate B) (P:=B) (dQ:=degreeRate B) (Q:=9/10)
    (dUpper:=degreeRate B) (Upper:=P) (Z:=P+1/100) (ε:=1/100) (τ:=1/2)
    dp wp dp (by norm_num [rationalCap]) dp Bp dp (by norm_num) dp Pp
    (by norm_num) (by norm_num) ((loss_bound lo).trans_lt (by norm_num)) rate
  filter_upwards [count,
    (alphabetScale (degreeRate B) P dp Pp).eventually
      (Iio_mem_nhds (show P < P+1/100 by linarith)),
    (alphabetScale (degreeRate B) (9/10) dp (by norm_num)).eventually
      (Iio_mem_nhds (show (9/10:ℝ) < 93/100 by norm_num)),
    (LatePrivateCutoffs.units_limit Bp).eventually (Ioi_mem_nhds (show (93/100:ℝ) < B by linarith only [lo])),
    timeTop.eventually_gt_atTop 0] with N result large alpha units Hp
  intro q prime above top M V y
  let _ : NeZero q := ⟨prime.ne_zero⟩
  have logCap := ((div_lt_iff₀ Hp).mp large).le
  have qLog := (log_le_log (Nat.cast_pos.mpr prime.pos) (Nat.cast_le.mpr top)).trans logCap
  have a0 : 0 < (alphabet (degreeRate B) (9/10) N : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have u0 : 0 < (LatePrivateCutoffs.units B N : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have lowerUnits : alphabet (degreeRate B) (9/10) N ≤ LatePrivateCutoffs.units B N :=
    Nat.cast_le.mp ((log_lt_log_iff a0 u0).mp
      (((div_lt_iff₀ Hp).mp alpha).trans ((lt_div_iff₀ Hp).mp units))).le
  have lower := lowerUnits.trans above.le
  exact result q 1 (by decide) (Nat.coprime_one_left q) (Nat.one_le_pow _ _ (by decide)) top
    (Or.inr ⟨prime, lower⟩) (by simpa only [Nat.cast_one,log_one,zero_add] using qLog)

end RetimedWideCarrierCm

#print axioms RetimedWideCarrierCm.source
#print axioms RetimedWideCarrierCm.internal
