/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CoppersmithUnaryPeeling

@[expose] public section

/-! Contract wide auxiliary descent to the algebraic base while its
rational leaves use the upper endpoint of the narrow ladder. -/
noncomputable section
namespace RetimedWideGeometryCm

open Real

set_option maxHeartbeats 3800000
set_option maxRecDepth 19500

def rationalCap : ℝ := 1029/1000
def sourceCap : ℝ := 1024
def degreeRate (B : ℝ) := 3*B/2
def rationalLoss (B : ℝ) := 1/(3*degreeRate B*rationalCap)
def denominator (B ε : ℝ) := 3*(B-rationalLoss B-ε)
def innerWidth (B ε P : ℝ) := (P+B+ε)/2
def rawChild (B ε P : ℝ) := (1/degreeRate B+degreeRate B*innerWidth B ε P)/denominator B ε
def child (B ε P : ℝ) := max B (rawChild B ε P)
def sourceChild (B ε : ℝ) :=
  (1/degreeRate B+degreeRate B*(sourceCap+B+ε)/2)/(denominator B ε-degreeRate B/2)
def sourceWidth (B ε : ℝ) := (sourceCap+sourceChild B ε+B+ε)/2

theorem bounds {B ε : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (eps0 : 0 ≤ ε) (epsHi : ε ≤ 1/10000) :
    0 < degreeRate B ∧ 0 < denominator B ε ∧
      0 ≤ degreeRate B/(2*denominator B ε) ∧ degreeRate B/(2*denominator B ε) ≤ 2/5 ∧
      rawChild B ε B ≤ B-1/1000 ∧ 0 < sourceChild B ε ∧ sourceChild B ε < sourceCap := by
  have Bp : 0 < B := (by norm_num : (0:ℝ)<95/100).trans_le lo
  have dp : 0 < degreeRate B := by unfold degreeRate; positivity
  have dLo : (57/40:ℝ) ≤ degreeRate B := by unfold degreeRate; linarith only [lo]
  have dHi : degreeRate B ≤ (36/25:ℝ) := by unfold degreeRate; linarith only [hi]
  have loss : rationalLoss B ≤ (1/4:ℝ) := by
    unfold rationalLoss rationalCap
    apply (div_le_iff₀ (by positivity : 0 < 3*degreeRate B*(1029/1000:ℝ))).mpr
    linarith only [dLo]
  have denLo : (209/100:ℝ) ≤ denominator B ε := by unfold denominator; linarith only [lo,loss,epsHi]
  have denPos : 0 < denominator B ε := (by norm_num : (0:ℝ)<209/100).trans_le denLo
  have lossPos : 0 ≤ rationalLoss B := by unfold rationalLoss rationalCap; positivity
  have denHi : denominator B ε ≤ 3 := by unfold denominator; linarith only [hi,lossPos,eps0]
  have slope : degreeRate B/(2*denominator B ε) ≤ 2/5 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*denominator B ε)).mpr
    linarith only [denLo,dHi]
  have identity : B*denominator B ε - (1/degreeRate B+degreeRate B*innerWidth B ε B) =
      (3/2)*B^2 - (2/(3*B)) - (2/(3*rationalCap)) - (15/4)*B*ε := by
    unfold denominator rationalLoss degreeRate innerWidth
    field_simp [Bp.ne', show rationalCap ≠ 0 by norm_num [rationalCap]]
    ring
  have square : (95/100:ℝ)^2 ≤ B^2 := pow_le_pow_left₀ (by norm_num) lo 2
  have inverse : 2/(3*B) ≤ 2/(3*(95/100:ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [lo])
  have slack : (3/1000:ℝ) ≤ B*denominator B ε - (1/degreeRate B+degreeRate B*innerWidth B ε B) := by
    rw [identity]
    have extra := mul_le_mul hi epsHi eps0 (by norm_num : (0:ℝ) ≤ 24/25)
    unfold rationalCap
    linarith only [square,inverse,extra]
  have floor : rawChild B ε B ≤ B-1/1000 := by
    unfold rawChild
    apply (div_le_iff₀ denPos).mpr
    linarith only [slack,denHi]
  have sd : (13/10:ℝ) ≤ denominator B ε-degreeRate B/2 := by linarith only [denLo,dHi]
  have sdPos : 0 < denominator B ε-degreeRate B/2 := (by norm_num : (0:ℝ)<13/10).trans_le sd
  have inv : 1/degreeRate B ≤ 1 := by
    apply (div_le_iff₀ dp).mpr
    linarith only [dLo]
  have src : (sourceCap+B+ε)/2 ≤ 513 := by
    unfold sourceCap
    linarith only [hi,epsHi]
  have srcPos : 0 < (sourceCap+B+ε)/2 := by unfold sourceCap; positivity
  have srcBound : 1/degreeRate B+degreeRate B*(sourceCap+B+ε)/2 ≤ 740 := by
    have p := mul_le_mul dHi src srcPos.le (by norm_num : (0:ℝ)≤36/25)
    linarith only [inv,p]
  have realSource : sourceChild B ε < sourceCap := by
    unfold sourceChild
    apply (div_lt_iff₀ sdPos).mpr
    unfold sourceCap
    unfold sourceCap at srcBound
    linarith only [srcBound,sd]
  refine ⟨dp,denPos,by positivity,slope,floor,?_,realSource⟩
  unfold sourceChild
  rw [mul_div_assoc]
  exact div_pos (add_pos_of_pos_of_nonneg (one_div_pos.mpr dp) (mul_nonneg dp.le srcPos.le)) sdPos

theorem contraction {B ε P : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (eps0 : 0 ≤ ε) (epsHi : ε ≤ 1/10000) (above : B ≤ P) :
    0 ≤ child B ε P-B ∧ child B ε P-B ≤ (2/5)*(P-B) := by
  obtain ⟨_, den, slope0, slope, terminal, _, _⟩ := bounds lo hi eps0 epsHi
  have identity : rawChild B ε P = rawChild B ε B + (degreeRate B/(2*denominator B ε))*(P-B) := by
    unfold rawChild innerWidth
    field_simp [den.ne']
    ring
  have delta := mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr above)
  refine ⟨sub_nonneg.mpr (le_max_left _ _),?_⟩
  unfold child
  rw [sub_le_iff_le_add]
  exact max_le (by linarith only [mul_nonneg (by norm_num : (0:ℝ)≤2/5) (sub_nonneg.mpr above)])
    (by rw [identity]; linarith only [terminal,delta])

theorem inner_paid {B ε P : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (eps0 : 0 ≤ ε) (epsHi : ε ≤ 1/10000) :
    (1/degreeRate B+degreeRate B*innerWidth B ε P)/(3*child B ε P) +
      rationalLoss B ≤ B-ε := by
  have den := (bounds lo hi eps0 epsHi).2.1
  have cp : 0 < child B ε P := (by linarith only [lo] : 0 < B).trans_le (le_max_left _ _)
  have scale : 1/degreeRate B+degreeRate B*innerWidth B ε P ≤ child B ε P * denominator B ε :=
    (div_le_iff₀ den).mp (le_max_right B (rawChild B ε P))
  have pay : (1/degreeRate B+degreeRate B*innerWidth B ε P)/(3*child B ε P) ≤ B-rationalLoss B-ε := by
    apply (div_le_iff₀ (by positivity : 0 < 3*child B ε P)).mpr
    have factors : (B-rationalLoss B-ε)*(3*child B ε P) =
        child B ε P * denominator B ε := by unfold denominator; ring
    exact scale.trans_eq factors.symm
  linarith only [pay]

theorem source_paid {B ε : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (eps0 : 0 ≤ ε) (epsHi : ε ≤ 1/10000) :
    (1/degreeRate B+degreeRate B*sourceWidth B ε)/(3*sourceChild B ε) +
      rationalLoss B = B-ε := by
  obtain ⟨dp, den, _, rate, _, src, _⟩ := bounds lo hi eps0 epsHi
  have sd : 0 < denominator B ε - degreeRate B/2 := by
    have h := (div_le_iff₀ (by positivity : 0 < 2*denominator B ε)).mp rate
    linarith only [h,den]
  have exactSource : sourceChild B ε * (denominator B ε - degreeRate B/2) =
      1/degreeRate B+degreeRate B*(sourceCap+B+ε)/2 :=
    div_mul_cancel₀ _ sd.ne'
  have paid : (1/degreeRate B+degreeRate B*sourceWidth B ε)/(3*sourceChild B ε) =
      B-rationalLoss B-ε := by
    apply (div_eq_iff (by positivity : (3*sourceChild B ε) ≠ 0)).mpr
    unfold sourceWidth
    unfold denominator at exactSource
    nlinarith only [exactSource]
  linarith only [paid]

def iter (B ε : ℝ) : ℕ → ℝ → ℝ
  | 0, P => P
  | n+1, P => child B ε (iter B ε n P)

theorem iter_bound {B ε P : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (eps0 : 0 ≤ ε) (epsHi : ε ≤ 1/10000) (above : B ≤ P) (n : ℕ) :
    B ≤ iter B ε n P ∧ iter B ε n P-B ≤ (2/5:ℝ)^n*(P-B) := by
  induction n with
  | zero => simpa [iter] using above
  | succ n ih =>
    have next := contraction lo hi eps0 epsHi ih.1
    refine ⟨le_max_left _ _,next.2.trans ?_⟩
    rw [pow_succ, mul_comm ((2/5:ℝ)^n), mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 (by norm_num)

theorem terminal {B ε : ℝ} (lo : 95/100 ≤ B) (hi : B ≤ 24/25)
    (eps0 : 0 ≤ ε) (epsHi : ε ≤ 1/10000) :
    iter B ε 25 (max B (sourceChild B ε)) = B := by
  let P := max B (sourceChild B ε)
  have Pcap : P ≤ 1024 := max_le (hi.trans (by norm_num)) (bounds lo hi eps0 epsHi).2.2.2.2.2.2.le
  have h := iter_bound lo hi eps0 epsHi (show B ≤ P from le_max_left _ _) 24
  have remaining : iter B ε 24 P-B ≤ 1/1000 := by
    apply h.2.trans
    apply (mul_le_mul_of_nonneg_left (show P-B ≤ 1024 by linarith only [Pcap,lo])
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 2/5) _)).trans
    norm_num
  have bs := bounds lo hi eps0 epsHi
  have den := bs.2.1
  have identity : rawChild B ε (iter B ε 24 P) =
      rawChild B ε B + (degreeRate B/(2*denominator B ε))*(iter B ε 24 P-B) := by
    unfold rawChild innerWidth
    field_simp [den.ne']
    ring
  have last := mul_le_mul bs.2.2.2.1 remaining (sub_nonneg.mpr h.1)
    (by norm_num : (0:ℝ)≤2/5)
  change max B (rawChild B ε (iter B ε 24 P)) = B
  rw [identity]
  exact max_eq_left (by linarith only [bs.2.2.2.2.1,last])

end RetimedWideGeometryCm

#print axioms RetimedWideGeometryCm.inner_paid
#print axioms RetimedWideGeometryCm.source_paid
#print axioms RetimedWideGeometryCm.terminal
