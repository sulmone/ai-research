/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GProjectedBadMass
public import AuxiliaryActualRootLaw
public import OriginalMainProxyRadial
public import OriginalUniformSignedScales
import all AuxiliaryActualRootLaw
import all OriginalMainProxyRadial
import all OriginalUniformSignedScales

@[expose] public section

noncomputable section
namespace Wave3GProjectedTailPrice

open Filter Real IntegerInputScales OriginalUniformSignedScales GaussianFibres GaussianSlice
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open scoped Classical Topology
set_option maxHeartbeats 2100000

/-- The projected spectral margin pays flatness, the scalar exceptional
strip, and the signed-grid omitted mass. This calculation uses the actual
projected width and the full stripped two-point period. -/
theorem price : ∀ᶠ N : ℕ in atTop,
    ∀ (h k e : ℕ) (_ : 0<h) (_ : 0<k) (T center τ : ℝ) (_ : 0<T) (_ : 0<τ),
    let Y := levelY e
    let J := (N.size:ℝ)
    let X := 8*J^11*T
    let R := 4*J^11
    let b := X/(((2^e:ℕ):ℝ)^(256:ℝ))
    let lo := OriginalMainProxyRadial.threshold N X
    (1/2:ℝ)*H N≤Y → |center|≤X/2 → log τ ≥-4*H N →
    (workScale N+rootScale N*Y)/10≤15*log X-33*log ((h*k:ℕ):ℝ) →
    exp ((L N)^16)≤X ∧ 2≤X ∧ |center|+R*T≤X ∧
    exp (4*(L N)^16)*(h:ℝ)≤T ∧ lo/T≤exp (-((L N)^16/2)) ∧
    (L N)^12/20000≤Real.pi*R^2/2 ∧
    thetaError (T/h)≤1/2 ∧ thetaError (1*T/(h*k:ℕ))≤1/2 ∧ thetaError (τ*T/(h*k:ℕ))≤1/2 ∧
    32*tail R+8*((h*k:ℕ)+2*(2*b))/T≤exp (-(100*H N)) := by
  filter_upwards [OriginalMainProxyRadial.sizePrice,IntegerInputScales.schedule 2,
    AuxiliaryActualRootLaw.wide 1 zero_lt_one,scaleTop.eventually_ge_atTop 20000,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N size sched wide scale jbig
  intro h k e hp kp T center τ Tp τp Y J X R b lo Ylow centerCap sine spectral
  let Λ := (L N)^16
  have L1 : 1≤L N := (by norm_num : (1:ℝ)≤16).trans sched.2.1
  have L16 : 16≤L N := sched.2.1
  have ΛH := sched.2.2.2.2.2.2.1
  have LΛ : (L N)^2≤Λ := pow_le_pow_right₀ L1 (by decide)
  have Λ1 : 1≤Λ := one_le_pow₀ L1
  have H1 : 1≤H N := Λ1.trans ΛH
  have H0 : 0≤H N := zero_le_one.trans H1
  have H16 : 16≤H N := by nlinarith only [L16,LΛ,ΛH]
  have Y0 : 0≤Y := (mul_nonneg (by norm_num) H0).trans Ylow
  have m1 : (1:ℝ)≤((h*k:ℕ):ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos hp kp)
  have mp : 0<((h*k:ℕ):ℝ) := zero_lt_one.trans_le m1
  have hpos : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have J64 : 64≤J := Nat.cast_le.mpr jbig
  have J1 : 1≤J := (by norm_num : (1:ℝ)≤64).trans J64
  have Jp : 0<J := zero_lt_one.trans_le J1
  have scalePos : 0<8*J^11 := by positivity
  have Xp : 0<X := mul_pos scalePos Tp
  have logJ : log J≤3*L N := (log_le_log Jp size).trans_eq (log_exp _)
  have Hpaid : log (8*J^11)≤H N := by
    rw [log_mul (by norm_num) (pow_pos Jp _).ne',log_pow]
    have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
    have L3 : (L N)^3≤Λ := pow_le_pow_right₀ L1 (by decide)
    change Λ≤H N at ΛH
    norm_num only [Nat.cast_ofNat]
    nlinarith only [lg,logJ,L3,ΛH,L16,
      mul_nonneg (sub_nonneg.mpr L16) (sq_nonneg (L N)),
      mul_nonneg (sub_nonneg.mpr L16) (zero_le_one.trans L1)]
  have Wlarge : 20000*H N≤workScale N := mul_le_mul_of_nonneg_right scale H0
  have aY : 0≤rootScale N*Y := mul_nonneg (by linarith only [scale]) Y0
  have XL : 130*H N≤log X := by linarith only [Wlarge,spectral,aY,log_nonneg m1,H1]
  have XΛ : exp Λ≤X := (exp_le_exp.mpr (ΛH.trans (by linarith only [XL,H1]))).trans_eq (exp_log Xp)
  have X2 : 2≤X := (show (2:ℝ)≤exp Λ by linarith only [Λ1,add_one_le_exp Λ]).trans XΛ
  have xcover : |center|+R*T≤X := by dsimp only [R,X] at centerCap ⊢;linarith only [centerCap]
  have logX := log_mul scalePos.ne' Tp.ne'
  change log X=log (8*J^11)+log T at logX
  have paid : 120*H N+log ((h*k:ℕ):ℝ)≤log T := by
    linarith only [spectral,Wlarge,aY,Hpaid,logX,log_nonneg m1,H1]
  have mw : exp (120*H N)*((h*k:ℕ):ℝ)≤T := by
    apply (log_le_log_iff (mul_pos (exp_pos _) mp) Tp).mp
    rwa [log_mul (exp_pos _).ne' mp.ne',log_exp]
  have hm : (h:ℝ)≤((h*k:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_right h kp)
  have hMesh : exp (4*Λ)*(h:ℝ)≤T :=
    (mul_le_mul (exp_le_exp.mpr (by linarith only [ΛH,H1])) hm hpos.le (exp_pos _).le).trans mw
  have trim : lo/T≤exp (-(Λ/2)) := by
    have pref : log (32*J^11)≤Λ/2 := by
      rw [log_mul (by norm_num) (pow_pos Jp _).ne',log_pow]
      have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
      have L3 : (L N)^3≤Λ := pow_le_pow_right₀ L1 (by decide)
      nlinarith only [lg,logJ,L3,L16,mul_nonneg (sub_nonneg.mpr L16) (sq_nonneg (L N))]
    have raw : lo/T=(32*J^11)*exp (-Λ) := by
      dsimp only [lo,OriginalMainProxyRadial.threshold,X,Λ]
      field_simp [Tp.ne']
      ring
    rw [raw,←exp_log (show 0<32*J^11 by positivity),←exp_add]
    exact exp_le_exp.mpr (by linarith only [pref])
  have HJ : H N≤J := by
    have w : H N≤sqrt J := by simpa only [one_mul] using wide
    exact w.trans ((sqrt_le_iff.mpr ⟨Jp.le,le_self_pow₀ J1 (by decide : (2:ℕ)≠0)⟩))
  have rad : 120*H N≤Real.pi*R^2/2 := by
    have pi : 3≤Real.pi := Real.pi_gt_three.le
    have Jpow : 64*J≤J^22 := by
      have half : J^2≤J^22 := pow_le_pow_right₀ J1 (by decide)
      exact (mul_le_mul_of_nonneg_right J64 Jp.le).trans (by simpa only [pow_two] using half)
    have a := mul_le_mul_of_nonneg_right pi (pow_nonneg Jp.le 22)
    dsimp only [R]
    rw [mul_pow,←pow_mul]
    norm_num only [show 11*2=22 by decide,Nat.reducePow]
    nlinarith only [HJ,Jpow,a,Jp.le]
  have Rpaid : (L N)^12/20000≤Real.pi*R^2/2 := by
    have l : (L N)^12≤Λ := pow_le_pow_right₀ L1 (by decide)
    linarith only [rad,l,ΛH,H1]
  have mesh2 : 2≤T/((h*k:ℕ):ℝ) := by
    apply (le_div_iff₀ mp).mpr
    exact (mul_le_mul_of_nonneg_right
      (show 2≤exp (120*H N) by linarith only [add_one_le_exp (120*H N),H1]) mp.le).trans mw
  have hf : thetaError (T/h)≤1/2 :=
    (thetaErrorAntitone (by norm_num : (0:ℝ)<2)
      (mesh2.trans (div_le_div_of_nonneg_left Tp.le hpos hm))).trans GaussianContent.flatTwo
  have mf : thetaError (1*T/(h*k:ℕ))≤1/2 := by
    rw [one_mul]
    exact (thetaErrorAntitone (by norm_num : (0:ℝ)<2) mesh2).trans GaussianContent.flatTwo
  have aMesh : 2≤τ*T/((h*k:ℕ):ℝ) := by
    have τLower : exp (-4*H N)≤τ := (exp_le_exp.mpr sine).trans_eq (exp_log τp)
    apply (le_div_iff₀ mp).mpr
    have h := mul_le_mul τLower mw (mul_nonneg (exp_pos _).le mp.le) τp.le
    rw [←mul_assoc,←exp_add,show -4*H N+120*H N=116*H N by ring] at h
    exact (mul_le_mul_of_nonneg_right
      (show 2≤exp (116*H N) by linarith only [add_one_le_exp (116*H N),H1]) mp.le).trans h
  have af : thetaError (τ*T/(h*k:ℕ))≤1/2 :=
    (thetaErrorAntitone (by norm_num : (0:ℝ)<2) aMesh).trans GaussianContent.flatTwo
  have rtail : tail R≤exp (-(120*H N)) := exp_le_exp.mpr (by linarith only [rad])
  have mTail : ((h*k:ℕ):ℝ)/T≤exp (-(120*H N)) := by
    rw [exp_neg,←one_div]
    apply (div_le_div_iff₀ Tp (exp_pos _)).mpr
    linarith only [mw]
  have bTail : b/T≤exp (-(120*H N)) := by
    have y0 : (0:ℝ)<((2^e:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have eq : b/T=exp (log (8*J^11)-256*Y) := by
      dsimp only [b,X,levelY,Y]
      rw [exp_sub,exp_log scalePos,rpow_def_of_pos y0,mul_comm 256 (log ((2^e:ℕ):ℝ))]
      field_simp [Tp.ne']
    rw [eq]
    exact exp_le_exp.mpr (by linarith only [Hpaid,Ylow,H1])
  have tb : 32*tail R+8*(((h*k:ℕ):ℝ)+2*(2*b))/T≤72*exp (-(120*H N)) := by
    rw [mul_div_assoc,add_div]
    have zz : 2*(2*b)/T=4*(b/T) := by ring
    rw [zz]
    linarith only [rtail,mTail,bTail]
  have paidTail : 72*exp (-(120*H N))≤exp (-(100*H N)) := by
    rw [←exp_log (by norm_num : (0:ℝ)<72),←exp_add]
    exact exp_le_exp.mpr (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<72),H16])
  exact ⟨XΛ,X2,xcover,hMesh,trim,Rpaid,hf,mf,af,tb.trans paidTail⟩

end Wave3GProjectedTailPrice

#print axioms Wave3GProjectedTailPrice.price
