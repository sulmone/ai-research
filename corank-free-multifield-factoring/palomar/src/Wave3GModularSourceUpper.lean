/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GModularUpper
public import Wave3GProjectedEndpoint
public import Wave3GProjectedTailPrice
public import OriginalWeightedExcess
public import Wave3GFinitePair
public import OriginalMainScalarObservation
public import NativeAuxiliarySamplerLaw
import all OriginalWeightedExcess
import all OriginalMainScalarObservation
import all NativeAuxiliarySamplerLaw

@[expose] public section

noncomputable section
namespace Wave3GModularSourceUpper

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthOwnRationalPopulation (timeTop workScale rootScale)
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open PhysicalCentralRows OriginalMainOrdinaryWindows
open FifthSourceIdealPair OriginalUniformSignedScales
open scoped Topology Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000

theorem finitePoint (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {κ W a cap ε : ℝ} (κ1 : 1<κ) (κ2 : κ<2) (W0 : (1/2:ℝ)<W)
    (a0 : (1/2:ℝ)<a) (a1 : a≤1) (cap0 : 0<cap)
    (slack : (1/2:ℝ)≤15*κ*W-18/κ) (eps : 0<ε)
    (densityRoom : (1/κ+κ*W)/(3*a)+ε≤966/1000) (room : a/10<1/κ+κ*W) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q y Q r : ℕ) [Fact q.Prime], ∀ (s : ZMod q) (v : ℕ × ℕ)
      (c e : ℕ → ℤ),
      n+2=ActualFieldDegree.degree κ N → 2<q → q≤alphabet κ cap N → admissible q Q r s →
      Q∈fieldPrimes (height κ N) → r∈offsets (height κ N) →
      PointData q y (height κ N) (alphabet κ W N) Q r s v →
      FifthBaseCenter.homogeneous c (ActualFieldDegree.degree κ N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0<j → j≤ActualFieldDegree.degree κ N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀ j,0≤e j ∧ e j≤1) →
      let f := FifthSourcePairCase.fixed n Q r c e
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
      let test := fun x => ScalarPopulations.ordinary (alphabet κ a N)
        (FifthChildPointCase.value q Q r f v x)
      |AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s test|≤
        exp (-(((1/κ+κ*W)/(3*a)-2*ε)*H N)) := by
  have κ0 := zero_lt_one.trans κ1
  have Wp : 0<W := (by norm_num : (0:ℝ)<1/2).trans W0
  have ap : 0<a := (by norm_num : (0:ℝ)<1/2).trans a0
  let L := (1/κ+κ*W)/(3*a)
  have rate : L+ε<1 := densityRoom.trans_lt (by norm_num)
  have hAlpha : 1/κ+κ*W<3*a := by
    have l : L<1 := by linarith only [rate,eps]
    change (1/κ+κ*W)/(3*a)<1 at l
    simpa only [one_mul] using (div_lt_iff₀ (show 0<3*a by positivity)).mp l
  let K := cap+46
  filter_upwards [Wave3GScalarBox.scalarBox rh κ1 W0 a0 a1 cap0 slack eps rate room,
    Wave3GModularUpper.finite κ0 κ2 cap0,
    Wave3GProjectedSingleLaw.positive rh grh,Wave3GProjectedTailPrice.price,
    Wave3GPeelingPlane.spectralPrice κ0 Wp ap a1 cap0 slack,
    Wave3GPairRates.referenceRate rh κ0 Wp ap cap0 eps,
    Wave3GProjectedEndpoint.cropped rh (K:=K) κ0 Wp ap eps room hAlpha densityRoom,
    Wave3GProjectedEndpoint.radius_envelope (κ:=κ) (W:=W) (Kq:=cap+1) (Kl:=0) κ0 κ2,
    AuxiliaryPointDensity.cap κ cap κ0 cap0,
    (AuxiliaryCroppedDensity.cutoffWork κ a κ0 ap).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    (alphabetScale κ a κ0 ap).eventually (gt_mem_nhds (by linarith only [a1] : a<2)),
    PhysicalAuxiliaryBaseCenter.scales κ κ0 κ2, PhysicalAuxiliaryBaseCenter.center κ κ0 κ2,
    PhysicalAuxiliaryLatticeTail.room κ W κ0 Wp,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000,
    OriginalWeightedExcess.exponentialReserve 0 300007 (ε/2) (by norm_num) (by norm_num) (by positivity),
    timeTop.eventually_ge_atTop (log 3/(ε/2)), timeTop.eventually_gt_atTop 0,
    IntegerInputScales.schedule 2, eventually_gt_atTop (0:ℕ)] with
      N box finite scalar tail spectral refs endpoints envelope caps half Ycap degreeBox centers noiseRoom large reserve time Hp sched Np
  intro n q y Q r _ s v c e degree q2 capQ phase hQ hr point anchor digits parity f unit test
  have qPos : 0<q := by omega
  let V := alphabet κ W N
  let M := height κ N
  let h := (FifthSourceUnit.step Q r v).natAbs
  let X := AuxiliaryPointDensity.radius κ N q Q r v
  let T := X/(8*(N.size:ℝ)^11)
  let Y := bits κ a N
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive point).ne'
  have ⟨bLo,t0,t1⟩ := FifthChildPairAtSearch.strip point
  have bUp := denominatorLe point.denominator
  let site : AuxiliaryOuterReferences.Site M V := ⟨h,v.2,(v.1:ℝ)/v.2,hp,AuxiliaryOriginalPair.stepLower point,
    stepBound point,bLo,bUp,t0,t1.trans (by norm_num)⟩
  obtain ⟨Xp,Tp,hN,_,yLo,_,_,_,_,flat,_,_⟩ :=
    box q site qPos capQ
  have mN : M≤N := by
    apply Nat.floor_le_of_le
    have d1 : (1:ℝ)≤ActualFieldDegree.degree κ N := Nat.one_le_cast.mpr
      ((by decide : 1≤3).trans (ActualFieldDegree.rounding _).2.1)
    have le1 : (1:ℝ)/(ActualFieldDegree.degree κ N:ℝ)≤1 :=
      (div_le_iff₀ (zero_lt_one.trans_le d1)).mpr (by simpa only [one_mul] using d1)
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr Np) le1
  have dj : n+2≤N.size := by
    by_contra! bad
    exact not_le_of_gt (Nat.lt_size_self N) ((Nat.pow_le_pow_right (by decide : 0<2) bad.le).trans
      ((degree ▸ degreeBox.1).trans mN))
  have b0 : 0<v.2 := (Nat.zero_le _).trans_lt point.below
  have br : 0<(v.2:ℝ) := Nat.cast_pos.mpr b0
  have jp : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr Np)
  have bRoom : (v.2:ℝ)≤(noise N:ℝ)/(2*N.size) := by
    have sq2 : (2:ℝ)≤ Real.sqrt 6 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have v1 : (1:ℝ)≤V := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    have bV : (v.2:ℝ)≤(V:ℝ)^2 :=
      (Nat.cast_le.mpr bUp).trans (le_self_pow₀ v1 (by decide))
    apply (le_div_iff₀ (mul_pos (by norm_num) jp)).mpr
    calc
      _ ≤ (V:ℝ)^2*(2*(N.size:ℝ)) := mul_le_mul_of_nonneg_right bV (by positivity)
      _ = ((N.size:ℝ)*2)*(V:ℝ)^2 := by ring
      _ ≤ ((N.size:ℝ)*sqrt 6)*(V:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq2 jp.le) (sq_nonneg _)
      _ ≤ _ := noiseRoom
  have fit := FifthOwnProxyLaw.kernelFactor (n:=n) (σ:=(noise N:ℝ))
    (show (2000:ℝ)≤N.size by exact_mod_cast large) dj
    (Nat.cast_nonneg v.1) (Nat.cast_le.mpr point.below.le) br bRoom
  have sig : (1:ℝ)≤noise N := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  let c₀ := FieldIncidences.evaluation f v
  let R := FifthChildAnyModulus.scalarRoot f q2 phase point
  let S := scalarWidth n v (noise N:ℝ)
  have rhEq : R.h.natAbs=h := by
    change (multiplier Q r v).natAbs=h
    simp only [h,FifthSourceUnit.step,Int.natAbs_neg]
  have rqEq : R.q = (q:ℤ) := rfl
  have centerEq : FifthSourceIdealPair.center R=(c₀:ℝ)/(q:ℝ) := by
    simp only [FifthSourceIdealPair.center,rqEq,Int.cast_natCast]
    rfl
  have widthEq : dividedWidth R S=T := by
    unfold dividedWidth
    rw [rhEq,rqEq,Int.cast_natCast]
    dsimp only [T,X,AuxiliaryPointDensity.radius,outer,S,scalarWidth]
    rw [←degree,show n+2-1=n+1 by omega]
    have qr : (q:ℝ)≠0 := (Nat.cast_pos.mpr qPos).ne'
    field_simp [jp.ne',qr]
    ring
  have radiusEq : 8*(N.size:ℝ)^11*T=X := by
    dsimp only [T]
    field_simp [jp.ne']
  have zBound : |FifthSourceIdealPair.center R|≤X/2 := by
    have c := centers q y V Q r c e s v qPos hQ hr point anchor digits parity
    rw [centerEq]
    dsimp only [c₀,f]
    rw [FifthSourcePairCase.evaluate,degree]
    exact c
  have unitNat : h.Coprime R.x₀.natAbs := by
    have u : IsCoprime R.x₀ R.h := dividedUnit R (by
      change IsCoprime (FieldIncidences.evaluation f v) (multiplier Q r v)
      rw [FifthSourceUnit.step] at unit
      simpa only [neg_neg] using unit.neg_right)
    have ug := Int.isCoprime_iff_gcd_eq_one.mp u
    change R.x₀.natAbs.gcd R.h.natAbs=1 at ug
    rwa [rhEq,Nat.gcd_comm] at ug
  let Y₀ := levelY Y
  let d := PhysicalPointTest.ref (.ordinary (e:=Y)) ⌊X⌋₊ h
  have H0 := Hp.le
  have Mlog : log (q:ℝ)≤(cap+1)*H N := caps q qPos capQ
  have xlog : |log X-Wave3GProjectedEndpoint.radiusCenter κ W N|≤K*H N := by
    have t := (envelope q qPos Mlog site 1 zero_lt_one (by simp)).2
    change |log (X/1)-Wave3GProjectedEndpoint.radiusCenter κ W N|≤(cap+1+0+45)*H N at t
    rw [div_one] at t
    exact t.trans_eq (by dsimp only [K];ring)
  have y2 : Y₀≤2*H N := by
    have t := (div_lt_iff₀ Hp).mp Ycap
    exact t.le
  have yWork : 2*Y₀≤workScale N := by
    have work0 : 0<workScale N := by
      have cap := sched.1
      exact mul_pos (rpow_pos_of_pos (by linarith only [cap]) _) Hp
    have t := (div_lt_iff₀ work0).mp half
    change Y₀<(1/2:ℝ)*workScale N at t
    linarith only [t]
  have strict : (workScale N+rootScale N*Y₀)/10≤15*log X-33*log (h:ℝ) := by
    have b := spectral q qPos capQ site 1 zero_lt_one
      (by have x : (1:ℝ)≤V := Nat.one_le_cast.mpr (Nat.pow_pos (by decide));nlinarith only [x,sq_nonneg ((V:ℝ)-1)])
    change (workScale N+rootScale N*Y₀)/10≤15*log X-33*log ((h:ℝ)*1) at b
    simpa only [mul_one] using b
  have yL : (1/2:ℝ)*H N≤Y₀ := by linarith only [yLo]
  have pay := tail h 1 Y hp (by decide) T (center R) 1 Tp zero_lt_one yL
    (by rw [radiusEq];exact zBound) (by rw [log_one];linarith only [H0])
    (by simpa only [radiusEq,Nat.mul_one,div_one] using strict)
  have X13 : 13≤⌊X⌋₊ := Nat.le_floor
    ((show (13:ℝ)≤exp ((IntegerInputScales.L N)^16) from by
      have L16 := sched.2.1
      have b := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤16) L16 16
      linarith only [add_one_le_exp ((IntegerInputScales.L N)^16),show (16:ℝ)^16≤(IntegerInputScales.L N)^16 from b]).trans
      (by rw [radiusEq] at pay; exact pay.1))
  have foot : X/(2*((alphabet κ a N:ℝ)^(256:ℝ)))≤(⌊X⌋₊:ℝ) := by
    have y1 : (1:ℝ)≤alphabet κ a N := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    have d1 : 1≤((alphabet κ a N:ℝ)^(256:ℝ)) := one_le_rpow y1 (by norm_num)
    have w := Nat.lt_floor_add_one X
    have x2 : 2≤X := by rw [radiusEq] at pay;exact pay.2.1
    rw [←div_div]
    apply (div_le_self (div_nonneg Xp.le (by norm_num)) d1).trans
    change X/2≤(⌊X⌋₊:ℝ)
    linarith only [w,x2]
  obtain ⟨_,uL,uU,dL⟩ := endpoints X Xp xlog y2 ⌊X⌋₊ foot (Nat.floor_le Xp.le)
  have refLo : exp (-H N)≤d := (exp_le_exp.mpr (by nlinarith only [Hp.le])).trans dL
  have refHi := (refs q site qPos capQ).2
  change d≤exp (-((L-ε)*H N)) at refHi
  have first := scalar h Y T (center R) R.x₀ hp hN Tp unitNat
    (by rw [radiusEq];exact X13) yL yWork (by rw [radiusEq];exact refLo)
    (by rw [radiusEq];exact uL) (by rw [radiusEq];exact uU)
    (by rw [radiusEq];exact zBound) (by rwa [radiusEq]) flat
  have model : FibreWeights.mean (GaussianContent.w R.x₀ R.h.natAbs (dividedWidth R S) (center R))
      (fun i => (ScalarPopulations.ordinary (alphabet κ a N)) (GaussianContent.value R.x₀ R.h.natAbs i).natAbs)
        ≤(D N)^(300007:ℝ)*d := by
    rw [widthEq,rhEq]
    simpa only [radiusEq,PhysicalPointTest.test,PhysicalSignedPhase.Test.read,Y,alphabet,d] using first
  have fUnit (i : ℕ) : 0≤ScalarPopulations.ordinary (alphabet κ a N) i ∧
      ScalarPopulations.ordinary (alphabet κ a N) i≤1 := by
    unfold ScalarPopulations.ordinary
    split <;> norm_num
  have cap := finite n q y M V Q r degree q2 capQ f s phase v point
    (ScalarPopulations.ordinary (alphabet κ a N)) ((D N)^(300007:ℝ)*d) fUnit fit.1 fit.2 model
  have coeff : (D N)^(300007:ℝ)≤exp ((ε/2)*H N) := by
    have dp : 0<D N := (by norm_num : (0:ℝ)<8000000).trans_le sched.1
    have r : exp (-(ε/2)*H N)≤(D N)^(-(300007:ℝ)) := by
      simpa only [zero_mul,zero_add] using reserve
    have b := log_le_log (exp_pos _) r
    rw [log_exp,log_rpow dp] at b
    rw [rpow_def_of_pos dp,exp_le_exp]
    linarith only [b]
  have pd : 0≤d := (exp_pos _).le.trans refLo
  have eq : exp ((ε/2)*H N)*exp (-((L-ε)*H N))=exp (-((L-3*ε/2)*H N)) := by
    rw [←exp_add]
    congr 1
    ring
  have main := (mul_le_mul coeff refHi pd (exp_pos _).le).trans_eq eq
  have small : (exp (-H N))^2≤exp (-((L-3*ε/2)*H N)) := by
    rw [pow_two,←exp_add,exp_le_exp]
    have le : L-3*ε/2≤2 := by linarith only [rate,eps]
    linarith only [mul_le_mul_of_nonneg_right le Hp.le]
  have endp : 3*exp (-((L-3*ε/2)*H N))≤exp (-((L-2*ε)*H N)) := by
    rw [show 3*exp (-((L-3*ε/2)*H N))=exp (log 3+ -((L-3*ε/2)*H N)) by
      rw [exp_add,exp_log (by norm_num)],exp_le_exp]
    have h := (div_le_iff₀ (half_pos eps)).mp time
    calc
      _ ≤ H N*(ε/2)+ -((L-3*ε/2)*H N) := add_le_add h le_rfl
      _ = _ := by ring
  exact cap.trans ((by linarith only [main,small] : _ ≤ 3*exp (-((L-3*ε/2)*H N))).trans endp)

end Wave3GModularSourceUpper

#print axioms Wave3GModularSourceUpper.finitePoint
