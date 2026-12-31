/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GScalarBox
public import Wave3GFinitePair
public import OriginalMainScalarObservation
public import NativeAuxiliarySamplerLaw
import all OriginalMainScalarObservation
import all NativeAuxiliarySamplerLaw

@[expose] public section

noncomputable section
namespace Wave3GModularSource

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthOwnRationalPopulation (timeTop)
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open PhysicalCentralRows OriginalMainOrdinaryWindows
open FifthSourceIdealPair
open scoped Topology Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

/-- The ordinary smooth lower rate at one actual divided bulk point
conditioned on the prescribed modular root. This point estimate
does not condition on a source evaluation. -/
theorem finitePoint (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {κ W a cap ε : ℝ} (κ1 : 1<κ) (κ2 : κ<2) (W0 : (1/2:ℝ)<W)
    (a0 : (1/2:ℝ)<a) (a1 : a≤1) (cap0 : 0<cap)
    (slack : (1/2:ℝ)≤15*κ*W-18/κ) (eps : 0<ε)
    (rate : (1/κ+κ*W)/(3*a)+ε<1) (room : a/10<1/κ+κ*W) :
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
      (Stage2PhysicalScales.pointConstant/2)*
        exp (-(((1/κ+κ*W)/(3*a)+ε)*H N))≤
        AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s test := by
  have κ0 := zero_lt_one.trans κ1
  have Wp : 0<W := (by norm_num : (0:ℝ)<1/2).trans W0
  let C := Stage2PhysicalScales.pointConstant
  have Cp : 0<C := Stage2PhysicalScales.pointConstant_pos
  have halfC := half_pos Cp
  filter_upwards [Wave3GScalarBox.scalarBox rh κ1 W0 a0 a1 cap0 slack eps rate room,
    Stage2RelaxedCarrier.native_progression_core_floor rh grh,
    Wave3GFinitePair.finiteComparison κ0 κ2 cap0,
    PhysicalAuxiliaryBaseCenter.scales κ κ0 κ2, PhysicalAuxiliaryBaseCenter.center κ κ0 κ2,
    PhysicalAuxiliaryLatticeTail.room κ W κ0 Wp,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000,
    timeTop.eventually_ge_atTop (-log (C/2)), timeTop.eventually_ge_atTop 0,
    eventually_gt_atTop (0:ℕ)]
    with N box row finite degreeBox centers noiseRoom large Hlarge H0 Np
  intro n q y Q r _ s v c e degree q2 capQ phase hQ hr point anchor digits parity f unit test
  have qPos : 0<q := by omega
  let V := alphabet κ W N
  let M := height κ N
  let h := (FifthSourceUnit.step Q r v).natAbs
  let X := AuxiliaryPointDensity.radius κ N q Q r v
  let T := X/(8*(N.size:ℝ)^11)
  let Y := bits κ a N
  let d := SmoothRatios.Ψ (alphabet κ a N) X/X
  let k := (1/κ+κ*W)/(3*a)+ε
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive point).ne'
  have ⟨bLo,t0,t1⟩ := FifthChildPairAtSearch.strip point
  have bUp := denominatorLe point.denominator
  let site : AuxiliaryOuterReferences.Site M V := ⟨h,v.2,(v.1:ℝ)/v.2,hp,AuxiliaryOriginalPair.stepLower point,
    stepBound point,bLo,bUp,t0,t1.trans (by norm_num)⟩
  obtain ⟨_,Tp,hN,hSize,yLo,yHi,uLo,uHi,spectrum,flat,dense,sharp⟩ :=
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
  have refCases : reflect (FifthSourceIdealPair.center R)=1 ∨ reflect (FifthSourceIdealPair.center R)= -1 := by
    unfold reflect
    split <;> simp
  have residueUnit : (PhysicalCentralRows.residue (reflect (FifthSourceIdealPair.center R)*R.x₀) h).Coprime h := by
    have z := FifthSourcePositiveRows.residueUnit (k:=1) hp (by decide) (t:=0)
      unitNat rhEq (reflect (FifthSourceIdealPair.center R)) refCases
    simpa only [mul_zero,sub_zero,Nat.mul_one] using z.symm
  let F := ScalarPopulations.ordinary (alphabet κ a N)
  have bounded (z : ℕ) : 0≤F z ∧ F z≤1 := by
    unfold F ScalarPopulations.ordinary
    split <;> norm_num
  let J := GaussianSlice.window T h R.x₀ (FifthSourceIdealPair.center R) 4
  have count : (1/512:ℝ)*d*(T/h) ≤ ∑ i∈J,F (PhysicalCentralRows.physical R.x₀ h i).natAbs := by
    have h := row Y h R.x₀ T (FifthSourceIdealPair.center R) hp hN hSize Tp
    dsimp only at h
    rw [radiusEq] at h
    exact h yLo yHi uLo uHi zBound residueUnit dense spectrum
  have core : (1/512:ℝ)*d*(dividedWidth R S/(R.h.natAbs:ℝ)) ≤
      ∑ i∈J,F (PhysicalCentralRows.physical R.x₀ R.h.natAbs i).natAbs := by
    rw [widthEq,rhEq]
    exact count
  have flatAt : GaussianFibres.thetaError (dividedWidth R S/(R.h.natAbs:ℝ))≤1/2 := by
    rw [widthEq,rhEq]
    exact flat
  have within (i : ℤ) (hi : i∈J) :
      |GaussianSlice.pos R.x₀ (R.h.natAbs:ℝ) i-FifthSourceIdealPair.center R|≤4*dividedWidth R S := by
    rw [widthEq,rhEq]
    exact (GaussianSlice.windowIff (Nat.cast_pos.mpr hp) i).mp hi
  have lower := Stage2RelaxedCarrier.relaxed_point_ideal_hit sig f q2 phase point fit.1 fit.2
    F bounded J d (1/512)
    (show 0<dividedWidth R S/(R.h.natAbs:ℝ) from
      div_pos (widthEq.symm ▸ Tp) (Nat.cast_pos.mpr (rhEq.symm ▸ hp)))
    flatAt within (by rw [widthEq,rhEq]; exact count)
  have lower : (exp (-(16*Real.pi))/2048)*d ≤
      AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s test := by
    rw [AuxiliaryFiniteTransfer.ideal,ite_eq_right (by omega : q≠1)]
    simpa only [test,F,show exp (-(16*Real.pi))*(1/512)/4=exp (-(16*Real.pi))/2048 by ring] using lower
  have idealFloor : C*exp (-(k*H N))≤AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s test := by
    have p := mul_le_mul_of_nonneg_left sharp (by positivity : 0≤exp (-(16*Real.pi))/2048)
    change (exp (-(16*Real.pi))/2048) * ((1/2:ℝ)*exp (-(k*H N)))≤_ at p
    have q : (exp (-(16*Real.pi))/2048) * ((1/2:ℝ)*exp (-(k*H N))) = C*exp (-(k*H N)) := by
      unfold C Stage2PhysicalScales.pointConstant
      ring
    rw [q] at p
    exact p.trans lower
  have close := finite n q Q r degree (Or.inr ⟨Fact.out,q2⟩) capQ f s (Or.inr phase) test
    (fun x => by change |F _|≤1; rw [abs_of_nonneg (bounded _).1]; exact (bounded _).2)
  have debt : (exp (-H N))^2≤(C/2)*exp (-(k*H N)) := by
    rw [pow_two,←exp_add,←exp_log halfC,←exp_add,exp_le_exp]
    change k<1 at rate
    linarith only [Hlarge,mul_le_mul_of_nonneg_right rate.le H0]
  have lowerError := (abs_le.mp (close.trans debt)).1
  have halve : C*exp (-(k*H N)) =
      (C/2)*exp (-(k*H N))+(C/2)*exp (-(k*H N)) := by ring
  linarith only [idealFloor,lowerError,halve]

end Wave3GModularSource

#print axioms Wave3GModularSource.finitePoint
