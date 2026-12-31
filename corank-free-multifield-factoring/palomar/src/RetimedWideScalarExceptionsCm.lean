/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's OriginalMainNearGeometry.
Copyright (c) 2026 Adam Brown.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import AuxiliaryScalarBad
public import PhysicalAuxiliaryLatticeTail
public import PhysicalAuxiliaryBaseCenter
public import RetimedWideRootTransferCm
import all AuxiliaryScalarBad
import all PhysicalAuxiliaryLatticeTail
import all PhysicalAuxiliaryBaseCenter

@[expose] public section

/-! Astra 6.2. All three scalar exceptions on the actual auxiliary
coefficient law, including unmarked requests and singleton populations. -/
noncomputable section
namespace RetimedWideScalarExceptionsCm
open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra GaussianFibres
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales AuxiliaryPrintedEndpoint
open OriginalMainCalibration OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale scaleTop timeTop workScale)
open AuxiliaryFiniteTransfer (finite ideal)
open AuxiliarySquareExpansion (mass)
open OriginalMainScalarBad (test rate)
open scoped Classical BigOperators Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 4900000

private def ownRoot (F h : ℤ) (h0 : h≠0) : ScalarConditioned.Root :=
  ⟨F,h,1,0,F,by decide,h0,⟨1,0,by ring⟩,by ring⟩

private theorem ownScalarEq {n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (h0 : FifthSourceIdealPair.multiplier Q r v≠0) (σ : ℝ) (G : ℕ→ℝ) :
    let R := ownRoot (FieldIncidences.evaluation f v) (FifthSourceIdealPair.multiplier Q r v) h0
    FibreWeights.mean (CoefficientLaw.raw σ) (fun c => G (FifthChildPointCase.value 1 Q r f v c)) =
    FibreWeights.conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2) R.allowed
      (fun j => G (R.divide j).natAbs) := by
  intro R
  have all (j : ℤ) : j∈R.allowed := by change (1:ℤ)∣_; exact one_dvd _
  have same (a : Fin (n+2)→ℤ) :
      (R.divide (ScalarCoefficientPlane.target n v.1 v.2 a)).natAbs=
        FifthChildPointCase.value 1 Q r f v a := by
    unfold FifthChildPointCase.value
    rw [FifthSourceIdealPair.listedObservation]
    rfl
  unfold FibreWeights.conditioned FibreWeights.mean
  simp only [Set.indicator_of_mem (all _),same,mul_one]


private theorem scalarObservation {n q Q r N y M V : ℕ} (f : FieldIncidences.Form (n+2))
    (s : ZMod q) {v : ℕ×ℕ} (vv : PointData q y M V Q r s v)
    (qKind : q=1 ∨ q.Prime ∧ 2<q) (adm : q=1 ∨ admissible q Q r s) :
    ∃R₀ : ScalarConditioned.Root, R₀.q=(q:ℤ) ∧
      R₀.h=FifthSourceIdealPair.multiplier Q r v ∧ R₀.F=FieldIncidences.evaluation f v ∧
      ∀G : ℕ→ℝ, ideal (Q:=Q) (r:=r) N f s (fun x=>G (FifthChildPointCase.value q Q r f v x))=
        FibreWeights.conditioned (CoefficientLaw.raw (noise N:ℝ))
          (ScalarCoefficientPlane.target n v.1 v.2) R₀.allowed (fun l=>G (R₀.divide l).natAbs) := by
  rcases qKind with rfl|⟨pr,q2⟩
  · have hn := (stepPositive vv).ne'
    rw [FifthSourceUnit.step] at hn
    have h0 := neg_ne_zero.mp hn
    refine ⟨ownRoot (FieldIncidences.evaluation f v) _ h0,rfl,rfl,rfl,?_⟩
    intro G
    simp only [ideal]
    exact ownScalarEq f v h0 _ G
  · let _ : Fact q.Prime := ⟨pr⟩
    let R₀ := FifthChildAnyModulus.scalarRoot f q2 (adm.resolve_left pr.ne_one) vv
    refine ⟨R₀,rfl,rfl,rfl,?_⟩
    intro G
    simp only [ideal,ite_eq_right pr.ne_one]
    exact OriginalMainScalarObservation.rootLaw f q2 (adm.resolve_left pr.ne_one) vv G

theorem actual {d W K : ℝ} (dp : 0 < d) (du : d < 2) (wp : 0 < W) (cap : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop,∀(n q p y Q r : ℕ), n+2=degree d N → 0<p →
    (q=1 ∨ q.Prime ∧ 2<q) → log (q:ℝ)≤K*H N →
    Q∈fieldPrimes (height d N) → r∈offsets (height d N) →
    ∀(B₂ : Polynomial (ZMod 2)) (base : FifthIncomingPublic.BaseFamily N n (height d N) B₂),
    ∀s : ZMod q,(q=1 ∨ admissible q Q r s) →
    ∀v∈AuxiliaryTaggedPoints.points q p y (height d N) (alphabet d W N) Q r s,
    let f := base.form Q r
    let h := (FifthSourceUnit.step Q r v).natAbs
    let X := AuxiliaryPointDensity.radius d N q Q r v
    workScale N/150≤log X-log (h:ℝ) →
    0<mass (Q:=Q) (r:=r) N f s ∧
    finite (Q:=Q) (r:=r) N f s (fun c=>test N h X (FifthChildPointCase.value q Q r f v c))≤
      53*exp (-rate N) := by
  filter_upwards [AuxiliaryScalarBad.widthPrice,OnePointAtInput.badMass,
    PhysicalAuxiliaryBaseCenter.center d dp du,PhysicalAuxiliaryLatticeTail.room d W dp wp,
    RetimedWideRootTransferCm.guards dp.le cap,RetimedWideRootTransferCm.finite dp.le cap,
    OriginalSignedRootTape.precisionRate 1 (by norm_num),
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000,IntegerInputScales.powers 12,geometry,
    IntegerInputScales.schedule 2,eventually_gt_atTop (0:ℕ)] with
    N setup model centers noiseRoom guard transfer precision big powers geo sched np
  intro n q p y Q r deg pp kind qY hQ hr B₂ base s adm v hv f h X spread
  let M := height d N
  let V := alphabet d W N
  let σ := noise N
  let S := FifthSourceIdealPair.scalarWidth n v (σ:ℝ)
  let T := X/(8*(N.size:ℝ)^11)
  let R₀ := 4*(N.size:ℝ)^11
  let z := OriginalMainProxyRadial.threshold N X
  let F := fun c=>test N h X (FifthChildPointCase.value q Q r f v c)
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)

  have vv : PointData q (max y p) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hv)
  have hp : 0<h := Int.natAbs_pos.mpr (stepPositive vv).ne'
  have bU := denominatorLe vv.denominator
  have vb : 0<v.2 := (Nat.zero_le _).trans_lt vv.below
  have qp : 0<q := kind.elim (fun eq => eq ▸ (by decide)) (fun pr => pr.1.pos)
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have j0 : 0<N.size := (by decide : 0<2000).trans_le big
  have jr : 0<(N.size:ℝ) := Nat.cast_pos.mpr j0
  have sp : 1≤(σ:ℝ) := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have Sr : 0<S := by
    dsimp only [S,FifthSourceIdealPair.scalarWidth]
    exact mul_pos (zero_lt_one.trans_le sp) (mul_pos (pow_pos (Nat.cast_pos.mpr vb) _)
      (norm_pos_iff.mpr (EvaluationPlane.rowNonzero _ _)))
  have Xeq : X=8*(N.size:ℝ)^11*(S*(h:ℝ)/q) := by
    dsimp only [X,AuxiliaryPointDensity.radius,outer,S,FifthSourceIdealPair.scalarWidth]
    rw [←deg,show n+2-1=n+1 by omega]
    ring
  have Xp : 0<X := Xeq ▸ mul_pos (mul_pos (by norm_num) (pow_pos jr _))
    (div_pos (mul_pos Sr (Nat.cast_pos.mpr hp)) qr)
  have Teq : T=S*(h:ℝ)/q := by
    dsimp only [T]
    rw [Xeq]
    field_simp [jr.ne']
  have ⟨_Tp,Th,grid,trim⟩ := setup h X hp Xp spread
  let degSmall := (guard q qp qY).2.1

  have bnoise : (v.2:ℝ)≤(σ:ℝ)/(2*N.size) := by
    have Vp : (1:ℝ)≤V := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    have hroot : (2:ℝ)≤sqrt 6 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have vbound : (v.2:ℝ)≤(V:ℝ)^2 := (Nat.cast_le.mpr bU).trans (le_self_pow₀ Vp (by decide))
    apply (le_div_iff₀ (mul_pos (by norm_num) jr)).mpr
    calc
      _ ≤ (V:ℝ)^2*(2*(N.size:ℝ)) := mul_le_mul_of_nonneg_right vbound (by positivity)
      _ = ((N.size:ℝ)*2)*(V:ℝ)^2 := by ring
      _ ≤ ((N.size:ℝ)*sqrt 6)*(V:ℝ)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot jr.le) (by positivity)
      _ ≤ _ := noiseRoom
  obtain ⟨R,rq,rh₀,rf,equality⟩ := scalarObservation (N:=N) f s vv kind adm
  have rh : R.h.natAbs=h := by
    change _=(FifthSourceUnit.step Q r v).natAbs
    rw [rh₀,FifthSourceUnit.step,Int.natAbs_neg]
  have Tc : PhysicalScalarException.width R S=T := by
    dsimp only [PhysicalScalarException.width]
    rw [←Int.cast_abs,←Nat.cast_natAbs,rh,rq,Int.cast_natCast,Teq]
  obtain ⟨anchor,digits,bits,_eval,_poly⟩ := base.valid Q hQ r hr
  have cent : |(R.F:ℝ)/(R.q:ℝ)|≤X/2 := by
    rw [rq,rf,Int.cast_natCast]
    change |(FieldIncidences.evaluation (FifthSourcePairCase.fixed n Q r (base.c Q r) (base.e Q r)) v:ℝ)/q|≤X/2
    rw [FifthSourcePairCase.evaluate,deg]
    exact centers q (max y p) V Q r (base.c Q r) (base.e Q r) s v qp hQ hr vv (deg ▸ anchor) (deg ▸ digits) bits
  have cover : |(R.F:ℝ)/(R.q:ℝ)|+R₀*T≤X := by
    have eq : R₀*T=X/2 := by dsimp only [R₀,T];field_simp [jr.ne']; ring
    linarith only [cent,eq]
  have Jp := jr
  have oneJ : (1:ℝ)≤N.size := Nat.one_le_cast.mpr j0

  have jL : (L N)^12≤N.size := by
    have la := zero_lt_one.trans_le geo.2.1
    have p := log_le_log (Nat.cast_pos.mpr np) (Nat.cast_le.mpr (Nat.lt_size_self N).le)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at p
    have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have ln : log (N:ℝ)≤(N.size:ℝ) := p.trans (by nlinarith only [lg,Jp.le])
    have da : rootScale N≤D N := by
      change (D N)^(1/3:ℝ)≤D N
      nth_rw 2 [←rpow_one (D N)]
      exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    have dJ : D N≤N.size := (div_le_iff₀ la).mpr (by
      have h := le_mul_of_one_le_right Jp.le geo.2.1
      exact ln.trans h)
    exact powers.trans (da.trans dJ)
  have rad : rate N≤Real.pi*R₀^2/2 := by
    have l := jL.trans (le_self_pow₀ oneJ (by decide : (22:ℕ)≠0))
    have p : 1≤Real.pi := by linarith only [Real.pi_gt_three]
    have q := mul_le_mul_of_nonneg_right p (pow_nonneg Jp.le 22)
    have id : R₀^2=16*(N.size:ℝ)^22 := by dsimp only [R₀];rw [mul_pow,←pow_mul];norm_num
    rw [id]
    have L0 : 0≤(L N)^12 := pow_nonneg (by linarith only [sched.2.1]) _
    dsimp only [rate]
    linarith only [l,q,L0]
  have jr' : 2000≤(N.size:ℝ) := Nat.cast_le.mpr big
  obtain ⟨s2,sg⟩ := OriginalMainScalarBad.smoothing jr' (deg.symm ▸ degSmall)
    (Nat.cast_nonneg v.1) (Nat.cast_le.mpr vv.below.le) (Nat.cast_pos.mpr vb) bnoise
  obtain ⟨u,w,bez⟩ := vv.primitive.isCoprime
  have z0 : 0≤z := by dsimp only [z,OriginalMainProxyRadial.threshold];positivity
  have raw := model R n (v.1:ℤ) (v.2:ℤ) u w σ R₀ z X (Int.natCast_pos.mpr vb) bez sp (by positivity) z0
  simp only [Int.cast_natCast] at raw
  change _ → _ → 2≤PhysicalScalarException.width R S/(R.h.natAbs:ℝ) →
    exp (4*(L N)^16)*(R.h.natAbs:ℝ)≤PhysicalScalarException.width R S →
    z/PhysicalScalarException.width R S≤exp (-((L N)^16/2)) → _ →
    |(R.F:ℝ)/(R.q:ℝ)|+R₀*PhysicalScalarException.width R S≤X → _ at raw
  rw [Tc,rh] at raw
  have bound := raw s2 sg Th grid trim rad cover
  have eq := equality (test N h X)
  change ideal (Q:=Q) (r:=r) N f s F=_ at eq
  simp_rw [OriginalMainScalarBad.observation] at eq
  have rawBound : ideal (Q:=Q) (r:=r) N f s F≤52*exp (-rate N) :=
    (le_abs_self _).trans (eq ▸ bound)
  have data := transfer n q Q r deg qY kind f s adm F (fun x=>by
    dsimp only [F,test,PhysicalScalarException.test]
    split <;> norm_num)
  have mp : 0<mass (Q:=Q) (r:=r) N f s :=
    (div_pos zero_lt_one (mul_pos (by norm_num) qr)).trans_le data.1
  have rounded := precision q qp (guard q qp qY).2.2.1 (exp (-H N)) (by rw [neg_mul,one_mul])
  have loss : 16*(q:ℝ)*exp (-(N.size:ℝ)^10)≤exp (-rate N) := by
    apply rounded.trans
    have p := rpow_le_one_of_one_le_of_nonpos geo.1 (by
      have z := sched.2.2.2.2.1
      linarith only [z] : -8*B N≤0)
    refine (mul_le_of_le_one_right (sq_nonneg _) p).trans ?_

    have L1 : 1≤L N := by linarith only [sched.2.1]
    have P := (pow_le_pow_right₀ L1 (by decide : 12≤16)).trans sched.2.2.2.2.2.2.1
    have Q : 0≤(L N)^12 := pow_nonneg (zero_le_one.trans L1) _
    rw [pow_two,←exp_add,exp_le_exp]
    dsimp only [rate]
    linarith only [P,Q]
  have dif := (abs_le.mp data.2.2).2
  change finite (Q:=Q) (r:=r) N f s F-ideal (Q:=Q) (r:=r) N f s F≤_ at dif
  refine ⟨mp,?_⟩
  change finite (Q:=Q) (r:=r) N f s F≤_
  linarith only [rawBound,dif,loss]

end RetimedWideScalarExceptionsCm
#print axioms RetimedWideScalarExceptionsCm.actual
