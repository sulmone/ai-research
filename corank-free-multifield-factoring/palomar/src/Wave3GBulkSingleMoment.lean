/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GBulkPairGeometry
public import Wave3GPhysicalSingleLaw
public import Wave3GAncestorFiniteDebit
public import OriginalMainProxyConcentration
import all OriginalMainProxyConcentration

@[expose] public section

noncomputable section
namespace Wave3GBulkSingleMoment

open Real Filter GaussianFibres CoefficientFibres IntegerInputScales AuxiliaryPrintedScales
open OriginalUniformSignedScales PhysicalPointTest FieldIncidences FiniteExpectation OriginalFieldLaw
open Wave3GBulkCandidate Wave3GBulkCoupled Wave3GBulkPairGeometry Wave3GPhysicalAxes
open Wave3GPhysicalFibreTape (reaches decode)
open FifthSourceIdealPair (multiplier)
open FifthOwnRationalPopulation (workScale timeTop)
open scoped Classical Topology
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

def exceptional {n Q r : ℕ} (f : Form (n+3)) (v w : Point) (q N : ℕ)
    (c b : Fin (n+3)→ℤ) : Prop :=
  OriginalMainScalarTypical.bad N (signedStep (Q:=Q) (r:=r) f v w q c).natAbs
    (radius (Q:=Q) (r:=r) f v w q N c) (value (Q:=Q) (r:=r) f v w q c b).natAbs

/-- The ordinary score and the full scalar exception use the same
actual divided value and the same reached exact ancestor law. -/
theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ {n Q r q e : ℕ} (f : Form (n+3)) (v w : Point)
      (vb : 0<v.2) (vp : v.1.Coprime v.2) (_ : multiplier Q r v≠0) (c : Fin (n+3)→ℤ)
      (_ : 64≤N.size) (jp : 0<N.size),
    Site (Q:=Q) (r:=r) f v w q (2^e) N c vb vp →
    n+3≤N.size → ‖coefficientVector c‖≤(noise N:ℝ)*(N.size:ℝ)^2 →
    (∀u : Point,u=v ∨ u=w → (u.1:ℝ)≤exp (C*H N) ∧ (u.2:ℝ)≤exp (C*H N)) →
    (1/2:ℝ)*H N≤levelY e → 2*levelY e≤workScale N →
    Priced (Q:=Q) (r:=r) f v w q N e c →
    let E := {b | Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v b=Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c}
    let P := SharedRootDrawCm.coefficientLaw N (n+1) jp
    let F (b : Fin (n+3)→ℤ) := (test (.ordinary (e:=e))).read (value (Q:=Q) (r:=r) f v w q c b).natAbs
    |FibreWeights.conditioned (CoefficientLaw.raw (noise N:ℝ)) id E F|≤
      (D N)^(300008:ℝ)*density (Q:=Q) (r:=r) f v w q N e c ∧
    (conditioned P (reaches E)).prob (fun xs => exceptional (Q:=Q) (r:=r) f v w q N c (decode (n+3) xs))≤
      53*exp (-OriginalMainScalarBad.rate N) := by
  have pos : 0≤2*C+3 := by positivity
  filter_upwards [Wave3GExactTilt.ratio (2*C+3) 102 pos (by norm_num),
    Wave3GExactTilt.finite_floor 102 (by norm_num),Wave3GAncestorFiniteDebit.bound 102 (by norm_num),
    Wave3GProjectedSingleLaw.positive rh grh,Wave3GPhysicalBadSite.conditional_bad,Wave3GProjectedTailPrice.price,
    IntegerInputScales.schedule 2,timeTop.eventually_ge_atTop 1,Dtop.eventually_ge_atTop 2]
    with N tilted mass finite model badSite tails sched H1 D2
  intro n Q r q e f v w vb vp vs c large jp site degree central bound Ylo Yhi priced E P F
  let d := density (Q:=Q) (r:=r) f v w q N e c
  let p := primitive v vb vp
  let l := primitive w site.wb site.wp
  let h := (signedStep (Q:=Q) (r:=r) f v w q c).natAbs
  let a := start (Q:=Q) (r:=r) f v w q c
  let T := halfWidth (Q:=Q) (r:=r) f v w q N c
  let X := radius (Q:=Q) (r:=r) f v w q N c
  let ctr := Wave3GBulkCoupled.center (Q:=Q) (r:=r) f v w q c
  let M := exp (C*H N)
  let D' := divisor (Q:=Q) (r:=r) f v w q c
  let E' := {z : Fin (n+3)→ℤ | Wave3GAncestorPlaneLaw.read p z=Wave3GAncestorPlaneLaw.read p c}
  let floor := exp (-(5*(N.size:ℝ)^4))
  have step0 := site.stepPos
  have T0 := site.widthPos
  have different := slope_separate v w vb site.wb (site_det site)
  have M0 : 0<M := exp_pos _
  have M1 : 1≤M := one_le_exp (mul_nonneg C0 (zero_le_one.trans H1))
  obtain ⟨pa,pb⟩ := bound v (Or.inl rfl)
  obtain ⟨la,lb⟩ := bound w (Or.inr rfl)
  have pa' : |(p.a:ℝ)|≤M := by
    simpa only [p,primitive,Int.cast_natCast,abs_of_nonneg (show (0:ℝ)≤v.1 from Nat.cast_nonneg _)] using pa
  have pb' : |(p.b:ℝ)|≤M := by
    simpa only [p,primitive,Int.cast_natCast,abs_of_nonneg (show (0:ℝ)≤v.2 from Nat.cast_nonneg _)] using pb
  have la' : |(l.a:ℝ)|≤M := by
    simpa only [l,primitive,Int.cast_natCast,abs_of_nonneg (show (0:ℝ)≤w.1 from Nat.cast_nonneg _)] using la
  have lb' : |(l.b:ℝ)|≤M := by
    simpa only [l,primitive,Int.cast_natCast,abs_of_nonneg (show (0:ℝ)≤w.2 from Nat.cast_nonneg _)] using lb
  let W₁ := sqrt ((p.a:ℝ)^2+(p.b:ℝ)^2)
  let W₂ := sqrt 6*M^2
  have W1p : 0<W₁ := sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr p.nonzero)))
  have W2p : 0<W₂ := mul_pos (sqrt_pos.mpr (by norm_num)) (sq_pos_of_pos M0)
  have W1 : W₁≤2*M := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have a := pow_le_pow_left₀ (abs_nonneg _) pa' 2
    have b := pow_le_pow_left₀ (abs_nonneg _) pb' 2
    rw [sq_abs] at a b
    nlinarith only [a,b,sq_nonneg M]
  have W2 : W₂≤3*M^2 := mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (sq_nonneg M)
  have cap : 3*M^2≤exp ((2*C+3)*H N) := by
    dsimp only [M]
    have eq : 3*(exp (C*H N))^2=exp (log 3+2*(C*H N)) := by
      rw [exp_add,exp_log (by norm_num : (0:ℝ)<3)]
      congr 1
      simpa only [Nat.cast_ofNat] using (exp_nat_mul (C*H N) 2).symm
    rw [eq]
    have lg := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    exact exp_le_exp.mpr (by nlinarith only [H1,lg])
  have W1' : W₁≤exp ((2*C+3)*H N) :=
    W1.trans ((show 2*M≤3*M^2 by nlinarith only [M1,mul_nonneg (sub_nonneg.mpr M1) M0.le]).trans cap)
  obtain ⟨t₁,t₂,prec⟩ := tilted (n+2) (n+1) W₁ W₂ (by omega) (by omega) W1p W2p W1' (W2.trans cap)
  have tilt : ((1+thetaError ((noise N:ℝ)/W₂))^(n+1)/(1-thetaError ((noise N:ℝ)/W₁))^(n+2))/
      ((1-thetaError ((noise N:ℝ)/W₂))^(n+1)/(1+thetaError ((noise N:ℝ)/W₁))^(n+2))-1≤1 :=
    prec.trans ((div_le_one (by norm_num : (0:ℝ)<4)).mpr
      ((exp_le_one_iff.mpr (by linarith only [H1])).trans (by norm_num : (1:ℝ)≤4)))
  have Eq : E'=E := Set.ext (fun z => (Wave3GAncestorLaw.evaluation_fibre f v vb vs z c).symm)
  have yh : 0≤levelY e := (mul_nonneg (by norm_num) (zero_le_one.trans H1)).trans Ylo
  have hs := (priced.spectral 1 1 (by decide) zero_lt_one le_rfl
    (by simpa only [Nat.cast_one,div_one,log_one] using mul_nonneg (by norm_num : (0:ℝ)≤4) (zero_le_one.trans H1))).2
  have sc := tails h 1 e step0 (by decide) T ctr 1 T0 zero_lt_one Ylo site.centerCap
    (by rw [log_one];linarith only [H1]) hs
  obtain ⟨_,_,cCap,hMesh,tailLow,tailRad,flat,_,_,_⟩ := sc
  let FF := (test (.ordinary (e:=e))).read
  have pModel := model h e T ctr a step0 priced.strideBound T0 site.startUnit priced.large Ylo Yhi priced.dLower
    priced.indexLow priced.indexHigh site.centerCap (by rw [Nat.mul_one] at hs;exact hs) flat
  have sigma : 0<noise N := Nat.pow_pos (by decide)
  have diag := Wave3GPhysicalSingleLaw.ideal f v w vb site.wb vp site.wp vs site.wstep
    (site_det site) different c D' site.D0 (noise N) sigma a h step0 M ((D N)^(300007:ℝ)*d) M0 FF
    (fun i => (test (.ordinary (e:=e))).unit i) pa' pb' la' lb' t₁ t₂ tilt site.divides site.range pModel
  rw [←show E'={z : Fin (n+3)→ℤ | Wave3GAncestorPlaneLaw.read (primitive v vb vp) z=
    Wave3GAncestorPlaneLaw.read (primitive v vb vp) c} from rfl,Eq] at diag
  have dx : 2*((D N)^(300007:ℝ)*d)≤(D N)^(300008:ℝ)*d := by
    have eq : (D N)^(300008:ℝ)=(D N)^(300007:ℝ)*D N := by
      rw [show (300008:ℝ)=300007+1 by norm_num,rpow_add (by linarith only [D2]),rpow_one]
    rw [eq]
    calc
      _ = ((D N)^(300007:ℝ)*2)*d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left D2 (rpow_nonneg (by linarith only [D2]) _))
        ((exp_pos _).le.trans priced.dLower)
  refine ⟨diag.trans dx,?_⟩
  have F1 (z : Fin (n+3)→ℤ) : |F z|≤1 := by
    rw [abs_of_nonneg ((test (.ordinary (e:=e))).unit _).1]
    exact ((test (.ordinary (e:=e))).unit _).2
  have tapeP := (finite f v c large jp degree central F _ F1 diag).1
  obtain ⟨floorLo,cut,finiteErr⟩ := mass f v c degree central
  have L16 := sched.2.1
  have e16 := sched.2.2.2.2.2.2.1
  have L12 : (L N)^12≤(L N)^16 := pow_le_pow_right₀ (by linarith only [L16]) (by decide)
  have tiny : exp (-(102*H N))≤exp (-OriginalMainScalarBad.rate N) := by
    apply exp_le_exp.mpr
    change -(102*H N)≤ -((L N)^12/20000)
    linarith only [L12,e16,H1]
  let low := OriginalMainProxyRadial.threshold N X
  have X0 : 0≤X := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11)) T0.le
  have low0 : 0≤low := by
    unfold low OriginalMainProxyRadial.threshold
    exact mul_nonneg (mul_nonneg (by norm_num) X0) (exp_pos _).le
  have floor0 : 0<floor := exp_pos _
  let R := 4*(N.size:ℝ)^11
  have R0 : 0≤R := by positivity
  have floorLo' : floor≤OriginalSignedRootTape.mass (noise N) E' := by rw [Eq];exact floorLo
  have bad := badSite f v w vb site.wb vp site.wp vs site.wstep (site_det site) different c D' site.D0
    (noise N) sigma large degree a h step0 M R low X floor M0 R0 low0 floor0 pa' pb' la' lb' t₁ t₂ tilt
    floorLo' cut (finiteErr.trans tiny) site.divides site.range T0 flat hMesh tailLow tailRad cCap
  rw [←show E'={z : Fin (n+3)→ℤ | Wave3GAncestorPlaneLaw.read (primitive v vb vp) z=
    Wave3GAncestorPlaneLaw.read (primitive v vb vp) c} from rfl,Eq] at bad
  let U (z : Fin (n+3)→ℤ) := if exceptional (Q:=Q) (r:=r) f v w q N c z then (1:ℝ) else 0
  have Ueq (z : Fin (n+3)→ℤ) :
      PhysicalScalarException.test h (IntegerPhaseDenominator.z N) (RoundedScoreCutoffs.down ((L N)^16)) low X
        (value (Q:=Q) (r:=r) f v w q c z)=U z := by
    unfold PhysicalScalarException.test U exceptional
    refine if_congr ?_ rfl rfl
    simp only [PhysicalScalarException.event,OriginalMainScalarTypical.bad,OriginalScalarScoreTypical.smallScore]
    rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  have eq := (Wave3GPhysicalFibreTape.ancestor_mean N jp E U).2 tapeP
  change (conditioned P (reaches E)).mean (fun xs => U (decode (n+3) xs))≤_
  rw [eq]
  exact (funext Ueq) ▸ bad

end Wave3GBulkSingleMoment

#print axioms Wave3GBulkSingleMoment.actual
