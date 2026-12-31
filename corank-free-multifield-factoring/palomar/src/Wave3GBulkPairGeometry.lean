/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GBulkCoupled

@[expose] public section

noncomputable section
namespace Wave3GBulkPairGeometry

open Real Filter GaussianFibres GaussianMarginals CoefficientFibres EvaluationPlane KernelSmoothing
open FieldIncidences IntegerInputScales AuxiliaryPrintedScales Wave3GBulkCandidate Wave3GBulkCoupled
open Wave3GPhysicalAxes Wave3GProjectedGridIntegral
open FifthSourceIdealPair (multiplier)
open Wave3GTripleKernel (PrimitivePoint separate)
open scoped Classical RealInnerProductSpace Topology
set_option maxHeartbeats 2400000
set_option maxRecDepth 17000

def period (w z : Point) : ℕ := (PairGeometry.det w.1 w.2 z.1 z.2).natAbs

def rightPhase (n : ℕ) (w z : Point) (wb : 0<w.2) (wp : w.1.Coprime w.2) : ℤ :=
  (PairGeometry.slope (primitive w wb wp).u (primitive w wb wp).v z.1 z.2)^(n+1)

def angle (n : ℕ) (v w z : Point) : ℝ :=
  sine (remove (axis (n+1) v) (axis (n+1) w)) (remove (axis (n+1) v) (axis (n+1) z))

def oriented {n Q r : ℕ} (f : Form (n+3)) (v w z : Point) (q : ℕ) (c : Fin (n+3)→ℤ) : ℝ :=
  let t := stretch (n+1) Q r w/(divisor (Q:=Q) (r:=r) f v w q c:ℝ)
  let t' := stretch (n+1) Q r z/(divisor (Q:=Q) (r:=r) f v z q c:ℝ)
  (t/|t|) * (t'/|t'|) * correlation (remove (axis (n+1) v) (axis (n+1) w)) (remove (axis (n+1) v) (axis (n+1) z))

theorem site_det {n Q r q cut N : ℕ} {f : Form (n+3)} {v w : Point} {c : Fin (n+3)→ℤ}
    {vb : 0<v.2} {vp : v.1.Coprime v.2} (site : Site (Q:=Q) (r:=r) f v w q cut N c vb vp) :
    PairGeometry.det v.1 v.2 w.1 w.2≠0 := by
  apply raw_separate v w vb site.wb vp site.wp
  intro eq
  have sep := site.separation
  rw [eq,sub_self,abs_zero] at sep
  exact (not_lt_of_ge (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) 4))) sep

theorem signed_angle {n Q r q cut N : ℕ} {f : Form (n+3)} {v w z : Point} {c : Fin (n+3)→ℤ}
    {vb : 0<v.2} {vp : v.1.Coprime v.2}
    (l : Site (Q:=Q) (r:=r) f v w q cut N c vb vp)
    (r' : Site (Q:=Q) (r:=r) f v z q cut N c vb vp) :
    let ρ := oriented (Q:=Q) (r:=r) f v w z q c
    let τ := angle n v w z
    ρ^2+τ^2=1 ∧ |ρ|≤1 := by
  intro ρ τ
  let V := remove (axis (n+1) v) (axis (n+1) w)
  let Z := remove (axis (n+1) v) (axis (n+1) z)
  let t := stretch (n+1) Q r w/(divisor (Q:=Q) (r:=r) f v w q c:ℝ)
  let t' := stretch (n+1) Q r z/(divisor (Q:=Q) (r:=r) f v z q c:ℝ)
  have t0 : t≠0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr l.wstep)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr l.wb.ne'))) (Int.cast_ne_zero.mpr l.D0)
  have t0' : t'≠0 := div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr r'.wstep)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr r'.wb.ne'))) (Int.cast_ne_zero.mpr r'.D0)
  have V0 : V≠0 := transverse (n+1) (slope_separate v w vb l.wb (site_det l))
  have Z0 : Z≠0 := transverse (n+1) (slope_separate v z vb r'.wb (site_det r'))
  have id : ρ^2+τ^2=1 := by
    change ((t/|t|)*(t'/|t'|)*correlation V Z)^2+(sine V Z)^2=1
    rw [mul_pow,mul_pow,Wave3GPairPlaneTransfer.orientation_unit t t0,
      Wave3GPairPlaneTransfer.orientation_unit t' t0',one_mul,one_mul]
    exact sineIdentity V Z V0 Z0
  refine ⟨id,?_⟩
  apply (sq_le_sq₀ (abs_nonneg ρ) zero_le_one).mp
  rw [sq_abs,one_pow]
  linarith only [id,sq_nonneg τ]

/-- Transfer arbitrary bounded scores on a genuine pair of retained
stripped sites, with all integer chart and tilt premises discharged. -/
theorem transfer (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ {n Q r q cut : ℕ} [Fact q.Prime] (f : Form (n+3)) (v w z : Point)
      (vb : 0<v.2) (vp : v.1.Coprime v.2) (_ : v.2.Coprime q)
      (_ : multiplier Q r v≠0) (c : Fin (n+3)→ℤ)
      (l : Site (Q:=Q) (r:=r) f v w q cut N c vb vp)
      (r' : Site (Q:=Q) (r:=r) f v z q cut N c vb vp)
      (kp : 0<period w z),
    n+3≤N.size → |(v.1:ℝ)/v.2|≤1 →
    q∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c).natAbs →
    (∀u : Point,u=v ∨ u=w ∨ u=z → (u.1:ℝ)≤exp (C*H N) ∧ (u.2:ℝ)≤exp (C*H N)) →
    let k := period w z
    let x := coordinate l k kp 1
    let y := coordinate r' k kp (rightPhase n w z l.wb l.wp)
    let τ := angle n v w z
    let ρ := oriented (Q:=Q) (r:=r) f v w z q c
    thetaError (1*x.width/((signedStep (Q:=Q) (r:=r) f v w q c).natAbs*k:ℕ))≤1/2 →
    thetaError (τ*y.width/((signedStep (Q:=Q) (r:=r) f v z q c).natAbs*k:ℕ))≤1/2 →
    ∀(F G : ℕ→ℝ), (∀i,|F i|≤1) → (∀i,|G i|≤1) → ∀M : ℝ,
    |FibreWeights.mean (fun j : Tag k => joint (x.axis j.1) (y.axis j.1) ρ τ j.2)
      (fun j => F ((x.origin j.1+(((signedStep (Q:=Q) (r:=r) f v w q c).natAbs*k:ℕ):ℤ)*j.2.1).natAbs)*
        G ((y.origin j.1+(((signedStep (Q:=Q) (r:=r) f v z q c).natAbs*k:ℕ):ℤ)*j.2.2).natAbs))|≤M →
    |FibreWeights.conditioned (CoefficientLaw.raw (noise N:ℝ)) id
      {b | Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v b=Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c}
      (fun b => F (value (Q:=Q) (r:=r) f v w q c b).natAbs*
        G (value (Q:=Q) (r:=r) f v z q c b).natAbs)|≤M+exp (-(102*H N))/4 := by
  filter_upwards [Wave3GBulkPrecision.pair_tilt C C0] with N tilt
  intro n Q r q cut prime f v w z vb vp vu vstep c l r' kp degree strip mark coords k x y τ ρ ax ay F G FU GU M bound
  let P := primitive v vb vp
  let L := primitive w l.wb l.wp
  let R := primitive z r'.wb r'.wp
  let gL := content (Q:=Q) (r:=r) f v w q c
  let gR := content (Q:=Q) (r:=r) f v z q c
  have gL0 : (gL:ℤ)≠0 := Int.ofNat_ne_zero.mpr l.gpos.ne'
  have gR0 : (gR:ℤ)≠0 := Int.ofNat_ne_zero.mpr r'.gpos.ne'
  have wdet := site_det l
  have zdet := site_det r'
  have diff := Int.natAbs_pos.mp kp
  have ws := slope_separate v w vb l.wb wdet
  have zs := slope_separate v z vb r'.wb zdet
  have wz := slope_separate w z l.wb r'.wb diff
  have lw : |(w.1:ℝ)/w.2|≤1 := l.strip.trans (by norm_num)
  obtain ⟨pv1,pv2⟩ := coords v (Or.inl rfl)
  obtain ⟨pw1,pw2⟩ := coords w (Or.inr (Or.inl rfl))
  obtain ⟨pz1,pz2⟩ := coords z (Or.inr (Or.inr rfl))
  obtain ⟨basis,e1,e3,prec⟩ := tilt n P L R degree
    (by simpa only [P,primitive,Int.cast_natCast,abs_of_nonneg (show (0:ℝ)≤v.1 from Nat.cast_nonneg _)] using pv1)
    (by simpa only [P,primitive,Int.cast_natCast,abs_of_nonneg (show (0:ℝ)≤v.2 from Nat.cast_nonneg _)] using pv2)
    (by simpa only [L,primitive,Int.cast_natCast,abs_of_nonneg (show (0:ℝ)≤w.1 from Nat.cast_nonneg _)] using pw1)
    (by simpa only [L,primitive,Int.cast_natCast,abs_of_nonneg (show (0:ℝ)≤w.2 from Nat.cast_nonneg _)] using pw2)
    (by simpa only [R,primitive,Int.cast_natCast,abs_of_nonneg (show (0:ℝ)≤z.1 from Nat.cast_nonneg _)] using pz1)
    (by simpa only [R,primitive,Int.cast_natCast,abs_of_nonneg (show (0:ℝ)≤z.2 from Nat.cast_nonneg _)] using pz2)
  have noise1 : (1:ℝ)≤noise N := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have hL := Int.natAbs_pos.mp l.stepPos
  have hR := Int.natAbs_pos.mp r'.stepPos
  have model := Wave3GPhysicalPairLaw.actual f v w z vb l.wb r'.wb vp l.wp r'.wp vu l.wu r'.wu
    l.same r'.same vstep l.wstep r'.wstep diff c mark gL gR gL0 gR0 (noise N)
    (exp ((3*C+3)*H N)) M (exp (-(102*H N))/4) noise1 (exp_pos _) (by positivity)
    F G FU GU (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
    hL hR wdet zdet diff
    (by simpa only [P,L,Wave3GTriplePlane.slope,primitive,Int.cast_natCast] using ws)
    (by simpa only [P,R,Wave3GTriplePlane.slope,primitive,Int.cast_natCast] using zs)
    (by simpa only [L,R,Wave3GTriplePlane.slope,primitive,Int.cast_natCast] using wz)
    (by simpa only [P,Wave3GTriplePlane.slope,primitive,Int.cast_natCast] using strip)
    (by simpa only [L,Wave3GTriplePlane.slope,primitive,Int.cast_natCast] using lw)
    basis e3 e1 prec x y (by intro j;simp only [x,coordinate,one_mul];rfl) (by intro j;rfl)
    rfl rfl rfl rfl ax ay bound
  simpa only [stripped_read] using model

end Wave3GBulkPairGeometry

#print axioms Wave3GBulkPairGeometry.signed_angle
#print axioms Wave3GBulkPairGeometry.transfer
