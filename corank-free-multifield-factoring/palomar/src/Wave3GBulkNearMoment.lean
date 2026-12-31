/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GBulkPairGeometry

@[expose] public section

noncomputable section
namespace Wave3GBulkNearMoment

open Real Filter GaussianFibres GaussianMarginals CoefficientFibres FieldIncidences KernelSmoothing
open IntegerInputScales AuxiliaryPrintedScales OriginalUniformSignedScales PhysicalPointTest
open Wave3GBulkCandidate Wave3GBulkCoupled Wave3GBulkPairGeometry Wave3GProjectedGridIntegral
open Wave3GAncestorLaw (evaluation)
open FifthSourceIdealPair (multiplier)
open FifthOwnRationalPopulation (rootScale workScale timeTop)
open scoped Classical Topology
set_option maxHeartbeats 3800000
set_option maxRecDepth 17000

/-- The all-angle positive score bound on the literal fixed-field
coefficient law restricted to one reached exact ancestor. -/
theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ {n Q r q e : ℕ} [Fact q.Prime] (f : Form (n+3)) (v w z : Point)
      (vb : 0<v.2) (vp : v.1.Coprime v.2) (_ : v.2.Coprime q)
      (_ : multiplier Q r v≠0) (c : Fin (n+3)→ℤ) ,
    Site (Q:=Q) (r:=r) f v w q (2^e) N c vb vp →
    Site (Q:=Q) (r:=r) f v z q (2^e) N c vb vp →
    w≠z → n+3≤N.size → ((n+3:ℕ):ℝ)≤2048*rootScale N →
    |(v.1:ℝ)/v.2|≤1 → q∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c).natAbs →
    (∀u : Point,u=v ∨ u=w ∨ u=z → (u.1:ℝ)≤exp (C*H N) ∧ (u.2:ℝ)≤exp (C*H N)) →
    log (w.2:ℝ)≤H N → log (z.2:ℝ)≤H N → period w z≤N →
    (1/2:ℝ)*H N≤levelY e → 2*levelY e≤workScale N →
    Priced (Q:=Q) (r:=r) f v w q N e c → Priced (Q:=Q) (r:=r) f v z q N e c →
    let F (u : Point) (b : Fin (n+3)→ℤ) := (test (.ordinary (e:=e))).read
      (value (Q:=Q) (r:=r) f v u q c b).natAbs
    |FibreWeights.conditioned (CoefficientLaw.raw (noise N:ℝ)) id
      {b | Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v b=Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c}
      (fun b => F w b*F z b)|≤(D N)^(600014:ℝ)*
        (density (Q:=Q) (r:=r) f v w q N e c*density (Q:=Q) (r:=r) f v z q N e c)+3*exp (-(100*H N))/4 := by
  filter_upwards [Wave3GBulkPairGeometry.transfer C C0,Wave3GProjectedNearLaw.positive rh grh,
    Wave3GProjectedNearLaw.coefficient_price,Wave3GProjectedAngleBudget.actual,Wave3GProjectedTailPrice.price,
    timeTop.eventually_ge_atTop 0] with N transfer positive coefficient angles tails H0
  intro n Q r q e prime f v w z vb vp vu vstep c l r' ne degree dCap strip mark coords wLog zLog kN
    Ylo Yhi lp rp F
  let k := period w z
  let h := (signedStep (Q:=Q) (r:=r) f v w q c).natAbs
  let h' := (signedStep (Q:=Q) (r:=r) f v z q c).natAbs
  have kp : 0<k := Int.natAbs_pos.mpr (raw_separate w z l.wb r'.wb l.wp r'.wp ne)
  let x := coordinate l k kp 1
  let y := coordinate r' k kp (rightPhase n w z l.wb l.wp)
  let ρ := oriented (Q:=Q) (r:=r) f v w z q c
  let τ := angle n v w z
  let s := (w.1:ℝ)/w.2
  let t := (z.1:ℝ)/z.2
  have s1 : |s|≤1 := l.strip.trans (by norm_num)
  have t1 : |t|≤1 := r'.strip.trans (by norm_num)
  have ta : t≠(v.1:ℝ)/v.2 := (slope_separate v z vb r'.wb (site_det r')).symm
  have ts : t≠s := (slope_separate w z l.wb r'.wb (Int.natAbs_pos.mp kp)).symm
  obtain ⟨τp,τ1,τLog,kLog,periodY,periodH,_⟩ := angles n e ((v.1:ℝ)/v.2) w z dCap Ylo l.wb r'.wb
    wLog zLog strip s1 t1 ta ts kp
  have angleBound := (signed_angle l r').2
  obtain ⟨lSpec,lSigned⟩ := lp.spectral k τ kp τp τ1 periodH
  obtain ⟨rSpec,rSigned⟩ := rp.spectral k τ kp τp τ1 periodH
  have tailL := tails h k e l.stepPos kp x.width x.center τ x.widthPos τp Ylo l.centerCap τLog lSigned
  have tailR := tails h' k e r'.stepPos kp y.width y.center τ y.widthPos τp Ylo r'.centerCap τLog rSigned
  have ax := tailL.2.2.2.2.2.2.2.1
  have ay := tailR.2.2.2.2.2.2.2.2.1
  have xUnit (j : Fin k) : h.Coprime (x.origin j).natAbs := shifted_unit h _ _ rfl l.startUnit _
  have yUnit (j : Fin k) : h'.Coprime (y.origin j).natAbs := shifted_unit h' _ _ rfl r'.startUnit _
  have price := positive e k h h' kp x y ρ τ l.stepPos lp.strideBound r'.stepPos rp.strideBound kN
    τp τ1 angleBound lp.large rp.large Ylo Yhi lp.dLower rp.dLower lp.indexLow lp.indexHigh rp.indexLow rp.indexHigh
    kLog periodY l.centerCap r'.centerCap lSpec rSpec xUnit yUnit ax ay
  let test' := (test (.ordinary (e:=e))).read
  let score (j : Tag k) := test' (x.origin j.1+((h*k:ℕ):ℤ)*j.2.1).natAbs*
    test' (y.origin j.1+((h'*k:ℕ):ℤ)*j.2.2).natAbs
  let weights (j : Tag k) := joint (x.axis j.1) (y.axis j.1) ρ τ j.2
  have w0 (j : Tag k) : 0≤weights j := (exp_pos _).le
  have s0 (j : Tag k) : 0 ≤ score j := mul_nonneg ((test (.ordinary (e:=e))).unit _).1 ((test (.ordinary (e:=e))).unit _).1
  have mean0 : 0≤FibreWeights.mean weights score :=
    div_nonneg (tsum_nonneg fun j => mul_nonneg (w0 j) (s0 j)) (tsum_nonneg w0)
  let d := density (Q:=Q) (r:=r) f v w q N e c
  let d' := density (Q:=Q) (r:=r) f v z q N e c
  let ξ := exp (-(100*H N))
  have d0 : 0≤d := (exp_pos _).le.trans lp.dLower
  have d0' : 0≤d' := (exp_pos _).le.trans rp.dLower
  have model : |FibreWeights.mean weights score|≤(D N)^(600014:ℝ)*(d*d')+ξ/2 := by
    rw [abs_of_nonneg mean0]
    apply price.trans
    let A := (2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1
    have c := mul_le_mul_of_nonneg_right coefficient (mul_nonneg d0 d0')
    change 4*A^2*(d*d')≤ _ at c
    have eq : 4*A^2*d*d'=4*A^2*(d*d') := by ring
    exact add_le_add (eq.le.trans c) le_rfl
  have unit (i : ℕ) : |test' i|≤1 := by
    obtain ⟨h,k⟩ := (test (.ordinary (e:=e))).unit i
    rw [abs_of_nonneg h]
    exact k
  have reached := transfer f v w z vb vp vu vstep c l r' kp degree strip mark coords ax ay test' test' unit unit _ model
  have prec : exp (-(102*H N))/4≤ξ/4 :=
    div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith only [H0])) (by norm_num)
  exact reached.trans (by linarith only [prec])

end Wave3GBulkNearMoment

#print axioms Wave3GBulkNearMoment.actual
