/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GBulkPairGeometry
public import Wave3GBulkProxy
public import OriginalMainVolumeBudget
import all OriginalMainVolumeBudget

@[expose] public section

noncomputable section
namespace Wave3GBulkFarMoment

open Real Filter GaussianFibres GaussianMarginals GaussianSlice CoefficientFibres FieldIncidences
open IntegerInputScales AuxiliaryPrintedScales OriginalUniformSignedScales PhysicalPointTest
open Wave3GBulkCandidate Wave3GBulkCoupled Wave3GBulkPairGeometry Wave3GProjectedGridIntegral
open Wave3GPhysicalAxes (primitive)
open FifthSourceIdealPair (multiplier)
open FifthOwnRationalPopulation (rootScale workScale timeTop)
open scoped Classical Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

theorem coordinate_eq {k h : ℕ} (x y : Coordinate k h) (origin : ∀j,x.origin j=y.origin j)
    (center : x.center=y.center) (width : x.width=y.width) : x=y := by
  cases x
  cases y
  rw [Coordinate.mk.injEq]
  exact ⟨funext origin,center,width⟩

/-- Signed bulk moments on separated slopes, on the actual reached
ancestor law and for the partner-independent scalar residuals. -/
theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ {n Q r q e : ℕ} [Fact q.Prime] (f : Form (n+3)) (v w z : Point)
      (vb : 0<v.2) (vp : v.1.Coprime v.2) (_ : v.2.Coprime q)
      (_ : multiplier Q r v≠0) (c : Fin (n+3)→ℤ)
      (_ : Site (Q:=Q) (r:=r) f v w q (2^e) N c vb vp)
      (_ : Site (Q:=Q) (r:=r) f v z q (2^e) N c vb vp),
    w≠z → n+3≤N.size → ((n+3:ℕ):ℝ)≤2048*rootScale N →
    |(v.1:ℝ)/v.2|≤1 → q∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c).natAbs →
    (∀u : Point,u=v ∨ u=w ∨ u=z → (u.1:ℝ)≤exp (C*H N) ∧ (u.2:ℝ)≤exp (C*H N)) →
    log (w.2:ℝ)≤H N → log (z.2:ℝ)≤H N → period w z≤N →
    (1/2:ℝ)*H N≤levelY e → 2*levelY e≤workScale N →
    Priced (Q:=Q) (r:=r) f v w q N e c → Priced (Q:=Q) (r:=r) f v z q N e c →
    1/(ShortDescent.angleBins N:ℝ)≤|(z.1:ℝ)/z.2-(w.1:ℝ)/w.2| →
    let X (u : Point) := radius (Q:=Q) (r:=r) f v u q N c
    let h (u : Point) := (signedStep (Q:=Q) (r:=r) f v u q c).natAbs
    let b (u : Point) := X u/(((2^e:ℕ):ℝ)^(256:ℝ))
    (∀u : Point,u=w ∨ u=z → ∀i : ℕ,b u/2 ≤ i → (i:ℝ)≤X u →
      0 < i ∧ rootScale N≤10*FixedContentBand.index e i 1 ∧ FixedContentBand.index e i 1≤3*rootScale N ∧
      exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens e i 1) →
    let F (u : Point) (b : Fin (n+3)→ℤ) := Wave3GBulkProxy.residual n N e (h u) (X u)
      (value (Q:=Q) (r:=r) f v u q c b).natAbs
    |FibreWeights.conditioned (CoefficientLaw.raw (noise N:ℝ)) id
      {b | Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v b=Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c}
      (fun b => F w b*F z b)|≤(D N)^(-8*B N+800001)*
        (density (Q:=Q) (r:=r) f v w q N e c*density (Q:=Q) (r:=r) f v z q N e c) := by
  obtain ⟨J,J0,construction⟩ := Wave3GAncestorCertificate.construct rh grh
  obtain ⟨ν,T,vr,u₀,K,P₀,K0,signed⟩ := Wave3GProjectedSignedScore.projected rh grh (maxTilt 2048) J
    (power 2048) 2 (by norm_num [maxTilt]) J0 (by norm_num [power]) (by norm_num)
  filter_upwards [Wave3GBulkPairGeometry.transfer C C0,construction ν T vr u₀ P₀,signed,
    Wave3GProjectedAngleBudget.actual,Wave3GProjectedTailPrice.price,
    Wave3GProjectedOscillation.price (8*2048^2),OriginalMainVolumeBudget.normalize K K0,
    timeTop.eventually_ge_atTop 0] with N transfer cert signed angles tails osc normalize H0
  intro n Q r q e prime f v w z vb vp vu vstep c l r' ne degree dCap strip mark coords wLog zLog kN
    Ylo Yhi lp rp gap X h b endpoints F
  let k := period w z
  have kp : 0<k := Int.natAbs_pos.mpr (raw_separate w z l.wb r'.wb l.wp r'.wp ne)
  let phase := rightPhase n w z l.wb l.wp
  let x := coordinate l k kp 1
  let y := coordinate r' k kp phase
  let ρ := oriented (Q:=Q) (r:=r) f v w z q c
  let τ := angle n v w z
  let s := (w.1:ℝ)/w.2
  let t := (z.1:ℝ)/z.2
  let r0 := exp (-(printedMeshCost N 100 ((n+3:ℕ):ℝ)))
  let W := 32*(N.size:ℝ)^11
  let δ := 16*(N.size:ℝ)^11*r0
  let R := 4*(N.size:ℝ)^11
  let S := 32*257*L N
  let Y := levelY e
  let o : Request e := .ordinary
  let ξ := exp (-(100*H N))
  have s1 : |s|≤1 := l.strip.trans (by norm_num)
  have t1 : |t|≤1 := r'.strip.trans (by norm_num)
  have ta : t≠(v.1:ℝ)/v.2 := (slope_separate v z vb r'.wb (site_det r')).symm
  have ts : t≠s := (slope_separate w z l.wb r'.wb (Int.natAbs_pos.mp kp)).symm
  obtain ⟨τp,τ1,τLog,kLog,_,periodH,farAngle⟩ := angles n e ((v.1:ℝ)/v.2) w z dCap Ylo l.wb r'.wb
    wLog zLog strip s1 t1 ta ts kp
  obtain ⟨angleEq,angleBound⟩ := signed_angle l r'
  have lSigned := (lp.spectral k τ kp τp τ1 periodH).2
  have rSigned := (rp.spectral k τ kp τp τ1 periodH).2
  obtain ⟨_,Xw,coverW,_,_,_,_,l0,lτ,tailL⟩ := tails (h w) k e l.stepPos kp x.width x.center τ
    x.widthPos τp Ylo l.centerCap τLog lSigned
  obtain ⟨_,Xz,coverZ,_,_,_,_,r0',rτ,tailR⟩ := tails (h z) k e r'.stepPos kp y.width y.center τ
    y.widthPos τp Ylo r'.centerCap τLog rSigned
  have R0 : 0≤R := by positivity
  have cw : |x.center|≤X w := (le_add_of_nonneg_right (mul_nonneg R0 x.widthPos.le)).trans coverW
  have cz : |y.center|≤X z := (le_add_of_nonneg_right (mul_nonneg R0 y.widthPos.le)).trans coverZ
  have Y0 : 0≤Y := (mul_nonneg (by norm_num) H0).trans Ylo
  have Ywork : Y≤workScale N := by linarith only [Yhi,Y0]
  have d1 : (1:ℝ)≤(n+3:ℕ) := Nat.one_le_cast.mpr (by omega)
  have radW (u : ℕ) := endpoints w (Or.inl rfl) u
  have radZ (u : ℕ) := endpoints z (Or.inr rfl) u
  let lP := primitive w l.wb l.wp
  let rP := primitive z r'.wb r'.wp
  have slopeUnit : phase.natAbs.Coprime k :=
    Wave3GAncestorCertificate.slopePowerUnit lP.a lP.b rP.a rP.b lP.u lP.v rP.u rP.v lP.bezout rP.bezout (n+1)
  obtain ⟨G,lC,lGrid,lCenter,lWidth,lOrigin,_⟩ := cert e k (h w) (n+3) kp l.stepPos
    (signedStep (Q:=Q) (r:=r) f v w q c) (start (Q:=Q) (r:=r) f v w q c) 1 rfl x.width x.center x.widthPos
    cw Xw Ylo Ywork d1 dCap lp.strideBound kN kLog l.startUnit.symm (by simp) lSigned radW
  obtain ⟨G',rC,rGrid,rCenter,rWidth,rOrigin,_⟩ := cert e k (h z) (n+3) kp r'.stepPos
    (signedStep (Q:=Q) (r:=r) f v z q c) (start (Q:=Q) (r:=r) f v z q c) phase rfl y.width y.center y.widthPos
    cz Xz Ylo Ywork d1 dCap rp.strideBound kN kLog r'.startUnit.symm slopeUnit rSigned radZ
  have lAxis : lC.axis=x := coordinate_eq _ _ (fun j => lOrigin j) lCenter lWidth
  have rAxis : rC.axis=y := coordinate_eq _ _ (fun j => rOrigin j) rCenter rWidth
  have lRes : lC.residual=Wave3GBulkProxy.residual n N e (h w) (X w) := by
    rw [Wave3GProjectedProxy.residual_at_radius lC G lGrid]
    rfl
  have rRes : rC.residual=Wave3GBulkProxy.residual n N e (h z) (X z) := by
    rw [Wave3GProjectedProxy.residual_at_radius rC G' rGrid]
    rfl
  have innerW : (PhysicalGeometricCells.node lC.grid.X lC.grid.r lC.grid.J:ℝ)≤2*b w := by
    rw [lGrid]
    exact G.inner
  have innerZ : (PhysicalGeometricCells.node rC.grid.X rC.grid.r rC.grid.J:ℝ)≤2*b z := by
    rw [rGrid]
    exact G'.inner
  have bW : 0≤2*b w := mul_nonneg (by norm_num)
    (div_nonneg ((by norm_num : (0:ℝ)≤2).trans Xw) (rpow_nonneg (Nat.cast_nonneg _) _))
  have bZ : 0≤2*b z := mul_nonneg (by norm_num)
    (div_nonneg ((by norm_num : (0:ℝ)≤2).trans Xz) (rpow_nonneg (Nat.cast_nonneg _) _))
  have cW : |lC.axis.center|+R*lC.axis.width≤lC.grid.X := by
    rw [lAxis,lGrid,G.outer]
    exact coverW
  have cZ : |rC.axis.center|+R*rC.axis.width≤rC.grid.X := by
    rw [rAxis,rGrid,G'.outer]
    exact coverZ
  have Wp : 0≤W := by positivity
  have δp : 0≤δ := by positivity
  obtain ⟨ηHalf,ηSmall⟩ := osc ((n+3:ℕ):ℝ) τ d1 τp (farAngle gap)
  have Xwp : 0<⌊X w⌋₊ := (by decide : 0<(13:ℕ)).trans_le lp.large
  have Xzp : 0<⌊X z⌋₊ := (by decide : 0<(13:ℕ)).trans_le rp.large
  have L0 : thetaError (1*lC.axis.width/((h w*k:ℕ):ℝ))≤1/2 := by rw [lAxis];exact l0
  have Rτ : thetaError (τ*rC.axis.width/((h z*k:ℕ):ℝ))≤1/2 := by rw [rAxis];exact rτ
  have Lτ : thetaError (τ*lC.axis.width/((h w*k:ℕ):ℝ))≤1/2 := by rw [lAxis];exact lτ
  have R1 : thetaError (1*rC.axis.width/((h z*k:ℕ):ℝ))≤1/2 := by rw [rAxis];exact r0'
  have price := signed kp o o Y Y W δ S ρ τ R (2*b w) (2*b z) lC rC
    Xwp Xzp angleBound τp τ1 angleEq Wp δp R0 bW bZ ηHalf ηSmall
    innerW cW innerZ cZ L0 Rτ Lτ R1
  let U := SignedPhysicalPlane.bound o N ⌊X w⌋₊ (h w) K (power 2048) S
  let V := SignedPhysicalPlane.bound o N ⌊X z⌋₊ (h z) K (power 2048) S
  have charge :
      64*tail R+8*((h w*k:ℕ)+2*(2*b w))/x.width+8*((h z*k:ℕ)+2*(2*b z))/y.width≤2*ξ := by
    change 32*tail R+8*((h w*k:ℕ)+2*(2*b w))/x.width≤ξ at tailL
    change 32*tail R+8*((h z*k:ℕ)+2*(2*b z))/y.width≤ξ at tailR
    linarith only [tailL,tailR]
  have leftUnit : ∀m,|Wave3GBulkProxy.residual n N e (h w) (X w) m|≤1 :=
    lRes ▸ Wave3GProjectedProxy.residual_unit lC
  have rightUnit : ∀m,|Wave3GBulkProxy.residual n N e (h z) (X z) m|≤1 :=
    rRes ▸ Wave3GProjectedProxy.residual_unit rC
  let fL := Wave3GBulkProxy.residual n N e (h w) (X w)
  let fR := Wave3GBulkProxy.residual n N e (h z) (X z)
  have model : |FibreWeights.mean (fun j : Tag k => joint (x.axis j.1) (y.axis j.1) ρ τ j.2)
      (fun j => fL (x.origin j.1+((h w*k:ℕ):ℤ)*j.2.1).natAbs*
        fR (y.origin j.1+((h z*k:ℕ):ℤ)*j.2.2).natAbs)|≤74*(U*V)*(D N)^(-8*B N)+2*ξ := by
    have p := price.trans (add_le_add le_rfl (show 64*tail R+8*((h w*k:ℕ)+2*(2*b w))/lC.axis.width+
      8*((h z*k:ℕ)+2*(2*b z))/rC.axis.width≤2*ξ by rw [lAxis,rAxis];exact charge))
    have rx : 8*(N.size:ℝ)^11*x.width=X w := rfl
    have ry : 8*(N.size:ℝ)^11*y.width=X z := rfl
    simpa only [lAxis,rAxis,lRes,rRes,rx,ry,fL,fR,U,V] using p
  have actual := transfer f v w z vb vp vu vstep c l r' kp degree strip mark coords l0 rτ fL fR leftUnit rightUnit _ model
  have prec : exp (-(102*H N))/4≤ξ := (div_le_self (exp_pos _).le (by norm_num)).trans
    (exp_le_exp.mpr (by linarith only [H0]))
  have ideal := actual.trans (show 74*(U*V)*(D N)^(-8*B N)+2*ξ+exp (-(102*H N))/4≤
    74*(U*V)*(D N)^(-8*B N)+3*ξ by linarith only [prec])
  have norm := normalize e e ⌊X w⌋₊ ⌊X z⌋₊ (h w) (h z) o o _ lp.strideBound rp.strideBound lp.dLower rp.dLower ideal
  exact norm.trans_eq (by dsimp only [ref,o,density];ring)

end Wave3GBulkFarMoment

#print axioms Wave3GBulkFarMoment.actual
