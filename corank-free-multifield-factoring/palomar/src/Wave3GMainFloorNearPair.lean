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

public import Wave3GMainFloorNearSetup
public import Wave3GMainFloorGaussian
public import Wave3GMainRetimedPairDebts

@[expose] public section

noncomputable section
namespace Wave3GMainFloorNearPair

open Filter Real Finset IntegerInputScales
open OriginalMainCalibration OriginalMainNearScale OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale)
open PhysicalCentralRows PhysicalPointTest GaussianPair GaussianMarginals GaussianFibres
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open Wave3GPrivateTenMainInputs (sigma degree width top)
open scoped Topology Classical BigOperators

set_option maxRecDepth 17000
set_option maxHeartbeats 5600000

/-- Positive pair and marginal bounds on the actual retimed native
chart, with no angular-separation requirement. -/
theorem positivePair (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(B : ℚ) (g : Geometry) (n e e' : ℕ) (root : Root g n) (a : Input g n root),
    n+2=degree N → g.σ=(sigma N B:ℝ) → g.width≤(width N B (top N):ℝ) →
    a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
    let j := PhysicalPairOmission.zeroTag g n root
    let x := X g n root a j; let y := Y g n root a j
    let A := 8*(N.size:ℝ)^11*x.width; let A' := 8*(N.size:ℝ)^11*y.width
    |x.center|≤A/2 → |y.center|≤A'/2 →
    ∀o o' : Mode e e' ω ω0,
    let d := ref o.ask ⌊A⌋₊ a.h.natAbs; let d' := ref o'.ask ⌊A'⌋₊ a.h'.natAbs
    let P := (D N)^(300000:ℝ)
    let R := (N.size:ℝ)
    let U := (2*R+3)*(5*P+1)+1
    let h := a.h.natAbs
    let h' := a.h'.natAbs
    let k := root.k.natAbs
    let τ := sinAngle g n
    let Y₀ := levelY e'
    let p := PhysicalProgressionMargin.parent (test o.ask)
    let p' := PhysicalProgressionMargin.parent (test o'.ask)
    (47/50:ℝ)*H N ≤ Y₀ → Y₀ ≤ workScale N →
    h ≤ N → h' ≤ N → k ≤ N → log ((k:ℝ)/τ) ≤ 10*Y₀ →
    13 ≤ ⌊A⌋₊ → 13 ≤ ⌊A'⌋₊ →
    rootScale N ≤ 10*FixedContentBand.index e' ⌊A⌋₊ o.edge →
    FixedContentBand.index e' ⌊A⌋₊ o.edge ≤ 3*rootScale N →
    rootScale N ≤ 10*FixedContentBand.index e' ⌊A'⌋₊ o'.edge →
    FixedContentBand.index e' ⌊A'⌋₊ o'.edge ≤ 3*rootScale N →
    (∀ p₀ : ℕ,0<p₀ → p₀≤2^e → log (p₀:ℝ) ≤ 7*Y₀) →
    (workScale N+rootScale N*Y₀)/10 ≤ 15*log A-33*log (((h*k:ℕ):ℝ)/τ)-15*log (p:ℝ) →
    (workScale N+rootScale N*Y₀)/10 ≤ 15*log A'-33*log (((h'*k:ℕ):ℝ)/τ)-15*log (p':ℝ) →
    exp (-H N) ≤ d → exp (-H N) ≤ d' →

      |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root)
        (tests g n root a (test o.ask).read (test o'.ask).read)|≤8*(U^2+2)*d*d' ∧
      |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root)
        (tests g n root a (test o.ask).read (fun _ => 1))|≤8*(U*(2*R+3)+2)*d := by
  obtain ⟨T₀,C,P₀,C0,central⟩ := AllAngleGaussianField.central rh grh
  filter_upwards [Wave3GMainFloorNearSetup.setup T₀ C ω P₀ C0 ω0,
    Wave3GMainFloorGaussian.axis (1/10) 256 (by norm_num) (by norm_num),
    Wave3GMainRetimedPairDebts.gaussian_debts,geometry] with N rows geom tail geo
  intro B g n e e' root a dg σ box ux uy j x y A A' xc yc o o' d d' P R U
    h h' k τ Y₀ p p' Ylo Yhi hN h'N kN ξlog A13 A'13 uL uU vL vU pLog p₁ p₂ dL d'L
  have hp := Int.natAbs_pos.mpr a.hpos.ne'
  have h'p := Int.natAbs_pos.mpr a.h'pos.ne'
  have kp := Int.natAbs_pos.mpr (kNonzero g n root)
  obtain ⟨τp,sumτ⟩ := PhysicalPairOmission.angles g n
  have τ1 : τ≤1 := by change sinAngle g n≤1; nlinarith only [sumτ,τp,sq_nonneg (corr g n)]
  have corr1 : |corr g n|≤1 := by rw [abs_le]; constructor <;> nlinarith only [sumτ,sq_nonneg (sinAngle g n)]
  have kLog : log (k:ℝ) ≤ 10*Y₀ :=
    (log_le_log (Nat.cast_pos.mpr kp) ((le_div_iff₀ τp).mpr
      (mul_le_of_le_one_right (Nat.cast_nonneg _) τ1))).trans ξlog
  have gx := geom e' (h*k) p x.width τ (mul_pos hp kp) o.spectralParent.1 x.wp τp τ1 Ylo
    (by change (1/10:ℝ)*(workScale N+rootScale N*Y₀)≤15*log A-33*log (((h*k:ℕ):ℝ)/τ)-15*log (p:ℝ)
        linarith only [p₁])
  have gy := geom e' (h'*k) p' y.width τ (mul_pos h'p kp) o'.spectralParent.1 y.wp τp τ1 Ylo
    (by change (1/10:ℝ)*(workScale N+rootScale N*Y₀)≤15*log A'-33*log (((h'*k:ℕ):ℝ)/τ)-15*log (p':ℝ)
        linarith only [p₂])
  have mX : x.step = ((h*k:ℕ):ℝ) := by
    change (a.h:ℝ)*(k:ℝ) = _
    rw [Nat.cast_mul,show (h:ℝ)=(a.h:ℝ) by
      rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr a.hpos)]]
  have mY : y.step = ((h'*k:ℕ):ℝ) := by
    change (a.h':ℝ)*(k:ℝ) = _
    rw [Nat.cast_mul,show (h':ℝ)=(a.h':ℝ) by
      rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr a.h'pos)]]
  have ax : thetaError (1*x.width/x.step)≤1/2 := mX.symm ▸ gx.2.2.1
  have ay : thetaError (τ*y.width/y.step)≤1/2 := mY.symm ▸ gy.2.2.2.1
  have R0 : 0≤R := Nat.cast_nonneg _
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  let L := FifthSourcePositiveRows.allowance R P d
  let L' := FifthSourcePositiveRows.allowance R P d'
  have outer (j : Fin root.k.natAbs) :
      AllAngleGaussianField.Setup o.ask T₀ C P₀ h k (a.x-a.h*(j.val:ℤ))
        ((X g n root a j).mesh 1 zero_lt_one ax) (X g n root a j).center R L := by
    have cx : |(X g n root a j).center|≤A/2+R*x.width := by
      change |x.center|≤_
      exact xc.trans (le_add_of_nonneg_right (mul_nonneg R0 x.wp.le))
    exact Classical.choice (rows e e' h k x.width τ 1 o hp hN kp kN x.wp τp τ1 le_rfl
      Ylo Yhi kLog ξlog A13 uL uU pLog dL p₁ ((X g n root a j).mesh 1 zero_lt_one ax)
      (X g n root a j).center a.x a.h j.val rfl mX rfl ux cx).2
  have inner (j : Fin root.k.natAbs) (i : ℤ)
      (iMem : i∈((X g n root a j).mesh 1 zero_lt_one ax).central (X g n root a j).center R) :
      AllAngleGaussianField.Setup o'.ask T₀ C P₀ h' k (a.y-a.h'*(slopePower g n*(j.val:ℤ)))
        ((Y g n root a j).mesh τ τp ay)
        (centre (X g n root a j) (Y g n root a j) (corr g n) i) R L' := by
    have b := FifthSourcePositiveRows.centreOfMember (X g n root a j) (Y g n root a j) i corr1 ax iMem
    change _≤|y.center|+R*y.width at b
    have cy : |centre (X g n root a j) (Y g n root a j) (corr g n) i|≤A'/2+R*y.width := by
      linarith only [b,yc]
    exact Classical.choice (rows e e' h' k y.width τ τ o' h'p h'N kp kN y.wp τp le_rfl τ1
      Ylo Yhi kLog ξlog A'13 vL vU pLog d'L p₂ ((Y g n root a j).mesh τ τp ay)
      (centre (X g n root a j) (Y g n root a j) (corr g n) i)
      a.y a.h' (slopePower g n*j.val) rfl mY rfl uy cy).2
  have one := rows e e' h k x.width τ 1 o hp hN kp kN x.wp τp τ1 le_rfl
    Ylo Yhi kLog ξlog A13 uL uU pLog dL p₁ (x.mesh 1 zero_lt_one ax) x.center a.x a.h j.val rfl mX rfl ux
    (xc.trans (le_add_of_nonneg_right (mul_nonneg R0 x.wp.le)))
  have two := rows e e' h' k y.width τ τ o' h'p h'N kp kN y.wp τp le_rfl τ1
    Ylo Yhi kLog ξlog A'13 vL vU pLog d'L p₂ (y.mesh τ τp ay) y.center a.y a.h' j.val rfl mY rfl uy
    (yc.trans (le_add_of_nonneg_right (mul_nonneg R0 y.wp.le)))
  have d0 := (exp_pos _).le.trans dL
  have d'0 := (exp_pos _).le.trans d'L
  have P0' : 0≤P := rpow_nonneg (zero_le_one.trans geo.1) _
  have A0 : 0≤(2*R+3)*(5*P+1) := mul_nonneg (by linarith only [R0]) (by linarith only [P0'])
  have out (j : Fin root.k.natAbs) := central _ _ _ _ _ _ _ _ _ one.1 (outer j)
    (fun i => (PhysicalCellCover.position g n root a (j,i,0)).1)
  have inn (j : Fin root.k.natAbs) (i : ℤ) (iMem : i∈((X g n root a j).mesh 1 zero_lt_one ax).central (X g n root a j).center R) :=
    central _ _ _ _ _ _ _ _ _ two.1 (inner j i iMem) (fun z => (PhysicalCellCover.position g n root a (j,0,z)).2)
  have raw := PhysicalPositiveLaw.fromCentral g n root a (test o.ask).read (test o'.ask).read
    (test o.ask).unit (test o'.ask).unit R0 (mul_nonneg A0 d0) (mul_nonneg A0 d'0) ax ay out inn
  have rowConst (v : Mesh) (c : ℝ) : (∑ _i∈v.central c R,(1:ℝ))≤v.scale*(2*R+2) := by
    have q : GaussianFibres.gaussian v.width 0=1 := by simp [GaussianFibres.gaussian]
    have q' : v.w v.origin 0=1 := by
      change GaussianFibres.gaussian v.width (v.origin+v.step*(0:ℤ)-v.origin)=1
      simpa only [Int.cast_zero,mul_zero,add_zero,sub_self] using q
    have z := ((v.bounds v.origin).1).le_tsum (0:ℤ) (fun i _ => (v.w_pos v.origin i).le)
    rw [q'] at z
    have flat := z.trans (v.bounds v.origin).2.2
    have h := GaussianProxyMoment.windowCard v.step_pos v.width_pos R0 (a:=v.origin) (c:=c)
    simp only [sum_const,nsmul_eq_mul,mul_one]
    change ((v.central c R).card:ℝ)≤_
    apply h.trans
    change 1≤2*(v.width/v.step) at flat
    change 1+2*R*v.width/v.step≤(v.width/v.step)*(2*R+2)
    rw [mul_div_assoc]
    linarith only [flat]
  have marg := PhysicalPositiveLaw.fromCentral g n root a (test o.ask).read (fun _ => 1)
    (test o.ask).unit (fun _ => ⟨zero_le_one,le_rfl⟩) R0 (mul_nonneg A0 d0)
    (show 0≤2*R+2 by linarith only [R0]) ax ay out (fun j i _ => rowConst _ _)
  obtain ⟨far,dist⟩ := tail B g n dg box σ
  have Hg : 0≤FifthRadialDensity.stripDebt N := by
    change 0≤4096*H N+80*(D N)^(13/100:ℝ)
    linarith only [H0,rpow_nonneg (zero_le_one.trans geo.1) (13/100:ℝ)]
  have split : exp (-(FifthRadialDensity.stripDebt N+H N))≤exp (-H N) := exp_le_exp.mpr (by linarith only [Hg])
  have prod : exp (-(FifthRadialDensity.stripDebt N+H N))≤d*d' := by
    have paid := mul_le_mul dL d'L (exp_pos _).le d0
    rw [←exp_add] at paid
    refine (exp_le_exp.mpr ?_).trans paid
    change -(4096*H N+80*(D N)^(13/100:ℝ)+H N)≤_
    linarith only [H0,rpow_nonneg (zero_le_one.trans geo.1) (13/100:ℝ)]
  let tailR := GaussianSlice.tail R
  have t0' : 0≤tailR := (exp_pos _).le
  have l₁ : 4*tailR≤d := by change 64*tailR≤_ at far;linarith only [far,split,dL,t0']
  have l₂ : 4*tailR≤d' := by change 64*tailR≤_ at far;linarith only [far,split,d'L,t0']
  have l₃ : 8*tailR≤2*(d*d') := by change 64*tailR≤_ at far;linarith only [far,prod,t0']
  have qdist : (1+err g)^n/(1-err g)^n≤2 := by
    have z := split.trans (exp_le_one_iff.mpr (neg_nonpos.mpr H0))
    linarith only [dist,z]
  have a₁ : L+4*tailR≤U*d := by dsimp only [L,U,FifthSourcePositiveRows.allowance];nlinarith only [l₁]
  have a₂ : L'+4*tailR≤U*d' := by dsimp only [L',U,FifthSourcePositiveRows.allowance];nlinarith only [l₂]
  have c₁ := mul_le_mul a₁ a₂ (add_nonneg (mul_nonneg A0 d'0) (mul_nonneg (by norm_num) t0'))
    (mul_nonneg (by dsimp only [U];linarith only [A0]) d0)
  have area : 0≤4*((L+4*tailR)*(L'+4*tailR)+8*tailR) := mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (add_nonneg (mul_nonneg A0 d0) (mul_nonneg (by norm_num) t0'))
      (add_nonneg (mul_nonneg A0 d'0) (mul_nonneg (by norm_num) t0'))) (mul_nonneg (by norm_num) t0'))
  refine ⟨raw.trans ?_,marg.trans ?_⟩
  · apply (mul_le_mul_of_nonneg_right qdist area).trans
    nlinarith only [c₁,l₃]
  · have l₀ : 4*tailR≤1 := by
      have z := split.trans (exp_le_one_iff.mpr (neg_nonpos.mpr H0))
      change 64*tailR≤_ at far
      linarith only [far,z,t0']
    have m1 : 2*R+2+4*tailR≤2*R+3 := by linarith only [l₀]
    have m2 := mul_le_mul a₁ m1 (add_nonneg (show 0≤2*R+2 by linarith only [R0]) (mul_nonneg (by norm_num) t0'))
      (mul_nonneg (by dsimp only [U];linarith only [A0]) d0)
    have area : 0≤4*((L+4*tailR)*(2*R+2+4*tailR)+8*tailR) :=
      mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (add_nonneg (mul_nonneg A0 d0) (mul_nonneg (by norm_num) t0'))
        (add_nonneg (by linarith only [R0]) (mul_nonneg (by norm_num) t0'))) (mul_nonneg (by norm_num) t0'))
    apply (mul_le_mul_of_nonneg_right qdist area).trans
    nlinarith only [m2,l₁]


end Wave3GMainFloorNearPair

#print axioms Wave3GMainFloorNearPair.positivePair
