/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's OriginalMainPhysicalVolume and OriginalUniformCellGeometry.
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

public import Wave3GMainFloorPreparedCells
public import Wave3GMainFloorGaussian
public import Wave3GMainRetimedPairDebts
public import Wave3GMainRetimedAxisShape
import all OriginalMainPhysicalVolume

@[expose] public section

noncomputable section
namespace Wave3GMainFloorIdealPair

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid CoefficientCellLaw
open PhysicalPointTest OriginalMainCalibration OriginalUniformSignedScales
open OriginalUniformCellGeometry PhysicalGeometricCells PhysicalSignedPartition SignedCellTransport
open PositiveRetainedRectangle SignedPhysicalPlane GaussianFibres SignedPhysicalScore PhysicalArithmeticRectangle
open scoped Classical Topology

set_option maxHeartbeats 2800000

open Wave3GMainRetimedIdealPair (AxisBounds)
open private tagUnit from OriginalMainPhysicalVolume
set_option maxRecDepth 18000

private theorem scalar_width {m P : ℕ} {X r b W aY : ℝ} (G : Mesh m X r b)
    (bp : 0 < b) (rp : 0 < r) (mp : 0 < m) (W0 : 0 ≤ W) (Y0 : 0 ≤ aY)
    (margin : (W+aY)/20 ≤ 15*log X-33*log (m:ℝ)-15*log (P:ℝ))
    (trim : 32*((W+aY)/1280)+32*(log X-(log (r*b)-log 4)) ≤ 
      15*log X-33*log (m:ℝ)-15*log (P:ℝ)) (i : Slot G.grid) :
    aY ≤ 2048*log (((chart G.grid i).len:ℝ)/m) := by
  obtain ⟨_,lp,_,_,len,_⟩ := chartBounds G i bp rp
  rw [log_div (Nat.cast_pos.mpr lp).ne' (Nat.cast_pos.mpr mp).ne']
  have m0 := log_natCast_nonneg m
  have p0 := log_natCast_nonneg P
  linarith only [margin,trim,len,m0,p0,W0,Y0]

/-- Reuse the verified signed physical plane on the literal retimed
Gaussian pair. The only site-specific premises are the deterministic
spectral, saddle, and reference bounds at the chosen routed cap. -/
theorem signed_volume (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (ω : ℝ) (ω0 : 0 < ω) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ {B : ℚ}
      (g : Geometry) (n e e' : ℕ) (root : Root g n) (a : Input g n root)
      (_form : PhysicalCommonContent.FieldForm g n root a) (m m' : Mode e e' ω ω0),
    n+2=Wave3GPrivateTenMainInputs.degree N →
    g.width ≤ (Wave3GPrivateTenMainInputs.width N B (Wave3GPrivateTenMainInputs.top N):ℝ) →
    g.σ=(Wave3GPrivateTenMainInputs.sigma N B:ℝ) →
    let x := X g n root a (PhysicalPairOmission.zeroTag g n root)
    let y := Y g n root a (PhysicalPairOmission.zeroTag g n root)
    let A := 8*(N.size:ℝ)^11*x.width
    let A' := 8*(N.size:ℝ)^11*y.width
    let h := a.h.natAbs
    let h' := a.h'.natAbs
    let k := root.k.natAbs
    let τ := sinAngle g n
    let Y₀ := levelY e'
    let p := PhysicalProgressionMargin.parent (test m.ask)
    let p' := PhysicalProgressionMargin.parent (test m'.ask)
    (47/50:ℝ)*H N ≤ Y₀ → Y₀ ≤ workScale N →
    h ≤ N → h' ≤ N → k ≤ N → log (k:ℝ) ≤ 10*Y₀ →
    h.Coprime a.x.natAbs → h'.Coprime a.y.natAbs →
    |(g.a:ℝ)/g.b| ≤ 11/12 → |(g.A:ℝ)/g.B| ≤ 11/12 →
    1/(ShortDescent.angleBins N:ℝ) ≤ |(g.A:ℝ)/g.B-(g.a:ℝ)/g.b| →
    |x.center| ≤ A/2 → |y.center| ≤ A'/2 → 1 ≤ A → 1 ≤ A' →
    (∀ p₀ : ℕ,0 < p₀ → p₀ ≤ 2^e → log (p₀:ℝ) ≤ 7*Y₀) →
    AxisBounds N e e' A → AxisBounds N e e' A' →
    (workScale N+rootScale N*Y₀)/20 ≤ 15*log A-33*log (((h*k:ℕ):ℝ)/τ)-15*log (p:ℝ) →
    (workScale N+rootScale N*Y₀)/20 ≤ 15*log A'-33*log (((h'*k:ℕ):ℝ)/τ)-15*log (p':ℝ) →
    ∃ G : Grid (h*k),∃ G' : Grid (h'*k),
      let r := exp (-(printedMeshCost N 100 ((n:ℝ)+2)))
      let left := SinglePointResidual.read m.ask h N G.J 2 G.X G.r
      let right := SinglePointResidual.read m'.ask h' N G'.J 2 G'.X G'.r
      let Z := 32*257*L N
      let W := bound m.ask N ⌊A⌋₊ h C (power 2048) Z
      let W' := bound m'.ask N ⌊A'⌋₊ h' C (power 2048) Z
      G.X=A ∧ G'.X=A' ∧ G.r=r ∧ G'.r=r ∧
      G.J=radialCount A r (A/(((2^e':ℕ):ℝ)^(256:ℝ))) ∧
      G'.J=radialCount A' r (A'/(((2^e':ℕ):ℝ)^(256:ℝ))) ∧
      (∀ z,|left z| ≤ 1 ∧ |right z| ≤ 1) ∧
      |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root)
        (tests g n root a left right)| ≤ 
        74*(W*W')*(D N)^(-8*IntegerInputScales.B N)+3*exp (-(100*H N)) := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  obtain ⟨J,J0,prepare⟩ := Wave3GMainFloorPreparedCells.prepare rh grh ω ω0
  obtain ⟨v,T,vr,u₀,C,P₀,C0,plane⟩ := SignedPhysicalPlane.fromRH rh cg
    (maxTilt 2048) J (power 2048) 2 (by norm_num [maxTilt]) J0 (by norm_num [power]) (by norm_num)
  refine ⟨C,C0,?_⟩
  have dp : (0:ℝ) < Wave3GPrivateTenMainInputs.δ := by
    norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [plane,prepare v T vr u₀ P₀,Wave3GMainRetimedPairCells.native_cells,
    Wave3GMainFloorGaussian.axis (1/20) 256 (by norm_num) (by norm_num),
    OriginalUniformGaussianEnvelope.angular 100 (by norm_num),
    OriginalUniformCellGeometry.spectralGrid 2048 100 256 (1/20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    Wave3GMainRetimedPairDebts.gaussian_debts,(ActualFieldDegree.scale dp).1.eventually
      (gt_mem_nhds (by norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10] :
        Wave3GPrivateTenMainInputs.δ < 1)),
    scaleTop.eventually_ge_atTop 1,timeTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ),geometry] with
    N plane prep cells axis osc mesh debts deg small H1 np geo
  intro B g n e e' root a form m m' dn wid sig x y A A' h h' k τ Y₀ p p' yL yU hN h'N kN kLog
    ul ur la ra gap xc yc Ap A'p pLog sx sy sp sp'
  let j := PhysicalPairOmission.zeroTag g n root
  let d : ℝ := n+2
  let r := exp (-(printedMeshCost N 100 d))
  let oscR := 32*(N.size:ℝ)^11
  let oscδ := 16*(N.size:ℝ)^11*r
  let debt := (workScale N+rootScale N*Y₀)/1280
  let b := A/(((2^e':ℕ):ℝ)^(256:ℝ))
  let b' := A'/(((2^e':ℕ):ℝ)^(256:ℝ))
  let Z := 32*257*L N
  have kp : 0 < k := Int.natAbs_pos.mpr (kNonzero g n root)
  have hp : 0 < h := Int.natAbs_pos.mpr a.hpos.ne'
  have hp' : 0 < h' := Int.natAbs_pos.mpr a.h'pos.ne'
  have τp := (PhysicalPairOmission.angles g n).1
  have τ1 : τ ≤ 1 := by
    have h := (PhysicalPairOmission.angles g n).2
    change (corr g n)^2+τ^2=1 at h
    nlinarith only [h,sq_nonneg (corr g n),τp.le]
  have ppos := m.spectralParent.1
  have ppos' := m'.spectralParent.1
  have jpos := Nat.size_pos.mpr np
  have Rp : 0 < rootScale N := zero_lt_one.trans_le small
  have Ypos : 0 < Y₀ := by linarith only [yL,H1]
  have W0 : 0 ≤ workScale N := mul_nonneg Rp.le (zero_le_one.trans H1)
  have pos : 0 < A := zero_lt_one.trans_le Ap
  have pos' : 0 < A' := zero_lt_one.trans_le A'p
  have fit : d ≤ 2048*rootScale N := by
    change (Wave3GPrivateTenMainInputs.degree N:ℝ)/rootScale N < 1 at deg
    have h := (div_lt_iff₀ Rp).mp deg
    rw [one_mul] at h
    have eq : d=(Wave3GPrivateTenMainInputs.degree N:ℝ) := by dsimp only [d]; exact_mod_cast dn
    rw [eq]
    linarith only [h,small]
  have Hsmall : H N ≤ 2048*Y₀ := by linarith only [yL,H1]
  have smallLog (z : ℕ) (zp : 0 < z) : log (z:ℝ) ≤ log ((z:ℝ)/τ) :=
    log_le_log (Nat.cast_pos.mpr zp) ((le_div_iff₀ τp).mpr
      (mul_le_of_le_one_right (Nat.cast_nonneg z) τ1))
  have weak : (workScale N+rootScale N*Y₀)/20 ≤ 
      15*log A-33*log ((h*k:ℕ):ℝ)-15*log (p:ℝ) := by
    linarith only [sp,smallLog (h*k) (Nat.mul_pos hp kp)]
  have weak' : (workScale N+rootScale N*Y₀)/20 ≤ 
      15*log A'-33*log ((h'*k:ℕ):ℝ)-15*log (p':ℝ) := by
    linarith only [sp',smallLog (h'*k) (Nat.mul_pos hp' kp)]
  obtain ⟨G,G',K,m₀,Kp,split,cs⟩ := cells g n root a form e' m.ask m'.ask jpos fit Hsmall
    ppos ppos' ul ur (xc.trans (half_le_self pos.le)) (yc.trans (half_le_self pos'.le)) weak weak'
  let D₁ := ⌊A⌋₊
  let D₂ := ⌊A'⌋₊
  have Dp : 0 < D₁ := Nat.le_floor (by simpa using Ap)
  have Dp' : 0 < D₂ := Nat.le_floor (by simpa using A'p)
  have kK := Nat.le_of_dvd kp ⟨m₀,split⟩
  have KL := (log_le_log (Nat.cast_pos.mpr Kp) (Nat.cast_le.mpr kK)).trans kLog
  have roleD : workScale N/2048 ≤ debt := by
    have b := mul_nonneg Rp.le Ypos.le
    dsimp only [debt]
    linarith only [b,W0]
  have epos : (0:ℝ) < (2^e':ℕ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have bpos : 0 < b := div_pos pos (rpow_pos_of_pos epos _)
  have bpos' : 0 < b' := div_pos pos' (rpow_pos_of_pos epos _)
  have rpos : 0 < r := exp_pos _
  let i₀ : Slot G.grid := (⟨0,G.nonempty⟩,true)
  let i₁ : Slot G'.grid := (⟨0,G'.nonempty⟩,true)
  have d1 : 1 ≤ d := by dsimp only [d]; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have width_for {m P : ℕ} {X : ℝ} (U : Mesh m X r (X/(((2^e':ℕ):ℝ)^(256:ℝ))))
      (bp : 0 < X/(((2^e':ℕ):ℝ)^(256:ℝ))) (mp : 0 < m) (Pp : 0 < P) (Xp : 0 < X)
      (margin : (workScale N+rootScale N*Y₀)/20 ≤ 15*log X-33*log (m:ℝ)-15*log (P:ℝ)) :
      ∀ i : Slot U.grid,rootScale N*Y₀ ≤ 2048*log (((chart U.grid i).len:ℝ)/m) := by
    have dEq : (1/20:ℝ)/64*(ShortDescent.work N+(D N)^(1/3:ℝ)*levelY e')=debt := by
      change (1/20:ℝ)/64*(workScale N+rootScale N*Y₀)=(workScale N+rootScale N*Y₀)/1280
      ring
    have margin' : (1/20:ℝ)*(ShortDescent.work N+(D N)^(1/3:ℝ)*levelY e') ≤ 
        15*log X-33*log (m:ℝ)-15*log (P:ℝ) := by
      change (1/20:ℝ)*(workScale N+rootScale N*Y₀) ≤ _
      linarith only [margin]
    obtain ⟨_,_,_,trim⟩ := mesh e' m P d X d1 fit mp Pp Xp Hsmall margin'
    rw [dEq] at trim
    exact scalar_width U bp rpos mp W0 (mul_nonneg Rp.le Ypos.le) margin trim
  have sameR : exp (-(printedMeshCost N 100 ((n+2:ℕ):ℝ)))=r := by
    simp only [r,d,Nat.cast_add,Nat.cast_ofNat]
  have left (i : Slot G.grid) :
      Nonempty (Prepared (h:=h) (K:=K) (leftWindow g n root a (chart G.grid i)) kp m.ask N Y₀
        (maxTilt 2048) J (power 2048) 2 v T vr u₀ oscR oscδ Z P₀ D₁) := by
    obtain ⟨c,_,eq,_,del,_,cx,_,narrow,bound,_,_⟩ := cs i i₁
    let l := node G.grid.X G.grid.r (i.1.val+1)
    obtain ⟨_,_,_,_,_,inside⟩ := chartBounds G i bpos rpos
    have far : (l:ℝ) ≤ A := (Nat.cast_le.mpr (Nat.le_add_right l _)).trans inside
    have near : A/(2*(((2^e':ℕ):ℝ)^(256:ℝ))) ≤ (l:ℝ) := by
      rw [mul_comm (2:ℝ),←div_div]
      exact (G.cell i).1
    have rl : r/4 ≤ ((leftWindow g n root a (chart G.grid i)).len:ℝ)/c.x := by
      rw [cx]
      exact (div_le_div_of_nonneg_left rpos.le (by norm_num) (by norm_num : (2:ℝ) ≤ 4)).trans (G.cell i).2.2.1
    have ru : ((leftWindow g n root a (chart G.grid i)).len:ℝ)/c.x ≤ 2*r := by rw [cx];exact (G.cell i).2.2.2.1
    have shape (P₁ : ℕ) (pp₁ : 0 < P₁) (lim : P₁ ≤ 2^e) :=
      sx.cropped c.x P₁ pp₁ lim (cx.symm ▸ near) (cx.symm ▸ far)
    have outer (P₁ : ℕ) (hp : P₁ ∈ parents m.ask h) :
        P₁≤c.x ∧ rootScale N≤10*FixedContentBand.index e' D₁ P₁ ∧
          FixedContentBand.index e' D₁ P₁≤3*rootScale N := by
      obtain ⟨p0,hi⟩ := m.parentBounds hp
      exact ⟨(shape P₁ p0 hi).2.1,sx.outer P₁ p0 hi⟩
    have shape' (p₁ : ℕ) (lo : 0 < p₁) (hi : p₁ ≤ 2^e) :
        0 < c.x ∧ rootScale N ≤ 10*FixedContentBand.index e' c.x p₁ ∧
          FixedContentBand.index e' c.x p₁ ≤ 3*rootScale N ∧
          exp (-(966/1000:ℝ)*H N) ≤ FixedContentBand.dens e' c.x p₁ :=
      ⟨(shape p₁ lo hi).1,(shape p₁ lo hi).2.2⟩
    have prepFit : ((n+2:ℕ):ℝ) ≤ 2048*rootScale N := by
      simpa only [Nat.cast_add,Nat.cast_ofNat] using fit
    have prepD : (1:ℝ) ≤ ((n+2:ℕ):ℝ) := by
      exact Nat.one_le_cast.mpr (by omega)
    have nc : A/(2*(((2^e':ℕ):ℝ)^(256:ℝ))) ≤ (c.x:ℝ) := by rw [cx]; exact near
    have fc : (c.x:ℝ) ≤ A := by rw [cx]; exact far
    have lc : workScale N/2048 ≤ c.debt := by rw [del]; exact roleD
    have rl' : exp (-(printedMeshCost N 100 ((n+2:ℕ):ℝ)))/4 ≤
        ((leftWindow g n root a (chart G.grid i)).len:ℝ)/c.x := by rw [sameR]; exact rl
    have ru' : ((leftWindow g n root a (chart G.grid i)).len:ℝ)/c.x ≤
        2*exp (-(printedMeshCost N 100 ((n+2:ℕ):ℝ))) := by rw [sameR]; exact ru
    have long := width_for G bpos (Nat.mul_pos hp kp) ppos pos weak i
    have made := prep e e' (n+2) h k K kp _ m c A oscR oscδ pos hp Kp hN
      (kK.trans kN) eq yL yU prepD prepFit pLog shape' outer nc fc rl' ru' KL long lc narrow bound
    simpa only [Nat.cast_add,Nat.cast_ofNat] using made
  have right (i : Slot G'.grid) :
      Nonempty (Prepared (h:=h') (K:=K) (rightWindow g n root a (chart G'.grid i)) kp m'.ask N Y₀
        (maxTilt 2048) J (power 2048) 2 v T vr u₀ oscR oscδ Z P₀ D₂) := by
    obtain ⟨_,c,_,eq,_,del,_,cx,_,_,narrow,bound⟩ := cs i₀ i
    let l := node G'.grid.X G'.grid.r (i.1.val+1)
    obtain ⟨_,_,_,_,_,inside⟩ := chartBounds G' i bpos' rpos
    have far : (l:ℝ) ≤ A' := (Nat.cast_le.mpr (Nat.le_add_right l _)).trans inside
    have near : A'/(2*(((2^e':ℕ):ℝ)^(256:ℝ))) ≤ (l:ℝ) := by
      rw [mul_comm (2:ℝ),←div_div]
      exact (G'.cell i).1
    have rl : r/4 ≤ ((rightWindow g n root a (chart G'.grid i)).len:ℝ)/c.x := by
      rw [cx]
      exact (div_le_div_of_nonneg_left rpos.le (by norm_num) (by norm_num : (2:ℝ) ≤ 4)).trans (G'.cell i).2.2.1
    have ru : ((rightWindow g n root a (chart G'.grid i)).len:ℝ)/c.x ≤ 2*r := by rw [cx];exact (G'.cell i).2.2.2.1
    have shape (P₁ : ℕ) (pp₁ : 0 < P₁) (lim : P₁ ≤ 2^e) :=
      sy.cropped c.x P₁ pp₁ lim (cx.symm ▸ near) (cx.symm ▸ far)
    have outer (P₁ : ℕ) (hp : P₁ ∈ parents m'.ask h') :
        P₁≤c.x ∧ rootScale N≤10*FixedContentBand.index e' D₂ P₁ ∧
          FixedContentBand.index e' D₂ P₁≤3*rootScale N := by
      obtain ⟨p0,hi⟩ := m'.parentBounds hp
      exact ⟨(shape P₁ p0 hi).2.1,sy.outer P₁ p0 hi⟩
    have shape' (p₁ : ℕ) (lo : 0 < p₁) (hi : p₁ ≤ 2^e) :
        0 < c.x ∧ rootScale N ≤ 10*FixedContentBand.index e' c.x p₁ ∧
          FixedContentBand.index e' c.x p₁ ≤ 3*rootScale N ∧
          exp (-(966/1000:ℝ)*H N) ≤ FixedContentBand.dens e' c.x p₁ :=
      ⟨(shape p₁ lo hi).1,(shape p₁ lo hi).2.2⟩
    have prepFit : ((n+2:ℕ):ℝ) ≤ 2048*rootScale N := by
      simpa only [Nat.cast_add,Nat.cast_ofNat] using fit
    have prepD : (1:ℝ) ≤ ((n+2:ℕ):ℝ) := by
      exact Nat.one_le_cast.mpr (by omega)
    have nc : A'/(2*(((2^e':ℕ):ℝ)^(256:ℝ))) ≤ (c.x:ℝ) := by rw [cx]; exact near
    have fc : (c.x:ℝ) ≤ A' := by rw [cx]; exact far
    have lc : workScale N/2048 ≤ c.debt := by rw [del]; exact roleD
    have rl' : exp (-(printedMeshCost N 100 ((n+2:ℕ):ℝ)))/4 ≤
        ((rightWindow g n root a (chart G'.grid i)).len:ℝ)/c.x := by rw [sameR]; exact rl
    have ru' : ((rightWindow g n root a (chart G'.grid i)).len:ℝ)/c.x ≤
        2*exp (-(printedMeshCost N 100 ((n+2:ℕ):ℝ))) := by rw [sameR]; exact ru
    have long := width_for G' bpos' (Nat.mul_pos hp' kp) ppos' pos' weak' i
    have made := prep e e' (n+2) h' k K kp _ m' c A' oscR oscδ pos' hp' Kp h'N
      (kK.trans kN) eq yL yU prepD prepFit pLog shape' outer nc fc rl' ru' KL long lc narrow bound
    simpa only [Nat.cast_add,Nat.cast_ofNat] using made
  let l := fun i => Classical.choice (left i)
  let r₁ := fun i => Classical.choice (right i)
  have correctedL (i : Fin G.grid.J) : 0 ≤ correctedRef m.ask h (node G.grid.X G.grid.r (i.val+1)) := by
    let s := l (i,true)
    have eq := s.c.start
    change node G.grid.X G.grid.r (i.val+1)+1=s.c.x+1 at eq
    rw [show node G.grid.X G.grid.r (i.val+1)=s.c.x by omega]
    have d := s.sizes.density
    rw [s.same] at d
    exact (exp_pos _).le.trans d
  have correctedR (i : Fin G'.grid.J) : 0 ≤ correctedRef m'.ask h' (node G'.grid.X G'.grid.r (i.val+1)) := by
    let s := r₁ (i,true)
    have eq := s.c.start
    change node G'.grid.X G'.grid.r (i.val+1)+1=s.c.x+1 at eq
    rw [show node G'.grid.X G'.grid.r (i.val+1)=s.c.x by omega]
    have d := s.sizes.density
    rw [s.same] at d
    exact (exp_pos _).le.trans d
  have hL := tagUnit G.grid (N:=N) m.ask 2 correctedL
  have hR := tagUnit G'.grid (N:=N) m'.ask 2 correctedR
  obtain ⟨_,cov₁,θ₁,θ₂,tail₁⟩ := axis e' (h*k) p x.width τ
    (Nat.mul_pos hp kp) ppos x.wp τp τ1 yL (by
      change (1/20:ℝ)*(workScale N+rootScale N*Y₀) ≤ _; linarith only [sp])
  obtain ⟨_,cov₂,θ₃,θ₄,tail₂⟩ := axis e' (h'*k) p' y.width τ
    (Nat.mul_pos hp' kp) ppos' y.wp τp τ1 yL (by
      change (1/20:ℝ)*(workScale N+rootScale N*Y₀) ≤ _; linarith only [sp'])
  change (N.size:ℝ)*x.width ≤ A/2 at cov₁
  change (N.size:ℝ)*y.width ≤ A'/2 at cov₂
  have covx : |x.center|+(N.size:ℝ)*x.width ≤ G.grid.X := by rw [G.outer];linarith only [xc,cov₁]
  have covy : |y.center|+(N.size:ℝ)*y.width ≤ G'.grid.X := by rw [G'.outer];linarith only [yc,cov₂]
  obtain ⟨ηh,ηq⟩ := osc g n d d1 la ra gap
  let L₁ := 2*A/(((2^e':ℕ):ℝ)^(256:ℝ))
  let L₂ := 2*A'/(((2^e':ℕ):ℝ)^(256:ℝ))
  have eqL : 2*b=L₁ := (mul_div_assoc _ _ _).symm
  have eqL' : 2*b'=L₂ := (mul_div_assoc _ _ _).symm
  have bound₁ : (node G.grid.X G.grid.r G.grid.J:ℝ) ≤ L₁ := G.inner.trans_eq eqL
  have bound₂ : (node G'.grid.X G'.grid.r G'.grid.J:ℝ) ≤ L₂ := G'.inner.trans_eq eqL'
  have L10 : 0 ≤ L₁ := (mul_nonneg (by norm_num) bpos.le).trans_eq eqL
  have L20 : 0 ≤ L₂ := (mul_nonneg (by norm_num) bpos'.le).trans_eq eqL'
  have absx : (a.h.natAbs:ℝ)=(a.h:ℝ) := by
    rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr a.hpos)]
  have absy : (a.h'.natAbs:ℝ)=(a.h':ℝ) := by
    rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr a.h'pos)]
  have eqx : x.step=((h*k:ℕ):ℝ) := by
    change (a.h:ℝ)*(k:ℝ)=((a.h.natAbs*k:ℕ):ℝ)
    rw [Nat.cast_mul,absx]
  have eqy : y.step=((h'*k:ℕ):ℝ) := by
    change (a.h':ℝ)*(k:ℝ)=((a.h'.natAbs*k:ℕ):ℝ)
    rw [Nat.cast_mul,absy]
  rw [←eqx] at θ₁ θ₂ tail₁
  rw [←eqy] at θ₃ θ₄ tail₂
  have estimate := plane g n root a form K e' e' Kp ⟨m₀,split⟩ m.ask m'.ask G.grid G'.grid D₁ D₂
    Y₀ (N.size:ℝ) oscR oscδ L₁ L₂ Z Dp Dp' (Nat.cast_nonneg _) (by dsimp only [oscR];positivity)
    (by dsimp only [oscδ];positivity) L10 L20 ηh ηq bound₁ covx bound₂ covy θ₁ θ₄ θ₂ θ₃ l r₁
  obtain ⟨tail0,noise⟩ := debts B g n dn wid sig
  have tiny : exp (-(FifthRadialDensity.stripDebt N+H N)) ≤ exp (-(100*H N)) := by
    apply exp_le_exp.mpr
    change -(4096*H N+80*(D N)^(13/100:ℝ)+H N) ≤ _
    have nonneg : 0 ≤ (D N)^(13/100:ℝ) := rpow_nonneg (zero_le_one.trans geo.1) _
    linarith only [H1,nonneg]
  change 8*(x.step+2*L₁)/x.width ≤ exp (-(100*H N)) at tail₁
  change 8*(y.step+2*L₂)/y.width ≤ exp (-(100*H N)) at tail₂
  have rem : (64*GaussianSlice.tail (N.size:ℝ)+8*(x.step+2*L₁)/x.width+
      8*(y.step+2*L₂)/y.width)+((1+err g)^n/(1-err g)^n-1) ≤ 3*exp (-(100*H N)) := by
    linarith only [tail₁,tail₂,tail0,noise,tiny,exp_pos (-(100*H N))]
  refine ⟨G.grid,G'.grid,G.outer,G'.outer,G.step,G'.step,G.count.symm,G'.count.symm,
    fun z=>⟨hL z,hR z⟩,?_⟩
  rw [add_assoc] at estimate
  exact estimate.trans (add_le_add le_rfl rem)

end Wave3GMainFloorIdealPair

#print axioms Wave3GMainFloorIdealPair.signed_volume
