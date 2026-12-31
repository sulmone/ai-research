/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's MainRoutedEarlyResidual.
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

public import Wave3GMainFloorMarkedAt
public import Wave3GMainFloorProxy
public import Wave3GMainRetimedScalarTape
public import MainRoutedEarlyResidual
import all Wave3GMainRetimedScalarTape
import all MainRoutedEarlyResidual

@[expose] public section

noncomputable section
namespace Wave3GMainFloorSquare

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthWindowCase
open FifthIncoming FifthIncomingPublic FifthChildAlgebra
open PhysicalPointTest OriginalMainCalibration OriginalUniformSignedScales
open MainRoutedSchedule (levelBits)
open Wave3GMainRoute10 (route10)
open Wave3GPrivateTenMainInputs (base sigma sigma_pos degree width top)
open Wave3GMainRetimedSite (siteOf radius)
open Wave3GMainRetimedFarPair (score)
open OriginalSignedRootTape FifthChildPointCase
open scoped Classical Topology BigOperators

open private tape dimension from Wave3GMainRetimedScalarTape

set_option maxRecDepth 17800
set_option maxHeartbeats 4100000

def testValue (B : ℚ) (N n q Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (v : ℕ×ℕ) (x : Fin (n+2)→ℤ) : ℝ :=
  ScalarPopulations.ordinary (2^base N B) (value q Q r f v x)

def weightScore (B : ℚ) (N n q Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (v : ℕ×ℕ) (x : Fin (n+2)→ℤ) : ℝ :=
  let e' := base N B
  let h := (FifthSourceUnit.step Q r v).natAbs
  score N n e' h (radius B N n q h v) (.ordinary (e:=e')) (value q Q r f v x)

theorem conditional (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} {w K : ℝ}
    (blo : TenScreenSchedule.A_10≤(B:ℝ)) (bhi : (B:ℝ)≤24/25)
    (wlo : (B:ℝ)+9/1000≤w) (whi : w≤(B:ℝ)+13/1000) (K0 : 0≤K)
    (V : ℕ→ℕ) (vscale : Tendsto (fun N=>log (V N:ℝ)/H N) atTop (𝓝 w)) :
    ∀ᶠ N : ℕ in atTop,∀ (y : ℕ) {n q : ℕ} [Fact q.Prime],
    n+2=degree N → 2<q → q≤2^topBits N → log (q:ℝ)≤K*H N →
    let M := Wave3GPrivateTenMainInputs.fieldHeight N
    let V₀ := V N
    V₀≤width N B (top N) → V₀≤3*M/4 → (∀ l : ℕ,l.Prime → l≤y → ¬l∣N) →
    ∀ Q∈fieldPrimes M,∀ r∈offsets M,∀ s : ZMod q,admissible q Q r s →
    ∀ {b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀ (family : BaseFamily N n M b),
    let f := family.form Q r
    let S := childBox q y M V₀ Q r s
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    ∀ (b₀ : ℝ),0≤b₀ →
    (∀v∈S,FixedContentBand.dens (base N B)
      ⌊radius B N n q (FifthSourceUnit.step Q r v).natAbs v⌋₊ 1≤b₀) →
    let p₀ := MainFibreResidualSquare.powerPrice N
    let η := MainFibreResidualSquare.residualPrice N
    let F := weightScore B N n q Q r f
    0<finiteMass N.size (sigma N B) E ∧ (q:ℝ)*finiteMass N.size (sigma N B) E≤3 ∧
    finiteMean N.size (sigma N B) E (fun x => (∑v∈S,F v x)^2)≤
      1+p₀*b₀*(S.card:ℝ)+p₀*b₀^2*(FifthChildSlopeGrid.pairSet (mesh N) S).card+
        η*b₀^2*(S.card:ℝ)^2 := by
  filter_upwards [Wave3GMainFloorMarkedAt.pair rh grh blo bhi wlo whi K0 V vscale,
    Wave3GMainFloorProxy.cap rh 1 zero_lt_one,Wave3GMainFloorAxes.axes rh blo bhi wlo whi K0 V vscale,
    OriginalMainLocalCount.scalarPrices,dimension,Dtop.eventually_ge_atTop 2,geometry,
    scaleTop.eventually_ge_atTop 2,timeTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)]
    with N pair proxy axis charge dim D2 geo root Hpos Np
  intro y n q prime deg q2 qt qlog M V₀ widthCap widthPrime rough Q hQ r hr s adm b irr mon bd family f S E
    b₀ b0 refCap p₀ η F
  let Y := testValue B N n q Q r f
  let e := base N B
  let e' := base N B
  let o : Mode e e' 1 zero_lt_one := .ordinary
  let H := fun v => (FifthSourceUnit.step Q r v).natAbs
  let X := fun v=>radius B N n q (H v) v
  let d := fun v=>ref o.ask ⌊X v⌋₊ (H v)
  let p₁ := (D N)^(300010:ℝ)
  let p₂ := (D N)^(17000:ℝ)
  let p₃ := (D N)^(600010:ℝ)
  have qp := (Fact.out : q.Prime).pos
  have big := (by decide : 64≤2000).trans dim.2
  have sp := sigma_pos B big
  have jp : 0<N.size := by omega
  have D0 := zero_lt_one.trans_le geo.1
  have p00 : 0≤p₀ := rpow_nonneg D0.le _
  have p10 : 0≤p₁ := rpow_nonneg D0.le _
  have p20 : 0≤p₂ := rpow_nonneg D0.le _
  have p30 : 0≤p₃ := rpow_nonneg D0.le _
  have η0 : 0≤η := rpow_nonneg D0.le _
  have mass := Wave3GMainRetimedMarkRoot.per_mark (B:=B) dim.2 (deg.trans_le dim.1) qt q2 f s adm
  have low := (tape (B:=B) dim.2 (deg.trans_le dim.1) qt q2 f s adm (fun _=>0) (by simp)).1
  have ep : 0<finiteMass N.size (sigma N B) E :=
    (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr qp))).trans_le low
  have data (v : ℕ×ℕ) (hv : v∈S) : PointData q y M V₀ Q r s v := pointData s hQ hr hv
  obtain ⟨_,_,_,ev,bin⟩ := family.valid Q hQ r hr
  have unit (v : ℕ×ℕ) (hv : v∈S) :
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) := by
    have parity := FifthSourceUnit.binaryParity f v (data v hv).primitive (by omega)
      (bin.symm ▸ irr) (bin.symm ▸ mon) (bin.symm ▸ bd)
    have u := FifthChildPointCase.roughUnit widthPrime hQ s (data v hv) f rough ev parity
    exact u.neg_right
  have actualAxis (v : ℕ×ℕ) (hv : v∈S) :=
    let p := data v hv
    let site := siteOf p
    let vP : 0<V N := (Nat.zero_le _).trans_lt (p.below.trans_le site.right)
    axis n q (H v) v deg qp site.pos vP qlog site.low site.high site.left site.right p.below.le
  have bounds (v : ℕ×ℕ) (hv : v∈S) (x : Fin (n+2)→ℤ) :
      |F v x|≤1 ∧ 0≤Y v x ∧ 0≤Y v x-F v x ∧ Y v x-F v x≤p₂*b₀ := by
    obtain ⟨yL,yU,_,_,hlog,Xp,_,_,crop,ax,_⟩ := actualAxis v hv
    have Hwork : IntegerInputScales.H N≤workScale N := le_mul_of_one_le_left Hpos.le (one_le_rpow geo.1 (by norm_num))
    have hw := mul_le_mul_of_nonneg_right root (Hpos.le.trans Hwork)
    have hN : H v≤N := Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr (siteOf (data v hv)).pos)
      (Nat.cast_pos.mpr Np)).mp (hlog.trans (by rw [←rootIdentity geo.1 geo.2.1]; linarith only [hw,Hwork,Hpos])))
    have k := proxy n e e' (H v) (X v) o (siteOf (data v hv)).pos Xp yL (yU.trans Hwork) crop ax (value q Q r f v x)
    have d0 : 0≤d v := refNonneg _ _ _
    have dL : d v≤b₀ := refCap v hv
    have pay := mul_le_mul (charge.2.2 (H v) hN) dL d0 p20
    exact ⟨k.1,((test o.ask).unit _).1,k.2.1,k.2.2.trans pay⟩
  have pairAt (v w : ℕ×ℕ) (hv : v∈S) (hw : w∈S) (ne : v≠w) :
      |finiteMean N.size (sigma N B) E (fun x=>Y v x*Y w x)|≤
        (8*(((2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1)^2+2)+1)*d v*d w ∧
      |finiteMean N.size (sigma N B) E (Y v)|≤
        (8*(((2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1)*(2*(N.size:ℝ)+3)+2)+1)*d v ∧
      (1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
        |finiteMean N.size (sigma N B) E (fun x=>F v x*F w x)|≤d v*d w*η) :=
    pair deg q2 qt qlog widthCap hQ hr family s adm (data v hv) (data w hw) ne (unit v hv) (unit w hw)
  have product (v w : ℕ×ℕ) (hv : v∈S) (hw : w∈S) : d v*d w≤b₀^2 := by
    rw [pow_two]
    exact mul_le_mul (refCap v hv) (refCap w hw) (refNonneg _ _ _) b0
  have near (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S) (ne : v≠w) :
      finiteMean N.size (sigma N B) E (fun x=>Y v x*Y w x)≤p₃*b₀^2 ∧
      finiteMean N.size (sigma N B) E (Y v)≤p₁*b₀ := by
    have h := pairAt v w hv hw ne
    have a := (le_abs_self _).trans h.1
    have m := (le_abs_self _).trans h.2.1
    refine ⟨a.trans ?_,m.trans ?_⟩
    · rw [mul_assoc]
      exact mul_le_mul charge.1 (product v w hv hw) (mul_nonneg (refNonneg _ _ _) (refNonneg _ _ _)) p30
    · exact mul_le_mul charge.2.1 (refCap v hv) (refNonneg _ _ _) p10
  have far (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S) (ne : v≠w)
      (gap : 1/(mesh N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|) :
      finiteMean N.size (sigma N B) E (fun x=>F v x*F w x)≤η*b₀^2 := by
    have g : 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| :=
      FifthChildRationalGrid.meshEq N ▸ gap
    have h := (pairAt v w hv hw ne).2.2 g
    have pay := mul_le_mul_of_nonneg_right (product v w hv hw) η0
    rw [mul_comm η]
    exact (le_abs_self _).trans (h.trans pay)
  have two : 2*p₃≤p₀ := by
    have x := mul_le_mul_of_nonneg_right D2 p30
    change 2*p₃≤D N*p₃ at x
    have eq : D N*p₃=p₀ := by
      unfold p₃ p₀ MainFibreResidualSquare.powerPrice
      nth_rw 1 [←rpow_one (D N)]
      rw [←rpow_add D0]
      norm_num
    exact x.trans_eq eq
  have m₁ : p₁+p₂≤p₀ := by
    have h : p₁≤p₃ := rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    have k : p₂≤p₃ := rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    linarith only [two,h,k]
  have m₂ : p₃+p₂^2≤p₀ := by
    have h : p₂^2≤p₃ := by
      unfold p₂ p₃
      rw [pow_two,←rpow_add D0]
      exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    linarith only [h,two]
  refine ⟨ep,mass,?_⟩
  by_cases size : S.card≤1
  · have small : finiteMean N.size (sigma N B) E (fun x => (∑v∈S,F v x)^2)≤1 := by
      rw [←OriginalUniformBandMix.rootMeanConst E ep (1:ℝ)]
      apply OriginalUniformBandMix.rootMeanMono sp jp E ep.le
      intro x
      have a := (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (s:=S) (fun v hv => (bounds v hv x).1))
      rw [sum_const,nsmul_eq_mul,mul_one] at a
      have h : |∑v∈S,F v x|≤(1:ℝ) := a.trans (by exact_mod_cast size)
      rw [←sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (one_pow 2)
    apply small.trans
    have t := mul_nonneg (mul_nonneg p00 b0) (Nat.cast_nonneg S.card)
    have u := mul_nonneg (mul_nonneg p00 (sq_nonneg b₀)) (Nat.cast_nonneg (FifthChildSlopeGrid.pairSet (mesh N) S).card)
    have v := mul_nonneg (mul_nonneg η0 (sq_nonneg b₀)) (sq_nonneg (S.card:ℝ))
    linarith only [t,u,v]
  · have h := MainFibreResidualSquare.squareByPositive E S Y F p₀ p₁ p₂ p₃ b₀ η jp sp ep
      (lt_of_not_ge size) b0 p20 η0 m₁ m₂ bounds near far
    exact h.trans (by linarith only)

end Wave3GMainFloorSquare

#print axioms Wave3GMainFloorSquare.conditional
