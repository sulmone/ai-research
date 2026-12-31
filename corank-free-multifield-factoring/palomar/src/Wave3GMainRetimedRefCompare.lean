/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's MainOuterReferences.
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

public import Wave3GMainRetimedAxisBounds
public import MainOuterReferences
import all MainOuterReferences

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedRefCompare

open Filter Real IntegerInputScales OriginalMainCalibration OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop)
open AuxiliaryOuterReferences (Site)
open Wave3GMainRetimedIdealPair (AxisBounds)
open scoped Classical Topology

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

/-- Compare the true reference across sites of the same retimed box
and prescribed modulus, including the complete weighted parent test. -/
theorem compare (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ {M V : ℕ} (d e e' : ℕ) (c : ℝ) (v w : Site M V) (o : Mode e e' ω ω0),
    0<M → 0<V → 0<d → (d:ℝ)≤2048*rootScale N → 0<c → v.h≤N →
    (24/25:ℝ)*H N≤levelY e' → levelY e'≤workScale N →
    let X := PhysicalOuterSpan.axis d c v.h v.b v.t
    let X' := PhysicalOuterSpan.axis d c w.h w.b w.t
    2≤X → 2≤X' → AxisBounds N e e' X → AxisBounds N e e' X' →
    PhysicalPointTest.ref o.ask ⌊X'⌋₊ w.h≤AuxiliaryOuterBand.factor ω*PhysicalPointTest.ref o.ask ⌊X⌋₊ v.h := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  obtain ⟨P₀,pop⟩ := eventually_atTop.mp (PhysicalAllowedComparison.population rh cg)
  filter_upwards [PhysicalOuterComparison.compare rh 8192 (by norm_num),AuxiliaryOuterBand.guard P₀,
    scaleTop.eventually_ge_atTop 1] with N law ready a1
  intro M V d e e' c v w o Mp Vp dp dU cp hN yl yu X X' x2 x'2 ax ax'
  have crop (A : ℝ) (A2 : 2≤A) :
      A/(2*(((2^e':ℕ):ℝ)^(256:ℝ)))≤(⌊A⌋₊:ℝ) := by
    have a := Nat.lt_floor_add_one A
    have p : (1:ℝ)≤((2^e':ℕ):ℝ) := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
    have large := one_le_rpow p (by norm_num : (0:ℝ)≤256)
    have A0 : 0≤A := by linarith only [A2]
    exact (div_le_div_of_nonneg_left A0 (by norm_num : (0:ℝ)<2)
      (by linarith only [large] : (2:ℝ)≤2*(((2^e':ℕ):ℝ)^(256:ℝ)))).trans
      (by linarith only [A2,a])
  have xp : 0<X := by linarith only [x2]
  have x'p : 0<X' := by linarith only [x'2]
  apply PhysicalModeComparison.lift ω0 (exp_pos _).le o
  · intro P lo
    obtain ⟨pl,sz⟩ := ready e' P v.h yl lo v.pos hN
    exact pop P pl v.h v.pos sz
  · intro p p' pp pc pp' pc' oct oct'
    obtain ⟨u0,pu,uL,uU,_⟩ := ax.2 ⌊X⌋₊ p pp pc (crop X x2) (Nat.floor_le xp.le)
    obtain ⟨u'0,pu',_,_,_⟩ := ax'.2 ⌊X'⌋₊ p' pp' pc' (crop X' x'2) (Nat.floor_le x'p.le)
    have diff := PhysicalOuterSpan.box a1 dp dU cp (Nat.cast_pos.mpr Mp) (Nat.cast_pos.mpr Vp)
      v.low (by exact_mod_cast v.high) w.low (by exact_mod_cast w.high)
      v.left (Nat.cast_le.mpr v.right) w.left (Nat.cast_le.mpr w.right) v.t0 v.t1 w.t0 w.t1
      pp pp' oct oct' u0 u'0
    exact law e' ⌊X⌋₊ ⌊X'⌋₊ p p' pp pu pp' pu' uL uU yl yu diff

end Wave3GMainRetimedRefCompare

#print axioms Wave3GMainRetimedRefCompare.compare
