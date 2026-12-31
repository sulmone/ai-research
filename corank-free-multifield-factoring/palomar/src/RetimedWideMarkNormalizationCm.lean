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

public import LateAuxiliaryMarkNormalization
public import RetimedWideRootTransferCm
public import LateAuxiliaryWeightedSieve
public import Batteries.Tactic.OpenPrivate
import all LateAuxiliaryMarkNormalization
import all LateAuxiliaryWeightedSieve

@[expose] public section

/-! Uniform rational environments under the actual reached root
mark at the retimed auxiliary degree and cutoff. -/
noncomputable section
namespace RetimedWideMarkNormalizationCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic FifthChildAlgebra
open AuxiliaryPrintedScales AuxiliaryOriginalMoment AuxiliaryTaggedEnergy AuxiliaryFieldGeometry
open AuxiliaryPrintedNativeMoments (weight)
open ActualFieldDegree
open FifthOwnRationalPopulation (envLower)
open private admissibleLabel averageOneLower from LateAuxiliaryMarkNormalization
open scoped Classical BigOperators Topology

set_option maxRecDepth 19500
set_option maxHeartbeats 7200000

theorem original (rh : RiemannHypothesis) {d δr T K : ℝ}
    (dp : 0<d) (dr : 0<δr) (tp : 0<T) (cap : 0≤K) :
    ∀ᶠ N : ℕ in atTop,∀ (n q : ℕ) [Fact q.Prime], n+2=degree d N →
      2<q → log (q:ℝ)≤K*H N → q≤alphabet δr T N →
      ∀ (large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      let M := height d N
      let u := AuxiliaryActualRootLaw.sampler N large
      let mass := markedMean u M f (fun _ _ (_ : ZMod q) _=>1)
      1/8≤mass ∧ mass≤3 ∧ ∀G : ℕ→(ℕ×ZMod q)→ℝ,
        (∀Q∈fieldPrimes M,∀t∈labels q M Q,0≤G Q t) →
        markedMean u M f (fun Q a s _=>G Q (a,s))/mass ≤24*avg q M G := by
  let ht := heightTop d dp
  filter_upwards [RetimedWideRootTransferCm.finite dp.le cap,ht.eventually_ge_atTop 32,
    ht.eventually AuxiliaryFieldGeometry.priceSmall,LateAuxiliaryWeightedSieve.space d δr T dp dr tp] with
    N tape M32 Mprice space
  intro n q inst deg q2 qLog qcap large f M u mass
  have qp := inst.out.pos
  have qR : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have qM : q≤3*M/4 := qcap.trans space.2
  have env : 0<envSize M := (div_pos
    (sq_pos_of_pos (Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)))
    (mul_pos (by norm_num) (log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))))).trans_le
      (envLower rh M32 Mprice)
  let w := weight (q:=q) N f
  have bounds (Q : ℕ) (a : ℕ) (s : ZMod q) (had : admissible q Q a s) :
      (1:ℝ)/(4*(q:ℝ))≤AuxiliarySquareExpansion.mass (Q:=Q) (r:=a) N (f Q a) s ∧
      (q:ℝ)*AuxiliarySquareExpansion.mass (Q:=Q) (r:=a) N (f Q a) s≤3 :=
    let h := tape n q Q a deg qLog (Or.inr ⟨inst.out,q2⟩) (f Q a) s (Or.inr had) (fun _=>0) (by simp)
    ⟨h.1,h.2.1⟩
  have supported (Q : ℕ) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      admissible q Q t.1 t.2 := by
    exact (admissibleLabel (Or.inr inst.out) ht).resolve_left inst.out.ne_one
  have per (Q : ℕ) (t : ℕ×ZMod q) (ht : t∈labels q M Q) : (1:ℝ)/4≤w Q t ∧ w Q t≤3 := by
    obtain ⟨l,u⟩ := bounds Q t.1 t.2 (supported Q t ht)
    refine ⟨?_,u⟩
    have g := mul_le_mul_of_nonneg_left l qR.le
    change _≤w Q t at g
    convert g using 1
    field_simp [qR.ne']
  have positive (Q : ℕ) (_hQ : Q∈fieldPrimes M) (a : ℕ) (_ha : a∈offsets M)
      (s : ZMod q) (had : admissible q Q a s) :
      0<AuxiliarySquareExpansion.mass (Q:=Q) (r:=a) N (f Q a) s :=
    (div_pos zero_lt_one (mul_pos (by norm_num) qR)).trans_le (bounds Q a s had).1
  have test (G : ℕ→(ℕ×ZMod q)→ℝ) :
      markedMean u M f (fun Q a s _=>G Q (a,s))=avg q M (fun Q t=>w Q t*G Q t) := by
    have eq := AuxiliaryPrintedNativeMoments.markedTape large f (fun Q a s _=>G Q (a,s)) positive
    change _=markedMean u M f (fun Q a s _=>G Q (a,s)) at eq
    rw [←eq]
    unfold avg
    congr 1
    apply sum_congr rfl
    intro Q hQ
    apply sum_congr rfl
    intro t ht
    obtain ⟨a,s⟩ := t
    have hr := (mem_product.mp (mem_filter.mp ht).1).1
    have z := positive Q hQ a hr s (supported Q (a,s) ht)
    have z' : 0<OriginalSignedRootTape.finiteMass N.size (noise N)
        (FifthChildRootLaw.event (Q:=Q) (r:=a) (f Q a) s) := by
      simpa only [AuxiliarySquareExpansion.mass,ite_eq_right inst.out.ne_one] using z
    simp only [AuxiliaryFiniteTransfer.finite,ite_eq_right inst.out.ne_one,OriginalUniformBandMix.rootMeanConst _ z']; rfl
  have massEq : mass=avg q M w := by simpa only [mul_one] using test (fun _ _=>1)
  have ml : 1/8≤mass := by
    rw [massEq]
    have c := avgMono (q:=q) (M:=M) (f:=fun _ _=>((1:ℝ)/4)*1) (g:=w)
      (fun Q _ t ht=>by simpa only [mul_one] using (per Q t ht).1)
    rw [avgScale] at c
    have z := mul_le_mul_of_nonneg_left (averageOneLower (Or.inr inst.out) qM env)
      (by norm_num : (0:ℝ)≤1/4)
    exact (show (1:ℝ)/8≤(1/4)*(1/2) by norm_num).trans (z.trans c)
  refine ⟨ml,?_,?_⟩
  · rw [massEq]
    exact (avgMono (fun Q _ t ht=>(per Q t ht).2)).trans (avgConst (by norm_num) env)
  · intro G G0
    have mp : 0<mass := (by norm_num : (0:ℝ)<1/8).trans_le ml
    rw [test]
    apply (div_le_iff₀ mp).mpr
    have a := avgMono (q:=q) (M:=M) (f:=fun Q t=>w Q t*G Q t) (g:=fun Q t=>3*G Q t)
      (fun Q hQ t ht=>mul_le_mul_of_nonneg_right (per Q t ht).2 (G0 Q hQ t ht))
    rw [avgScale] at a
    have z := avgMono (q:=q) (M:=M) (f:=fun _ _=>0) (g:=G) G0
    have bg : 0≤avg q M G := by
      simpa only [avg,sum_const,nsmul_eq_mul,mul_zero,zero_div] using z
    have g := mul_le_mul_of_nonneg_left ml (mul_nonneg (by norm_num : (0:ℝ)≤24) bg)
    exact a.trans (by linarith only [g])

end RetimedWideMarkNormalizationCm

#print axioms RetimedWideMarkNormalizationCm.original
