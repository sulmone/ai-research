/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's OriginalMainScalarBad and MainRoutedOwnPoint.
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

public import Wave3GMainRetimedScalarBad
public import Wave3GMainRetimedMarkRoot
import all Wave3GMainRetimedMarkRoot
import all Wave3GTerminalLaw

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedScalarTape

open Filter Real IntegerInputScales FifthWindowCase FifthIncoming FifthChildAlgebra
open GaussianFibres ScalarConditioned BinaryCoefficientLaw
open Wave3GPrivateTenMainInputs (sigma sigma_pos degree width top)
open FifthSourceIdealPair (scalarWidth multiplier)
open OriginalSignedRootTape
open FifthOwnRationalPopulation (workScale)
open scoped Classical Topology

open private degreeFits from Wave3GTerminalLaw
open private wide from Wave3GMainRetimedMarkRoot

set_option maxRecDepth 16500
set_option maxHeartbeats 5100000

theorem bad_test (N h : ℕ) (X : ℝ) (m : ℕ) :
    OriginalMainScalarBad.test N h X m =
      if OriginalMainScalarTypical.bad N h X m then 1 else 0 := by
  unfold OriginalMainScalarBad.test PhysicalScalarException.test
  refine if_congr ?_ rfl rfl
  simp only [PhysicalScalarException.event,OriginalMainScalarTypical.bad,Int.natAbs_natCast,
    Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ)≤(m:ℝ))]

private theorem test_unit (N h : ℕ) (X : ℝ) (m : ℕ) :
    |OriginalMainScalarBad.test N h X m|≤1 := by
  rw [bad_test]
  split <;> norm_num

private theorem dimension :
    ∀ᶠ N : ℕ in atTop,degree N≤N.size ∧ 2000≤N.size := by
  have dp : (0:ℝ) < Wave3GPrivateTenMainInputs.δ := by
    norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  have du : Wave3GPrivateTenMainInputs.δ < 2 := by
    norm_num [Wave3GPrivateTenMainInputs.δ,TenScreenSchedule.delta_10]
  filter_upwards [degreeFits dp du,InputDegreeScale.sizeTop.eventually_ge_atTop 2000] with N dim big
  exact ⟨dim,big⟩

private theorem cutTop (N : ℕ) : topBits N ≤ N.size := by
  unfold topBits
  exact (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))

private theorem tape {N n q Q r : ℕ} [Fact q.Prime] {B : ℚ}
    (large : 2000≤N.size) (dim : n+2≤N.size) (qt : q≤2^topBits N) (q2 : 2<q)
    (f : FieldIncidences.Form (n+2)) (s : ZMod q) (adm : admissible q Q r s)
    (F : (Fin (n+2)→ℤ)→ℝ) (u : ∀x,|F x|≤1) :
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    1/(4*(q:ℝ))≤finiteMass N.size (sigma N B) E ∧
    |finiteMean N.size (sigma N B) E F-
      FibreWeights.conditioned (CoefficientLaw.raw (sigma N B:ℝ)) id E F|≤
      16*(q:ℝ)*exp (-((N.size:ℝ)^10)) := by
  intro E
  have qp := (Fact.out : q.Prime).pos
  have sw := wide (B:=B) large qp qt
  have qj := qt.trans (Nat.pow_le_pow_right (by decide) (cutTop N))
  have j : (2000:ℝ)≤N.size := Nat.cast_le.mpr large
  have nj : ((n+2:ℕ):ℝ)≤N.size := Nat.cast_le.mpr dim
  have j0 : (0:ℝ)≤N.size := Nat.cast_nonneg _
  have v : log (1024*((n+2:ℕ):ℝ)+1024)≤Real.pi*((sigma N B:ℝ)/(q:ℝ))^2 := by
    have x := log_le_sub_one_of_pos (by positivity : 0<(1024:ℝ)*((n+2:ℕ):ℝ)+1024)
    have y := mul_le_mul_of_nonneg_right j j0
    have l : log (1024*((n+2:ℕ):ℝ)+1024)≤(N.size:ℝ)^2 := by nlinarith only [x,y,nj,j]
    exact l.trans ((pow_le_pow_left₀ j0 sw 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [Real.pi_gt_three])))
  have big : 64≤N.size := (by decide : 64≤2000).trans large
  have tr := affineRoot N.size (sigma N B) big (sigma_pos B big) dim qj q2 f s adm
    ((by linarith only [j] : (2:ℝ)≤N.size).trans sw) v F u
  exact ⟨tr.1,tr.2.2⟩

private theorem rate :
    ∀ᶠ N : ℕ in atTop,∀ q : ℕ,0<q → q≤2^topBits N →
    16*(q:ℝ)*exp (-((N.size:ℝ)^10))≤exp (-OriginalMainScalarBad.rate N) := by
  filter_upwards [OriginalSignedRootTape.precisionRate 1 (by norm_num),geometry,IntegerInputScales.schedule 2]
    with N prec geo sched
  intro q qp qt
  have qj := qt.trans (Nat.pow_le_pow_right (by decide) (cutTop N))
  have p := prec q qp qj (exp (-H N)) (by simp)
  have B0 : 0≤IntegerInputScales.B N := by unfold IntegerInputScales.B; positivity
  have pr : (D N)^(-8*IntegerInputScales.B N)≤1 :=
    rpow_le_one_of_one_le_of_nonpos geo.1 (by linarith only [B0])
  have s := p.trans (mul_le_of_le_one_right (sq_nonneg _) pr)
  have L1 : 1≤L N := by linarith only [sched.2.1]
  have H := (pow_le_pow_right₀ L1 (by decide : 12≤16)).trans sched.2.2.2.2.2.2.1
  apply s.trans
  rw [pow_two,←exp_add,exp_le_exp]
  dsimp only [OriginalMainScalarBad.rate]
  linarith only [H,pow_nonneg (zero_le_one.trans L1) 12]

/-- Exact retimed marked scalar bad event under the original
coefficient tape conditioned on the attached root. -/
theorem marked :
    ∀ᶠ N : ℕ in atTop,∀ {B : ℚ} {n q y M V Q r : ℕ} [Fact q.Prime],
    n+2=degree N → ∀ (q2 : 2<q),q≤2^topBits N →
    ∀ (s : ZMod q) (hs : admissible q Q r s) (f : FieldIncidences.Form (n+2))
      (v : ℕ×ℕ) (pv : PointData q y M V Q r s v),v.2≤width N B (top N) →
    let R := FifthChildAnyModulus.scalarRoot f q2 hs pv
    let T := PhysicalScalarException.width R (scalarWidth n v (sigma N B:ℝ))
    let h := R.h.natAbs
    let X := 8*(N.size:ℝ)^11*T
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    0<X → workScale N/150≤log X-log (h:ℝ) → |(R.F:ℝ)/R.q|≤X/2 →
    0<finiteMass N.size (sigma N B) E ∧
    finiteMean N.size (sigma N B) E (fun x=>
      if OriginalMainScalarTypical.bad N h X (FifthChildPointCase.value q Q r f v x) then 1 else 0)≤
      53*exp (-OriginalMainScalarBad.rate N) := by
  filter_upwards [Wave3GMainRetimedScalarBad.ideal,dimension,rate] with N ideal dim price
  intro B n q y M V Q r prime deg q2 qt s hs f v pv vTop R T h X E Xp margin center
  let F := fun x => OriginalMainScalarBad.test N h X (FifthChildPointCase.value q Q r f v x)
  let D := FibreWeights.conditioned (CoefficientLaw.raw (sigma N B:ℝ)) id E F
  have qp := (Fact.out : q.Prime).pos
  have b := ideal B n v R deg ((Nat.zero_le _).trans_lt pv.below) pv.below.le pv.primitive vTop Xp margin center
  have read := OriginalMainScalarObservation.rootLaw (σ:=(sigma N B:ℝ)) f q2 hs pv
    (OriginalMainScalarBad.test N h X)
  change D = _ at read
  have p : D≤52*exp (-OriginalMainScalarBad.rate N) :=
    (le_abs_self _).trans (read.symm ▸ b)
  have tr := tape (B:=B) dim.2 (deg.trans_le dim.1) qt q2 f s hs F (fun x => test_unit N h X _)
  change _≤finiteMass N.size (sigma N B) E ∧ |finiteMean N.size (sigma N B) E F-D|≤_ at tr
  have err := (abs_le.mp tr.2).2.trans (price q qp qt)
  have Ep := (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr qp))).trans_le tr.1
  refine ⟨Ep,?_⟩
  simp_rw [←bad_test]
  change finiteMean N.size (sigma N B) E F≤_
  linarith only [p,err]

/-- Exact retimed unmarked scalar bad event, including sampler
exhaustion on the original dyadic tape. -/
theorem own :
    ∀ᶠ N : ℕ in atTop,∀ {B : ℚ} {n Q r : ℕ},
    n+2=degree N →
    ∀ (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (hn : multiplier Q r v≠0),
    0<v.2 → v.1≤v.2 → v.1.Coprime v.2 → v.2≤width N B (top N) →
    let R := MainRoutedOwnScalar.unmarked (FieldIncidences.evaluation f v) (multiplier Q r v) hn
    let T := PhysicalScalarException.width R (scalarWidth n v (sigma N B:ℝ))
    let h := R.h.natAbs
    let X := 8*(N.size:ℝ)^11*T
    0<X → workScale N/150≤log X-log (h:ℝ) → |(R.F:ℝ)/R.q|≤X/2 →
    FifthOwnFieldCount.probabilityWithExhaustion (sigma N B) N.size (n+2)
      (fun x => OriginalMainScalarTypical.bad N h X (FifthOwnFieldCount.fieldValue n Q r f v x))
      ≤ 52*exp (-OriginalMainScalarBad.rate N)+4*exp (-((N.size:ℝ)^10)) := by
  filter_upwards [Wave3GMainRetimedScalarBad.ideal,dimension] with N ideal dim
  intro B n Q r deg f v hn vb ab prim vTop R T h X Xp margin center
  let F := fun x => if OriginalMainScalarTypical.bad N h X
    (FifthOwnFieldCount.fieldValue n Q r f v x) then (1:ℝ) else 0
  have b := ideal B n v R deg vb ab prim vTop Xp margin center
  have all : R.allowed=Set.univ := MainRoutedOwnScalar.allLabels _ _ _
  rw [all] at b
  simp only [FibreWeights.conditioned,Set.indicator_univ,mul_one] at b
  simp_rw [show ∀x,(R.divide (ScalarCoefficientPlane.target n v.1 v.2 x)).natAbs=
    FifthOwnFieldCount.fieldValue n Q r f v x from MainRoutedOwnScalar.tapeObservation n Q r f v hn,
    bad_test] at b
  let D := FibreWeights.mean (CoefficientLaw.raw (sigma N B:ℝ)) F
  change |D|≤_ at b
  have big : 64≤N.size := (by decide : 64≤2000).trans dim.2
  have sp := sigma_pos B big
  have dims := deg.trans_le dim.1
  have tr := (abs_le.mp (DyadicSearchLaw.originalSigned N.size (sigma N B) (n+2) big sp dims F
    (fun x => by dsimp only [F]; split <;> norm_num))).2
  change FifthOwnFieldCount.finiteMean (sigma N B) N.size (n+2) F-D≤_ at tr
  have debt := FifthOwnFieldCount.exhaustionBound (sigma N B) N.size (n+2) big sp dims
  rw [FifthOwnFieldCount.probabilityWithExhaustionEq]
  change FifthOwnFieldCount.finiteMean (sigma N B) N.size (n+2) F+1-
    FifthOwnFieldCount.finiteMean (sigma N B) N.size (n+2) (fun _ => 1)≤_
  linarith only [(le_abs_self _).trans b,tr,debt]

end Wave3GMainRetimedScalarTape

#print axioms Wave3GMainRetimedScalarTape.marked
#print axioms Wave3GMainRetimedScalarTape.own
