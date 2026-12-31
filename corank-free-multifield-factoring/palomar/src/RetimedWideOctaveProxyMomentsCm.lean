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

public import RetimedWideOctaveProxyCm
public import RetimedWideOctaveReferenceCm
public import RetimedWideScalarExceptionsCm
public import RetimedWideCompletedDebtCm
public import OriginalMainProxyConcentration
import all OriginalMainProxyConcentration

@[expose] public section

/-! Weighted moments of the exact retimed parent-octave proxy
on the completed coefficient tape. -/
noncomputable section
namespace RetimedWideOctaveProxyMomentsCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open ActualFieldDegree AuxiliaryPrintedScales PhysicalPointTest OriginalUniformSignedScales
open OriginalMainCalibration (Mode)
open AuxiliaryCompletedLaw (expectation observed)
open OriginalMainProxyConcentration (cap error order)
open RetimedWideGeometryCm (degreeRate)
open RetimedWideOrdinaryGeometryCm (Window)
open scoped Classical BigOperators Topology

set_option maxRecDepth 18500
set_option maxHeartbeats 7000000

theorem field (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {β W Yc dc K η : ℝ} (lo : 95/100≤β) (hi : β≤24/25) (geom : Window β W Yc)
    (cutDegree : 0<dc) (cut : 0≤K) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀ (n q p y Q r e₀ P : ℕ),
      let d := degreeRate β
      let M := height d N
      let V := alphabet d W N
      let e := bits dc Yc N
      n+2=degree d N → 0<p → (q=1 ∨ q.Prime ∧ 2<q) → log (q:ℝ)≤K*H N →
      Q∈fieldPrimes M → r∈offsets M →
      (∀ u : ℕ,0<u → u≤2^e₀ → log (u:ℝ)≤K*H N ∧ log (u:ℝ)≤7*levelY e) →
      exp (η*H N)≤(P:ℝ) → ∀ lower : 2^e≤P, ∀ upper : 2*P≤2^e₀,
      ∀ (B₂ : Polynomial (ZMod 2)) (base : FifthIncomingPublic.BaseFamily N n M B₂),
      ∀ s : ZMod q, (q=1 ∨ admissible q Q r s) → ∀ k≤order N,
      let S := AuxiliaryTaggedPoints.points q p y M V Q r s
      let f := base.form Q r
      let h := fun v : ℕ×ℕ => (FifthSourceUnit.step Q r v).natAbs
      let X := fun v : ℕ×ℕ => AuxiliaryPointDensity.radius d N q Q r v
      let o : Mode e₀ e 1 (by norm_num) := .octave P (fun _=>1) lower upper (fun _ _=>⟨le_rfl,le_rfl⟩)
      let density := fun v => PhysicalPointTest.ref o.ask ⌊X v⌋₊ (h v)
      let A := fun v => observed (fun c => RetimedWideOctaveProxyCm.proxy N n e (h v) (X v) o.ask
        (FifthChildPointCase.value q Q r f v c))
      S.Nonempty → 0<AuxiliarySquareExpansion.mass (Q:=Q) (r:=r) N f s ∧ 0<(∑ v∈S,density v) ∧
      expectation (Q:=Q) (r:=r) N f s (fun c=>|(∑v∈S,A v c)/(∑v∈S,density v)-1|^k)
        ≤3*(error N)^k := by
  let d := degreeRate β
  have dp : 0<d := by unfold d degreeRate; positivity
  have du : d<2 := by unfold d degreeRate; linarith only [hi]
  have wp := ((by norm_num : (0:ℝ)<95/100).trans_le lo).trans_le geom.wide
  filter_upwards [RetimedWideOctaveProxyCm.point rh grh lo hi geom cutDegree cut,
    RetimedWideOctaveReferenceCm.lower rh (Link1AcceptedClosure.production_character_grh grh) ηp cut,
    RetimedWideOctaveAxisCm.at_site rh lo hi geom cutDegree cut,
    RetimedWideCroppedAxisCm.at_site rh lo hi geom cutDegree cut,
    RetimedWideScalarExceptionsCm.actual dp du wp cut,RetimedWideCompletedDebtCm.bound dp.le cut,
    RetimedWideRootTransferCm.guards dp.le cut, OriginalMainProxyConcentration.reserve,
    OriginalSignedRootTape.precisionRate 1 (by norm_num),
    InputDegreeScale.sizeTop.eventually_gt_atTop 0,IntegerInputScales.schedule 2,geometry] with
    N proxy reference axis plain bad missing guards reserve precision jp sched geo
  intro n q p y Q r e₀ P d' M V e deg pp kind qY hQ hr parents exponent lower upper B₂ base s adm k km S f h X o δ A nonempty
  let F := expectation (Q:=Q) (r:=r) N f s
  have qp : 0<q := kind.elim (fun eq => eq ▸ (by decide)) (fun pr => pr.1.pos)
  obtain ⟨mp,missingBound,_⟩ := missing n q Q r deg qY kind f s adm
  obtain ⟨cap1,paid⟩ := reserve k km
  have mPrice : AuxiliaryCompletedLaw.missing (Q:=Q) (r:=r) N f s≤
      exp (-OriginalMainScalarBad.rate N) := by
    apply missingBound.trans
    have rounded := precision q qp (guards q qp qY).2.2.1 (exp (-H N)) (by simp)
    apply rounded.trans
    have p := rpow_le_one_of_one_le_of_nonpos geo.1
      (by linarith only [sched.2.2.2.2.1] : -8*B N≤0)
    refine (mul_le_of_le_one_right (sq_nonneg _) p).trans ?_
    have L1 : 1≤L N := by linarith only [sched.2.1]
    have P := (pow_le_pow_right₀ L1 (by decide : 12≤16)).trans sched.2.2.2.2.2.2.1
    have Q : 0≤(L N)^12 := pow_nonneg (zero_le_one.trans L1) _
    rw [pow_two,←exp_add,exp_le_exp]
    dsimp only [OriginalMainScalarBad.rate]
    linarith only [P,Q]
  have site (v : ℕ×ℕ) (vm : v∈S) :
      0<δ v ∧ F (fun x=>|A v x/δ v-1|^k)≤3*(error N)^k := by
    obtain ⟨spread,control⟩ := proxy n q p y Q r e₀ deg qp pp qY hQ hr parents s v vm o
    have point : PointData q (max y p) M V Q r s v := by
      with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr vm)
    obtain ⟨bL,t0,t1⟩ := FifthChildPairAtSearch.strip point
    have hp : 0<h v := Int.natAbs_pos.mpr (stepPositive point).ne'
    have hL := AuxiliaryOriginalPair.stepLower point
    have hU : (h v:ℝ)≤(M:ℝ)*V := by exact_mod_cast stepBound point
    have bU : v.2≤V := denominatorLe point.denominator
    have tU : (v.1:ℝ)/v.2≤1 := t1.trans (by norm_num)
    have a := axis q (h v) v.2 ((v.1:ℝ)/v.2) e₀ qp hp hL hU bL bU t0 tU qY
      (fun p pos lim=>(parents p pos lim).1)
    obtain ⟨_,_,hN,X2,_,_⟩ := plain q (h v) v.2 ((v.1:ℝ)/v.2) qp hp hL hU bL bU t0 tU qY
    have Ppos : 0<P := (Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lower
    have Plim : P≤2^e₀ := (Nat.le_mul_of_pos_left P (by decide : 0<2)).trans upper
    have floor := reference e₀ e P (h v) (X v) X2 hp hN exponent (parents P Ppos Plim).1 a lower upper
    have δp : 0<δ v := (exp_pos _).trans_le floor
    let badm := fun c=>OriginalMainScalarBad.test N (h v) (X v) (FifthChildPointCase.value q Q r f v c)
    let E := fun x : Option (Fin (n+2)→ℤ)=>x.elim 1 badm
    have bd := (bad n q p y Q r deg pp kind qY hQ hr B₂ base s adm v vm spread).2
    change AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s badm≤_ at bd
    have exPrice : F E≤2*(53*exp (-OriginalMainScalarBad.rate N)) := by
      dsimp only [F,expectation,E,Option.elim,mul_one]
      linarith only [bd,mPrice,(exp_pos (-OriginalMainScalarBad.rate N)).le]
    have per (x : Option (Fin (n+2)→ℤ)) : |A v x/δ v-1|^k≤(error N)^k+(cap N)^k*E x := by
      cases x with
      | none =>
        change |0/δ v-1|^k≤_+_*1
        rw [zero_div,zero_sub,abs_neg,abs_one,one_pow,mul_one]
        have c := (show (1:ℝ)≤1+exp (9000*L N) by linarith only [(exp_pos (9000*L N)).le]).trans cap1
        exact (by simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) c k : 1≤(cap N)^k).trans
          (le_add_of_nonneg_left (pow_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) _))
      | some c =>
        let m := FifthChildPointCase.value q Q r f v c
        change _≤_+(cap N)^k*OriginalMainScalarBad.test N (h v) (X v) m
        rw [OriginalMainProxyConcentration.badIndicator]
        by_cases ex : OriginalMainScalarTypical.bad N (h v) (X v) m
        · rw [ite_eq_left ex,mul_one]
          have H0 : 0≤A v (some c) := (control m).2.1
          have hcap : A v (some c)≤exp (9000*L N)*δ v := (control m).2.2.1
          have u0 := div_nonneg H0 δp.le
          have ub := (div_le_iff₀ δp).mpr hcap
          have cabs : |A v (some c)/δ v-1|≤cap N := abs_le.mpr (by
            have u := exp_pos (9000*L N)
            constructor <;> linarith only [u0,ub,cap1,u.le])
          exact (pow_le_pow_left₀ (abs_nonneg _) cabs k).trans
            (le_add_of_nonneg_left (pow_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) _))
        · rw [ite_eq_right ex,mul_zero,add_zero]
          have b := (control m).2.2.2 ex
          change |A v (some c)-δ v|≤error N*δ v at b
          have near : |A v (some c)/δ v-1|≤error N := by
            rw [show A v (some c)/δ v-1=(A v (some c)-δ v)/δ v by rw [sub_div,div_self δp.ne'],abs_div,abs_of_pos δp]
            exact (div_le_iff₀ δp).mpr b
          exact pow_le_pow_left₀ (abs_nonneg _) near k
    have tr := AuxiliaryCompletedLaw.mono (Q:=Q) (r:=r) jp f s mp per
    rw [AuxiliaryCompletedLaw.add,AuxiliaryCompletedLaw.constant,AuxiliaryCompletedLaw.scale] at tr
    have h := (mul_le_mul_of_nonneg_left exPrice (pow_nonneg (exp_pos (9001*L N)).le k)).trans
      ((mul_le_mul_of_nonneg_left paid (by norm_num : (0:ℝ)≤2)).trans_eq' (by unfold cap;ring))
    change (cap N)^k*F E≤2*(error N)^k at h
    exact ⟨δp,tr.trans (by change (error N)^k+(cap N)^k*F E≤3*(error N)^k;linarith only [h])⟩
  refine ⟨mp,sum_pos (fun v vm=>(site v vm).1) nonempty,?_⟩
  exact AuxiliaryCompletedLaw.jensen f s jp mp S δ A k (3*(error N)^k)
    (fun v vm=>(site v vm).1) nonempty (fun v vm=>(site v vm).2)

end RetimedWideOctaveProxyMomentsCm

#print axioms RetimedWideOctaveProxyMomentsCm.field
