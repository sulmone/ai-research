/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GContentExclusion
public import Wave3GContentStripping
public import Wave3GProjectedCenter
public import Wave3GPhysicalAxes
import all Wave3GContentExclusion

@[expose] public section

noncomputable section
namespace Wave3GPhysicalBulkSite

open Real FieldIncidences CoefficientFibres KernelSmoothing EvaluationPlane
open Wave3GAncestorCofactor Wave3GPhysicalAxes
open FifthSourceIdealPair (multiplier)
open scoped RealInnerProductSpace
open private dividedUnit from Wave3GContentExclusion
set_option maxHeartbeats 2400000
set_option maxRecDepth 13000

/-- Mandatory content, the primitive stripped progression, and the
physical Gaussian center and width on one kept exact-ancestor site. -/
theorem actual {n Q r q cut : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+3))
    (v w : Point) (vb : 0<v.2) (wb : 0<w.2) (vp : v.1.Coprime v.2) (wp : w.1.Coprime w.2)
    (vUnit : v.2.Coprime q) (wUnit : w.2.Coprime q)
    (same : FieldIncidences.slope q w=FieldIncidences.slope q v)
    (c : Fin (n+3)→ℤ) (ancestorMark : q∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c).natAbs)
    (baseUnit : IsCoprime (FieldIncidences.evaluation f w) (multiplier Q r w))
    (wStep : multiplier Q r w≠0)
    (kept : ∀p : ℕ,p.Prime → cut<p →
      p∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c).natAbs →
      ¬p∣(determinant v w/(q:ℤ)).natAbs)
    (j σ : ℝ) (j2 : 2≤j) (σp : 0<σ)
    (central : ‖coefficientVector c‖≤σ*j^2)
    (baseCap : |(FieldIncidences.evaluation f w:ℝ)|≤σ*|stretch (n+1) Q r w|) :
    let a := (v.1:ℝ)/v.2
    let t := (w.1:ℝ)/w.2
    let raw := Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w c/(q:ℤ)
    let d := multiplier Q r w*(determinant v w/(q:ℤ))
    let g := Int.gcd raw d
    let h := d/(g:ℤ)
    let v0 := raw/(g:ℤ)
    let U := axis (n+1) v
    let V := axis (n+1) w
    let D := (q:ℝ)*(g:ℝ)
    let stretchScale := stretch (n+1) Q r w/D
    let center := (FieldIncidences.evaluation f w:ℝ)/D+stretchScale*(coefficient U V*⟪U,coefficientVector c⟫)
    let width := σ*|stretchScale| *‖remove U V‖
    |a|≤1 → |t|≤11/12 → 1/j^4≤|t-a| →
    0<g ∧ SmoothIntervals.smooth cut g ∧ (g:ℤ)∣(determinant v w/(q:ℤ)) ∧
    h≠0 ∧ h.natAbs.Coprime v0.natAbs ∧ 0<width ∧ |center|≤(8*j^11*width)/2 := by
  intro a t raw d g h v0 U V D stretchScale center width a1 t1 gap
  have qN : 0<q := (Fact.out : q.Prime).pos
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr qN
  have jp : 0<j := by linarith only [j2]
  have gapP : 0 < |t-a| := (one_div_pos.mpr (pow_pos jp _)).trans_le gap
  have det0 : determinant v w≠0 := by
    intro eq
    have cross : (w.1:ℝ)*v.2=(v.1:ℝ)*w.2 := by
      have h := sub_eq_zero.mp eq
      exact_mod_cast (mul_comm (w.1:ℤ) (v.2:ℤ)).trans h
    have sameSlope : t=a := (div_eq_div_iff (Nat.cast_ne_zero.mpr wb.ne')
      (Nat.cast_ne_zero.mpr vb.ne')).mpr cross
    rw [sameSlope,sub_self,abs_zero] at gapP
    exact lt_irrefl _ gapP
  have qd := mark_divides_determinant v w vUnit wUnit same
  have dq0 : determinant v w/(q:ℤ)≠0 := by
    intro e
    have z := Int.ediv_mul_cancel qd
    rw [e,zero_mul] at z
    exact det0 z.symm
  have d0 : d≠0 := mul_ne_zero wStep dq0
  let G := FifthIncoming.sampledForm Q r f (VectorCoefficientLaw.listed c)
  have mark : q∣norm G w := Wave3GAncestorMark.fixedAncestorDivides (field:=fun _ : Unit => G)
    v w (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c) vUnit wUnit same ancestorMark (x:=Unit.unit) rfl
  have qG : (q:ℤ)∣FieldIncidences.evaluation G w :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr mark)
  have eq := FifthSourceIdealPair.listedObservation (Q:=Q) (r:=r) f w c
  have unit : IsCoprime raw (multiplier Q r w) := by
    change IsCoprime (FieldIncidences.evaluation G w/(q:ℤ)) _
    rw [eq]
    exact dividedUnit baseUnit (eq ▸ qG)
  obtain ⟨gp,smooth⟩ := Wave3GContentExclusion.contentOnKeptSite f v w vp wp vUnit wUnit same c ancestorMark
    baseUnit d0 kept
  obtain ⟨_,gdiv,primitive⟩ := Wave3GContentStripping.content d0 unit
  have step : h≠0 := by
    intro h0
    have z := Int.ediv_mul_cancel (Int.gcd_dvd_right raw d)
    change h*(g:ℤ)=d at z
    rw [h0,zero_mul] at z
    exact d0 z.symm
  have Dp : 0<D := mul_pos qp (Nat.cast_pos.mpr gp)
  have stretchScale0 : stretchScale≠0 := div_ne_zero
    (mul_ne_zero (Int.cast_ne_zero.mpr wStep) (pow_ne_zero _ (Nat.cast_ne_zero.mpr wb.ne'))) Dp.ne'
  have p := (Wave3GProjectedAngle.width n a t a1 (t1.trans (by norm_num))).1
  have proj : 0<‖remove U V‖ := (half_pos gapP).trans_le p
  have T0 : 0<width := mul_pos (mul_pos σp (abs_pos.mpr stretchScale0)) proj
  have z := Wave3GProjectedCenter.central n a t a1 t1 (coefficientVector c)
    j σ (FieldIncidences.evaluation f w:ℝ) (stretch (n+1) Q r w) D j2 σp Dp central baseCap gap
  have unit' : v0.natAbs.Coprime h.natAbs := Int.isCoprime_iff_gcd_eq_one.mp primitive
  have cBound : |center|≤(8*j^11*width)/2 := by
    have eq : |stretchScale|=|stretch (n+1) Q r w|/D := by
      dsimp only [stretchScale]
      rw [abs_div,abs_of_pos Dp]
    dsimp only [width]
    rw [eq]
    exact z
  exact ⟨gp,smooth,gdiv,step,unit'.symm,T0,cBound⟩

end Wave3GPhysicalBulkSite

#print axioms Wave3GPhysicalBulkSite.actual
