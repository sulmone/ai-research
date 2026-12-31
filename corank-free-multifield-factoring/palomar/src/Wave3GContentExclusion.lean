/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCollisionBudget

@[expose] public section

noncomputable section
namespace Wave3GContentExclusion

open FieldIncidences FifthSourceIdealPair Wave3GAncestorCofactor
open scoped Classical
set_option maxHeartbeats 2500000

private theorem primitiveNonzero {p : ℕ} [Fact p.Prime] (v : Point) (prim : v.1.Coprime v.2) :
    ¬(v.1:ZMod p)=0 ∨ ¬(v.2:ZMod p)=0 := by
  obtain ⟨u,t,bez⟩ := prim.isCoprime
  have cast := congrArg (Int.castRingHom (ZMod p)) bez
  simp only [map_add,map_mul,map_one,Int.coe_castRingHom,Int.cast_natCast] at cast
  by_contra! h
  rw [h.1,h.2,mul_zero,mul_zero,zero_add] at cast
  exact zero_ne_one cast

/-- A determinant collision transfers divisibility between any two
primitive projective points. A prime dividing both denominators is
handled by the numerator chart. -/
theorem projectiveDivisibility {d p : ℕ} [Fact p.Prime]
    (f : Form d) (v w : Point) (pv : v.1.Coprime v.2) (pw : w.1.Coprime w.2)
    (collision : (p:ℤ)∣determinant v w) (root : p∣norm f w) :
    p∣norm f v := by
  have determinantZero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 collision
  unfold determinant at determinantZero
  push_cast at determinantZero
  have cross := sub_eq_zero.mp determinantZero
  have wRoot : (FieldIncidences.evaluation f w:ZMod p)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr root))
  suffices ν : (FieldIncidences.evaluation f v:ZMod p)=0 by
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ν))
  have vEv := FifthSourceIdealPair.castEvaluation (g:=p) f v
  have wEv := FifthSourceIdealPair.castEvaluation (g:=p) f w
  by_cases vz : (v.2:ZMod p)=0
  · have vNZ : (v.1:ZMod p)≠0 := (primitiveNonzero (p:=p) v pv).resolve_right (not_not.mpr vz)
    have wZero : (w.2:ZMod p)=0 := by
      rw [vz,zero_mul] at cross
      exact (mul_eq_zero.mp cross.symm).resolve_left vNZ
    have wNZ : (w.1:ZMod p)≠0 := (primitiveNonzero (p:=p) w pw).resolve_right (not_not.mpr wZero)
    have hp :
        ((v.1:ZMod p)^d)*(FieldIncidences.evaluation f w:ZMod p)=
          ((w.1:ZMod p)^d)*(FieldIncidences.evaluation f v:ZMod p) := by
      rw [vEv,wEv,←homogeneousScale,←homogeneousScale,mul_comm (v.1:ZMod p) w.1,
        vz,wZero,mul_zero,mul_zero]
    exact (mul_eq_zero.mp (by simpa [wRoot] using hp.symm)).resolve_left (pow_ne_zero _ wNZ)
  · have wNZ : (w.2:ZMod p)≠0 := by
      intro wZero
      have first : (w.1:ZMod p)=0 := by
        rw [wZero,mul_zero] at cross
        exact (mul_eq_zero.mp cross).resolve_left vz
      exact ((primitiveNonzero (p:=p) w pw).resolve_right (not_not.mpr wZero)) first
    have hp :
        ((v.2:ZMod p)^d)*(FieldIncidences.evaluation f w:ZMod p)=
          ((w.2:ZMod p)^d)*(FieldIncidences.evaluation f v:ZMod p) := by
      rw [vEv,wEv,←homogeneousScale,←homogeneousScale,cross,mul_comm (v.2:ZMod p) w.2,
        mul_comm (v.1:ZMod p) w.2]
    exact (mul_eq_zero.mp (by simpa [wRoot] using hp.symm)).resolve_left (pow_ne_zero _ wNZ)

private theorem dividedUnit {x h q z : ℤ}
    (base : IsCoprime x h) (mark : q∣x+h*z) : IsCoprime ((x+h*z)/q) h := by
  obtain ⟨u,v,bez⟩ := base
  have exact := Int.ediv_mul_cancel mark
  refine ⟨u*q,v-u*z,?_⟩
  linear_combination bez+u*exact

/-- Excluding large source-norm primes from the determinant quotient
suffices for positive smooth mandatory content on the entire exact
ancestor cofactor progression. -/
theorem contentOnKeptSite {n Q r q cut : ℕ} [Fact q.Prime]
    (f : Form (n+2)) (v w : Point) (pv : v.1.Coprime v.2) (pw : w.1.Coprime w.2)
    (vUnit : v.2.Coprime q) (wUnit : w.2.Coprime q) (same : slope q w=slope q v)
    (c : Fin (n+2)→ℤ)
    (ancestorMark : q∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c).natAbs)
    (baseUnit : IsCoprime (FieldIncidences.evaluation f w) (multiplier Q r w))
    (step : multiplier Q r w*(determinant v w/(q:ℤ))≠0)
    (kept : ∀p : ℕ, p.Prime → cut<p →
      p∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c).natAbs →
        ¬p∣(determinant v w/(q:ℤ)).natAbs) :
    let start := Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w c/(q:ℤ)
    let t := Int.gcd start (multiplier Q r w*(determinant v w/(q:ℤ)))
    0<t ∧ SmoothIntervals.smooth cut t := by
  intro start t
  let G := FifthIncoming.sampledForm Q r f (VectorCoefficientLaw.listed c)
  have root : q∣norm G w :=
    Wave3GAncestorMark.fixedAncestorDivides (field:=fun _ : Unit => G) v w
      (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c) vUnit wUnit same ancestorMark (x:=Unit.unit) rfl
  have rwEq : FieldIncidences.evaluation G w =
      FieldIncidences.evaluation f w+multiplier Q r w*ScalarCoefficientPlane.target n w.1 w.2 c :=
    FifthSourceIdealPair.listedObservation f w c
  have qv : (q:ℤ)∣FieldIncidences.evaluation G w :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr root)
  have unit : IsCoprime start (multiplier Q r w) := by
    change IsCoprime (FieldIncidences.evaluation G w/q) _
    rw [rwEq]
    exact dividedUnit baseUnit (rwEq ▸ qv)
  have natUnit : start.natAbs.Coprime (multiplier Q r w).natAbs :=
    Int.isCoprime_iff_gcd_eq_one.mp unit
  refine contentSmooth (cut:=cut) step natUnit ?_
  intro p pPrime hi dvd hstart
  have pDet : (p:ℤ)∣determinant v w := by
    have h : (p:ℤ)∣determinant v w/(q:ℤ) := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr dvd)
    rw [←Int.ediv_mul_cancel (mark_divides_determinant v w vUnit wUnit same)]
    exact dvd_mul_of_dvd_left h _
  have pBulk : p∣norm G w := by
    have pStart : (p:ℤ)∣start := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hstart)
    change (p:ℤ)∣FieldIncidences.evaluation G w/q at pStart
    have h := (Int.ediv_mul_cancel qv) ▸ dvd_mul_of_dvd_left pStart (q:ℤ)
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
  let primeFact : Fact p.Prime := ⟨pPrime⟩
  exact kept p pPrime hi (projectiveDivisibility G v w pv pw pDet pBulk) dvd

end Wave3GContentExclusion

#print axioms Wave3GContentExclusion.projectiveDivisibility
#print axioms Wave3GContentExclusion.contentOnKeptSite
