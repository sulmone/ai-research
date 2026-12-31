/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorLaw
public import Wave3GAncestorMark

@[expose] public section

noncomputable section
namespace Wave3GAncestorCofactor

open FieldIncidences FifthSourceIdealPair LinearCoefficientFibre
open Wave3GAncestorLaw (evaluation)
open scoped Classical
set_option maxHeartbeats 2400000

def determinant (v w : Point) : ℤ := (v.2:ℤ)*w.1-(v.1:ℤ)*w.2

theorem mark_divides_determinant {q : ℕ} [Fact q.Prime] (v w : Point)
    (vUnit : v.2.Coprime q) (wUnit : w.2.Coprime q) (same : slope q w=slope q v) :
    (q:ℤ) ∣ determinant v w := by
  have vNZ := ((ZMod.isUnit_iff_coprime v.2 q).mpr vUnit).ne_zero
  have wNZ := ((ZMod.isUnit_iff_coprime w.2 q).mpr wUnit).ne_zero
  have qNZ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have eq : (w.1:ZMod q)*(w.2:ZMod q)⁻¹=(v.1:ZMod q)*(v.2:ZMod q)⁻¹ :=
    (ZMod.val_injective q) same
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  unfold determinant
  push_cast
  apply sub_eq_zero.mpr
  calc
    _ = ((w.1:ZMod q)*(w.2:ZMod q)⁻¹)*((v.2:ZMod q)*(w.2:ZMod q)) := by
      field_simp [wNZ]
    _ = ((v.1:ZMod q)*(v.2:ZMod q)⁻¹)*((v.2:ZMod q)*(w.2:ZMod q)) := by rw [eq]
    _ = _ := by field_simp [vNZ]

/-- The actual bulk cofactor retains the original multiplier. The
activated prime divides both the initial value and the determinant.
Only the determinant is divided in the progression step. -/
theorem dividedAffine {n Q r q : ℕ} [Fact q.Prime]
    (f : Form (n+2)) (v w : Point) (vPos : 0<v.2) (wPos : 0<w.2)
    (vUnit : v.2.Coprime q) (wUnit : w.2.Coprime q) (same : slope q w=slope q v)
    (c : Fin (n+2)→ℤ) (z : Fin (n+1)→ℤ)
    (ancestorMark : q∣(evaluation (Q:=Q) (r:=r) f v c).natAbs) :
    evaluation (Q:=Q) (r:=r) f w (param (EvaluationKernel.line v.1 v.2) c z)/(q:ℤ) =
      evaluation (Q:=Q) (r:=r) f w c/(q:ℤ) +
        (multiplier Q r w*(determinant v w/(q:ℤ)))*Link23BezoutGaussianGlue.coefficientEval n w.1 w.2 z := by
  let F := FifthIncoming.sampledForm Q r f (VectorCoefficientLaw.listed c)
  have target : q∣norm F w :=
    Wave3GAncestorMark.fixedAncestorDivides (field:=fun _ : Unit => F) v w
      (evaluation (Q:=Q) (r:=r) f v c) vUnit wUnit same ancestorMark (x:=Unit.unit) rfl
  have root : (q:ℤ)∣evaluation (Q:=Q) (r:=r) f w c := by
    change q∣(evaluation (Q:=Q) (r:=r) f w c).natAbs at target
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr target)
  have step := mark_divides_determinant v w vUnit wUnit same
  have eq := Wave3GAncestorLaw.bulk_evaluation (Q:=Q) (r:=r) f v w vPos wPos c z
  dsimp only at eq
  change _ = evaluation (Q:=Q) (r:=r) f w c + multiplier Q r w*determinant v w*
    Link23BezoutGaussianGlue.coefficientEval n w.1 w.2 z at eq
  have factors : evaluation (Q:=Q) (r:=r) f w c + multiplier Q r w*determinant v w*
      Link23BezoutGaussianGlue.coefficientEval n w.1 w.2 z =
      (q:ℤ)*(evaluation (Q:=Q) (r:=r) f w c/(q:ℤ) +
        (multiplier Q r w*(determinant v w/(q:ℤ)))*Link23BezoutGaussianGlue.coefficientEval n w.1 w.2 z) := by
    have hroot := Int.ediv_mul_cancel root
    have hstep := Int.ediv_mul_cancel step
    linear_combination -hroot - (multiplier Q r w*Link23BezoutGaussianGlue.coefficientEval n w.1 w.2 z)*hstep
  rw [eq,factors,Int.mul_ediv_cancel_left _ (Int.ofNat_ne_zero.mpr (Fact.out : q.Prime).ne_zero)]

/-- Each integer index is attained on the ideal ancestor fibre. The
part of the image spacing created by the marked root is exactly its
source–bulk determinant quotient. -/
theorem cofactorProgression {n Q r q : ℕ} [Fact q.Prime]
    (f : Form (n+2)) (v w : Point) (vPos : 0<v.2) (wPos : 0<w.2)
    (vUnit : v.2.Coprime q) (wUnit : w.2.Coprime q) (same : slope q w=slope q v)
    (prim : w.1.Coprime w.2) (c : Fin (n+2)→ℤ)
    (ancestorMark : q∣(evaluation (Q:=Q) (r:=r) f v c).natAbs) :
    Set.range (fun z : Fin (n+1)→ℤ =>
      evaluation (Q:=Q) (r:=r) f w (param (EvaluationKernel.line v.1 v.2) c z)/(q:ℤ)) =
    Set.range (fun i : ℤ => evaluation (Q:=Q) (r:=r) f w c/(q:ℤ) +
      (multiplier Q r w*(determinant v w/(q:ℤ)))*i) := by
  have gcd : Int.gcd (w.1:ℤ) (w.2:ℤ)=1 := by exact_mod_cast prim
  obtain ⟨z₀,unit⟩ := Link23BezoutGaussianGlue.coefficientEval_has_unit n gcd
  ext i
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨Link23BezoutGaussianGlue.coefficientEval n w.1 w.2 z,
      (dividedAffine f v w vPos wPos vUnit wUnit same c z ancestorMark).symm⟩
  · rintro ⟨j,rfl⟩
    refine ⟨j • z₀,?_⟩
    dsimp only
    rw [dividedAffine f v w vPos wPos vUnit wUnit same c (j • z₀) ancestorMark]
    rw [map_smul,unit,smul_eq_mul,mul_one]

/-- Given a unit site multiplier, every prime of mandatory content
comes from the determinant quotient. Excluding shared large factors
of the starting cofactor and the determinant quotient is therefore
sufficient for smooth mandatory content. -/
theorem contentSmooth {cut : ℕ} {start mult det : ℤ}
    (step : mult*det≠0) (cop : start.natAbs.Coprime mult.natAbs)
    (exclude : ∀p : ℕ, p.Prime → cut<p → p∣det.natAbs → ¬p∣start.natAbs) :
    0<Int.gcd start (mult*det) ∧ SmoothIntervals.smooth cut (Int.gcd start (mult*det)) := by
  have nonzero : Int.gcd start (mult*det)≠0 := by
    intro zero
    have g := Int.gcd_dvd_right start (mult*det)
    rw [zero,Nat.cast_zero] at g
    exact step (zero_dvd_iff.mp g)
  refine ⟨Nat.pos_of_ne_zero nonzero,Nat.mem_smoothNumbers'.mpr ?_⟩
  intro p pr div
  have sDiv : p∣start.natAbs := div.trans (Nat.gcd_dvd_left _ _)
  have allDiv : p∣mult.natAbs*det.natAbs := by
    rw [←Int.natAbs_mul]
    exact div.trans (Nat.gcd_dvd_right _ _)
  have notMult : ¬p∣mult.natAbs := by
    intro h
    exact pr.not_dvd_one (cop ▸ Nat.dvd_gcd sDiv h)
  have detDiv := (pr.dvd_mul.mp allDiv).resolve_left notMult
  by_contra! large
  exact exclude p pr (by omega) detDiv sDiv

end Wave3GAncestorCofactor

#print axioms Wave3GAncestorCofactor.mark_divides_determinant
#print axioms Wave3GAncestorCofactor.dividedAffine
#print axioms Wave3GAncestorCofactor.cofactorProgression
#print axioms Wave3GAncestorCofactor.contentSmooth
