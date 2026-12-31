/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPhysicalBadSite
public import Wave3GAncestorCofactor

@[expose] public section

noncomputable section
namespace Wave3GPhysicalProgression

open Wave3GAncestorPlaneLaw Wave3GPhysicalAxes
open Wave3GScalarProgression (cofactor)
open Wave3GAncestorLaw (evaluation)
open Wave3GAncestorCofactor (cofactorProgression determinant)
open FifthSourceIdealPair (multiplier)
open CoefficientFibres LinearCoefficientFibre
open scoped Classical

private theorem either_stride (a t : ℤ) :
    Set.range (fun j : ℤ => a+t*j) = Set.range (GaussianContent.value a t.natAbs) := by
  have atAbs : (t.natAbs:ℤ) = |t| := Int.natCast_natAbs t
  by_cases s : 0≤t
  · rw [abs_of_nonneg s] at atAbs
    unfold GaussianContent.value
    rw [atAbs]
  · have t0 : t ≤ 0 := le_of_not_ge s
    rw [abs_of_nonpos t0] at atAbs
    ext y
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨-j,by unfold GaussianContent.value; rw [atAbs]; ring⟩
    · rintro ⟨j,rfl⟩
      exact ⟨-j,by unfold GaussianContent.value; rw [atAbs]; ring⟩

private theorem original_range {n Q r q : ℕ} [Fact q.Prime]
    (f : FieldIncidences.Form (n+2)) (v w : ℕ×ℕ)
    (vb : 0<v.2) (wb : 0<w.2) (vp : v.1.Coprime v.2) (wp : w.1.Coprime w.2)
    (vu : v.2.Coprime q) (wu : w.2.Coprime q) (same : FieldIncidences.slope q w=FieldIncidences.slope q v)
    (c₀ : Fin (n+2)→ℤ) (mark : q ∣ (evaluation (Q:=Q) (r:=r) f v c₀).natAbs) :
    Set.range (fun c : Fibre (primitive v vb vp) c₀ => evaluation (Q:=Q) (r:=r) f w c.val/(q:ℤ)) =
      Set.range (fun j : ℤ => evaluation (Q:=Q) (r:=r) f w c₀/(q:ℤ) +
        (multiplier Q r w*(determinant v w/(q:ℤ)))*j) := by
  let p := primitive v vb vp
  let e : (Fin (n+1)→ℤ) ≃ Fibre p c₀ := parametrizes p.a p.b p.u p.v p.nonzero p.bezout c₀
  have e_val (z : Fin (n+1)→ℤ) : (e z).val = param (EvaluationKernel.line v.1 v.2) c₀ z := rfl
  rw [←cofactorProgression f v w vb wb vu wu same wp c₀ mark]
  ext y
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨j,hj⟩ := e.surjective c
    exact ⟨j, by dsimp only []; rw [←e_val j, hj]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨e j, by dsimp only []; rw [e_val]⟩

private theorem activated {n Q r q : ℕ} [Fact q.Prime]
    (f : FieldIncidences.Form (n+2)) (v w : ℕ×ℕ)
    (vb : 0<v.2) (vp : v.1.Coprime v.2) (vstep : multiplier Q r v ≠ 0)
    (vu : v.2.Coprime q) (wu : w.2.Coprime q) (same : FieldIncidences.slope q w=FieldIncidences.slope q v)
    (c₀ : Fin (n+2)→ℤ) (mark : q ∣ (evaluation (Q:=Q) (r:=r) f v c₀).natAbs)
    (c : Fibre (primitive v vb vp) c₀) :
    (q:ℤ) ∣ evaluation (Q:=Q) (r:=r) f w c.val := by
  let F := FifthIncoming.sampledForm Q r f (VectorCoefficientLaw.listed c.val)
  have ancestor : evaluation (Q:=Q) (r:=r) f v c.val = evaluation (Q:=Q) (r:=r) f v c₀ :=
    (Wave3GAncestorLaw.evaluation_fibre f v vb vstep c.val c₀).mpr c.property
  have root := Wave3GAncestorMark.fixedAncestorDivides (field:=fun _ : Unit => F) v w
    (evaluation (Q:=Q) (r:=r) f v c₀) vu wu same mark (x:=Unit.unit) ancestor
  change q ∣ (evaluation (Q:=Q) (r:=r) f w c.val).natAbs at root
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr root)

/-- Removing the ancestor prime and mandatory content leaves the exact
reachable integer progression on the fixed ancestor fibre. -/
theorem stripped_image {n Q r q : ℕ} [Fact q.Prime]
    (f : FieldIncidences.Form (n+2)) (v w : ℕ×ℕ)
    (vb : 0<v.2) (wb : 0<w.2) (vp : v.1.Coprime v.2) (wp : w.1.Coprime w.2)
    (vstep : multiplier Q r v ≠ 0)
    (vu : v.2.Coprime q) (wu : w.2.Coprime q) (same : FieldIncidences.slope q w=FieldIncidences.slope q v)
    (c₀ : Fin (n+2)→ℤ) (mark : q ∣ (evaluation (Q:=Q) (r:=r) f v c₀).natAbs) :
    let p := primitive v vb vp
    let w' := primitive w wb wp
    let a := evaluation (Q:=Q) (r:=r) f w c₀/(q:ℤ)
    let t := multiplier Q r w*(determinant v w/(q:ℤ))
    let g := Int.gcd a t
    let D := (q:ℤ)*(g:ℤ)
    let h := (t/(g:ℤ)).natAbs
    t ≠ 0 →
    D ≠ 0 ∧ 0<h ∧ (∀ c : Fibre p c₀, D ∣ evaluation (Q:=Q) (r:=r) f w c.val) ∧
    Set.range (fun i : Image p w' w' c₀ => cofactor (Q:=Q) (r:=r) f w D i.val.1) =
      Set.range (fun j : ℤ => (GaussianContent.value (a/(g:ℤ)) h j:ℚ)) := by
  intro p w' a t g D h step
  have g0 : (g:ℤ) ≠ 0 := fun zero => step
    (zero_dvd_iff.mp (zero ▸ Int.gcd_dvd_right a t))
  have q0 : (q:ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have D0 : D ≠ 0 := mul_ne_zero q0 g0
  have ga := Int.ediv_mul_cancel (Int.gcd_dvd_left a t)
  have gt := Int.ediv_mul_cancel (Int.gcd_dvd_right a t)
  have stepDiv : t/(g:ℤ) ≠ 0 := by
    intro zero
    rw [zero,zero_mul] at gt
    exact step gt.symm
  have images := original_range f v w vb wb vp wp vu wu same c₀ mark
  let A := fun c : Fibre p c₀ => evaluation (Q:=Q) (r:=r) f w c.val
  have affine (c : Fibre p c₀) (j : ℤ) (hj : A c/(q:ℤ)=a+t*j) :
      A c = D*(a/(g:ℤ)+(t/(g:ℤ))*j) := by
    have mult := Int.ediv_mul_cancel (activated f v w vb vp vstep vu wu same c₀ mark c)
    change A c/(q:ℤ)*(q:ℤ) = A c at mult
    calc
      A c = (a+t*j)*(q:ℤ) := by rw [←hj]; exact mult.symm
      _ = D*(a/(g:ℤ)+(t/(g:ℤ))*j) := by
        dsimp only [D]
        linear_combination -(q:ℤ)*ga - (q:ℤ)*j*gt
  have index (c : Fibre p c₀) : ∃ j : ℤ, A c/(q:ℤ)=a+t*j := by
    have hit : A c/(q:ℤ) ∈ Set.range (fun c : Fibre p c₀ => A c/(q:ℤ)) := ⟨c,rfl⟩
    change Set.range (fun c : Fibre p c₀ => A c/(q:ℤ)) =
      Set.range (fun j : ℤ => a+t*j) at images
    rw [images] at hit
    obtain ⟨j,hj⟩ := hit
    exact ⟨j,hj.symm⟩
  have divides (c : Fibre p c₀) : D ∣ A c := by
    obtain ⟨j,hj⟩ := index c
    exact ⟨_,affine c j hj⟩
  refine ⟨D0,Int.natAbs_pos.mpr stepDiv,divides,?_⟩
  have onRead (c : Fibre p c₀) (j : ℤ) (hj : A c/(q:ℤ)=a+t*j) :
      cofactor (Q:=Q) (r:=r) f w D (read w' c.val) =
        ((a/(g:ℤ)+(t/(g:ℤ))*j : ℤ):ℚ) := by
    dsimp only [cofactor, w']
    rw [←rational_divided_value f w wb wp c.val D (divides c)]
    change ((A c / D : ℤ):ℚ) = _
    rw [affine c j hj,Int.mul_ediv_cancel_left _ D0]
  have signed : Set.range (fun i : Image p w' w' c₀ => cofactor (Q:=Q) (r:=r) f w D i.val.1) =
      Set.range (fun j : ℤ => ((a/(g:ℤ)+(t/(g:ℤ))*j : ℤ):ℚ)) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨c,rc⟩ := i.property
      obtain ⟨j,hj⟩ := index c
      have first : read w' c.val = i.val.1 := congrArg Prod.fst rc
      exact ⟨j, (onRead c j hj).symm.trans (congrArg (cofactor (Q:=Q) (r:=r) f w D) first)⟩
    · rintro ⟨j,rfl⟩
      have hit : a+t*j ∈ Set.range (fun j : ℤ => a+t*j) := ⟨j,rfl⟩
      change Set.range (fun c : Fibre p c₀ => A c/(q:ℤ)) =
        Set.range (fun j : ℤ => a+t*j) at images
      rw [←images] at hit
      obtain ⟨c,hc⟩ := hit
      exact ⟨locate w' w' c, onRead c j hc⟩
  rw [signed]
  have ranged := congrArg (fun S : Set ℤ => (fun j : ℤ => (j:ℚ)) '' S)
    (either_stride (a/(g:ℤ)) (t/(g:ℤ)))
  simpa only [←Set.range_comp,Function.comp_def,h] using ranged

end Wave3GPhysicalProgression

#print axioms Wave3GPhysicalProgression.stripped_image
