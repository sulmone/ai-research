import Lib.TltScratch

/-! Diagnostics, part 4: the structure instances of `tiltTheoryU`. -/

noncomputable section

namespace New.Variety

open CategoryTheory TensorProduct PrimeSpectrum Functor CommRingCat Ideal Period PadicTest
  MonoidalCategory Quotient RingHom IsLocalization Away NeZero Perfection LocallyConstant Submodule
  CommAlgCat ZMod

/-- The `TorsionCoeff` part of `tiltTheoryU`, built from the same auxiliary theorems. -/
def tlt_tc {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (M : ModuleCat OFlat) : TorsionCoeff (genericTestOver Ω) where
  functor := tilt ⋙ moduleCoeff (tensorCoeff M)
  prime_smul_eq_zero := @tiltTheoryR._proof_10 p Ω _ _ M
  zariski_descent := @tiltTheoryR._proof_13 p Ω _ _ M

/-- `tiltTheoryU` with the `TorsionCoeff` part named. -/
def tlt_th {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (M : ModuleCat OFlat) (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) :
    Theory (genericTestOver Ω) where
  toTorsionCoeff := tlt_tc Ω M
  restrict_surjective := tiltTheoryU._proof_2 Ω M (tiltTheory_suppU Ω M ac)
  dies_near := tiltTheoryU._proof_3 Ω M (tiltTheory_suppU Ω M ac)


/-- `tiltTheoryU` without the `have`: the support lemma is applied in place. -/
def tlt_th2 {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (M : ModuleCat OFlat) (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) :
    Theory (genericTestOver Ω) where
  functor := tilt ⋙ moduleCoeff (tensorCoeff M)
  prime_smul_eq_zero := @tiltTheoryR._proof_10 p Ω _ _ M
  zariski_descent := @tiltTheoryR._proof_13 p Ω _ _ M
  restrict_surjective := tiltTheoryU._proof_2 Ω M (tiltTheory_suppU Ω M ac)
  dies_near := tiltTheoryU._proof_3 Ω M (tiltTheory_suppU Ω M ac)

/-- `tiltTheoryU` with its `have`, but the `TorsionCoeff` part named. -/
def tlt_th3 {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (M : ModuleCat OFlat) (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) :
    Theory (genericTestOver Ω) :=
  have h_supp := tiltTheory_suppU Ω M ac
  { toTorsionCoeff := tlt_tc Ω M
    restrict_surjective := tiltTheoryU._proof_2 Ω M h_supp
    dies_near := tiltTheoryU._proof_3 Ω M h_supp }

/-- `tiltTheoryU` rebuilt from its auxiliary theorems, exactly as it elaborates. -/
def tlt_th4 {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (M : ModuleCat OFlat) (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) :
    Theory (genericTestOver Ω) :=
  have h_supp := tiltTheory_suppU Ω M ac
  { functor := tilt ⋙ moduleCoeff (tensorCoeff M)
    prime_smul_eq_zero := @tiltTheoryR._proof_10 p Ω _ _ M
    zariski_descent := @tiltTheoryR._proof_13 p Ω _ _ M
    restrict_surjective := tiltTheoryU._proof_2 Ω M h_supp
    dies_near := tiltTheoryU._proof_3 Ω M h_supp }

end New.Variety

end
