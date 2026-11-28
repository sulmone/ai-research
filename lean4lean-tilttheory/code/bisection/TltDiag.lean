import Lib.TltScratch

/-! Diagnostics: each theorem restates one field of `tiltTheory` in the exact form that
`New.Variety.TorsionCoeff.mk` expects, proved by the auxiliary theorem that the elaborator made. -/

noncomputable section

namespace New.Variety

open CategoryTheory PadicTest Period

/-- The Zariski descent field, at the type the structure expects (`ringOf (genericTestOver Ω)`),
proved by the auxiliary theorem stated with `genericOver` over `ℚ`. -/
theorem tlt_zariski {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (M : ModuleCat OFlat) :
    HasZariskiDescent (ringOf (genericTestOver Ω)) (tilt ⋙ moduleCoeff (tensorCoeff M)) :=
  @tiltTheoryR._proof_13 p Ω _ _ M

/-- The `p`-torsion field, at the type the structure expects. -/
theorem tlt_smul {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (M : ModuleCat OFlat) (c : PadicTest) (x : (tilt ⋙ moduleCoeff (tensorCoeff M)).obj c) :
    p • x = 0 :=
  @tiltTheoryR._proof_10 p Ω _ _ M c x

end New.Variety

end
