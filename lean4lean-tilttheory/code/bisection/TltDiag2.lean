import Lib.TltScratch

/-! Diagnostics, part 2: pieces of the `h_supp` proof of `tiltTheory`. -/

noncomputable section

namespace New.Variety

open CategoryTheory TensorProduct PrimeSpectrum Functor CommRingCat Ideal Period PadicTest
  MonoidalCategory Quotient RingHom IsLocalization Away NeZero Perfection LocallyConstant Submodule
  CommAlgCat ZMod

/-- The perfectness instance, at the carrier `ac` is applied to. -/
theorem tlt_perf {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (c : PadicTest) (I : Ideal c.GenericRing) :
    PerfectRing (CommAlgCat.of OFlat (c.TiltRing ⧸ (c.nearZeros I fun f ↦ ker (tilt.map f).hom))) p :=
  c.perfectRing_quotient_tiltNearZeros I

/-- The acyclicity argument of `h_supp`. -/
theorem tlt_ac {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (M : ModuleCat OFlat) (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M)))
    (c : PadicTest) (I : Ideal c.GenericRing) :
    IsAcyclicAt tilt (moduleCoeff (tensorCoeff M))
      (CommAlgCat.of OFlat (c.TiltRing ⧸ (c.nearZeros I fun f ↦ ker (tilt.map f).hom))) :=
  @ac (CommAlgCat.of OFlat (c.TiltRing ⧸ (c.nearZeros I fun f ↦ ker (tilt.map f).hom)))
    (c.perfectRing_quotient_tiltNearZeros I)

end New.Variety

end
