import Lib.PadicComparison.Primitive.PeriodCoefficients

/-! Statement and definitional-equality check for the `tiltTheory` change.
`tiltTheoryOrig` is the definition on `main` 8c828eda, verbatim (with the `have`). Run against the
patched build: if `tiltTheory_eq_orig` is accepted by `rfl`, the patched `tiltTheory` has the same
type and is definitionally equal to the original. -/

noncomputable section

namespace New.Variety

open CategoryTheory TensorProduct PrimeSpectrum Functor CommRingCat Ideal Period PadicTest
  MonoidalCategory Quotient RingHom IsLocalization Away NeZero Perfection LocallyConstant Submodule
  CommAlgCat ZMod

def tiltTheoryOrig {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (M : ModuleCat OFlat) (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) :
    Theory (genericTestOver Ω) :=
  have h_supp := tiltTheory_supp Ω M ac
  { functor := tilt ⋙ moduleCoeff (tensorCoeff M)
    prime_smul_eq_zero c x := ULift.down_injective (show p • x.down = 0 by
      simp [natCast_eq_zero_of_algebra_oFlat, ← Nat.cast_smul_eq_nsmul OFlat])
    -- Zariski descent: tilting and `· ⊗ M` keep the product of two tests. The rings `R[1/p]` do
    -- not depend on the ground field in `hasZariskiDescent_genericOver`, so `ℚ` will do.
    zariski_descent :=
      letI : EmbeddedInQpBar p ℚ := {}
      hasZariskiDescent_genericOver (k := ℚ) (𝟭 PadicTest)
        ⟨exists_isQuotientByElem, fun f g hfg ↦ (bijective_prod_tilt f g hfg).map_prod
          (moduleCoeff (MonoidalCategory.tensorRight M) ⋙ forget AddCommGrpCat)⟩
    -- By `h_supp` it is enough that `R♭ ⊗ M → (R♭ ⧸ J) ⊗ M` is onto.
    restrict_surjective c I :=
      (h_supp c I).1 (ULift.map_surjective.2 (LinearMap.rTensor_surjective M Quot.exists_rep))
    dies_near c I x hx n hn hI := by
      -- By `h_supp`, `x` has image zero in `(R♭ ⧸ J) ⊗ M`.
      obtain ⟨a, ha, h_dies⟩ :=
        c.mem_nearZeros_of_rTensor_eq_zero I M x.down (congrArg ULift.down ((h_supp c I).2 x hx))
      -- `1 - a ∉ n`, since `a ∈ I ≤ n` and `1 ∉ n`.
      exact ⟨(1 - a : c.GenericRing), (n.sub_mem_iff_left (hI ha)).1.mt n.one_notMem, fun d f hf ↦
        congrArg _ (h_dies d f hf)⟩ }


theorem tiltTheory_eq_orig {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (M : ModuleCat OFlat) (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) :
    tiltTheory Ω M ac = tiltTheoryOrig Ω M ac := rfl

end New.Variety

#check @New.Variety.tiltTheory
#check @New.Variety.tiltTheoryOrig
#print axioms New.Variety.tiltTheory_eq_orig
