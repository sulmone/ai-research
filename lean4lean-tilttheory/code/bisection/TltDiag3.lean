import Lib.TltScratch

/-! Diagnostics, part 3: the factorisation and membership arguments of `h_supp`. -/

noncomputable section

namespace New.Variety

open CategoryTheory TensorProduct PrimeSpectrum Functor CommRingCat Ideal Period PadicTest
  MonoidalCategory Quotient RingHom IsLocalization Away NeZero Perfection LocallyConstant Submodule
  CommAlgCat ZMod

/-- The membership argument (`h_mem`) of `h_supp`. -/
theorem tlt_mem {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (c : PadicTest) (I : Ideal c.GenericRing) :
    let J : Ideal (TiltRing c) := c.nearZeros I fun f ↦ ker (tilt.map f).hom
    ∀ {d : PadicTest} (f : c ⟶ d) (g : CommAlgCat.of OFlat (c.TiltRing ⧸ J) ⟶ tilt.obj d),
      CommAlgCat.ofHom (mkₐ OFlat J) ≫ g = tilt.map f →
        (⟨f⟩ : (reprBy (C := PadicTest) c).obj d) ∈ (killingMaps (ringOf (genericTestOver Ω)) I).obj d := by
  intro J
  exact fun f g hg ↦ (map_eq_bot_iff_le_ker _).2 <| c.le_ker_of_tiltNearZeros_le_ker I f fun y hy ↦
      RingHom.mem_ker.mpr <| (ConcreteCategory.congr_hom hg y).symm.trans
        (mk_ker.ge.trans (ker_le_comap (K := ker g.hom) _) hy)

/-- The factorisation argument (`h_factor`) of `h_supp`. -/
theorem tlt_fac {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (c : PadicTest) (I : Ideal c.GenericRing) :
    let J : Ideal (TiltRing c) := c.nearZeros I fun f ↦ ker (tilt.map f).hom
    ∀ {d : PadicTest} (f : c ⟶ d),
      (⟨f⟩ : (reprBy (C := PadicTest) c).obj d) ∈ (killingMaps (ringOf (genericTestOver Ω)) I).obj d →
      ∃! g : CommAlgCat.of OFlat (c.TiltRing ⧸ J) ⟶ tilt.obj d,
        CommAlgCat.ofHom (mkₐ OFlat J) ≫ g = tilt.map f := by
  intro J
  exact fun {d} f hf ↦ by
    have h_kill : ∀ y ∈ J, (tilt.map f).hom y = 0 := fun y ⟨a, ha, hy⟩ ↦
      hy d f (by simp [show mapGeneric f a = 0 from le_comap_of_map_le hf.le ha])
    refine ⟨ofHom (liftₐ _ (tilt.map f).hom h_kill), rfl, fun g hg ↦ ?_⟩
    ext ⟨y⟩
    exact ConcreteCategory.congr_hom hg y

end New.Variety

end
