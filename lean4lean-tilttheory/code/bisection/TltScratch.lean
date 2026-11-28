import Lib.PadicComparison.Primitive.PeriodCoefficients

/-! Scratch: variants of `New.Variety.tiltTheory` for measuring lean4lean's cost.
R = the readable edition's definition (grh-lean 72fead10), verbatim, renamed.
U = leanprover-community/riemann-hypothesis PR #5666 form (h_supp as a separate lemma).
C = the compact edition's form, with the readable edition's lemma names. -/

noncomputable section

namespace New.Variety

open CategoryTheory TensorProduct PrimeSpectrum Functor CommRingCat Ideal Period PadicTest
  MonoidalCategory Quotient RingHom IsLocalization Away NeZero Perfection LocallyConstant Submodule
  CommAlgCat ZMod


/-- The theory (`New.Variety.Theory`, for the prime `ℓ = p`) on `p`-adic tests along `R ↦ R[1/p]`
(`New.Variety.genericTestOver`), with coefficients `R ↦ R♭ ⊗_{O♭} M`. It needs `p` invertible in
`Ω`, and every perfect `O♭`-algebra acyclic for these coefficients (`ac`,
`New.Variety.IsAcyclicOnPerfect`). For an ideal `I` of `R[1/p]`, the maps of tests that kill `I` are
those whose tilt factors, uniquely, through the perfect quotient `R♭ ⧸ J`, with
`J = PadicTest.tiltNearZeros c I`. Besides `p` killing the coefficients and Zariski descent (tilting
and `· ⊗ M` keep products), this gives the two other properties of a theory: restriction of
cohomology to these maps is onto, and a section that dies along them vanishes near every maximal
ideal containing `I`. -/
def tiltTheoryR {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (M : ModuleCat OFlat) (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) :
    Theory (genericTestOver Ω) :=
  let J (c : PadicTest) (I : Ideal c.GenericRing) : Ideal (TiltRing c) :=
    c.nearZeros I fun f ↦ ker (tilt.map f).hom
  -- The maps that kill `I` are those whose tilt factors, uniquely, through the perfect algebra
  -- `TiltRing c ⧸ J c I`.
  have h_supp (c : PadicTest) (I : Ideal c.GenericRing) :=
    surjective_and_map_eq_zero_of_quotient_sieve tilt
      (R := killingMaps (ringOf (genericTestOver Ω)) I)
      (CommAlgCat.ofHom (mkₐ OFlat (J c I)))
      (fun {d} f hf ↦ by
        have h_kill : ∀ y ∈ J c I, (tilt.map f).hom y = 0 := fun y ⟨a, ha, hy⟩ ↦
          hy d f (by simp [show mapGeneric f a = 0 from le_comap_of_map_le hf.le ha])
        refine ⟨ofHom (liftₐ _ (tilt.map f).hom h_kill), rfl, fun g hg ↦ ?_⟩
        ext ⟨y⟩
        exact ConcreteCategory.congr_hom hg y)
      (fun f g hg ↦ (map_eq_bot_iff_le_ker _).2 <| c.le_ker_of_tiltNearZeros_le_ker I f fun y hy ↦
        RingHom.mem_ker.mpr <| (ConcreteCategory.congr_hom hg y).symm.trans
          (mk_ker.ge.trans (ker_le_comap (K := ker g.hom) _) hy))
      (@ac (CommAlgCat.of OFlat (c.TiltRing ⧸ J c I)) (c.perfectRing_quotient_tiltNearZeros I))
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



/-- The support statement behind `tiltTheory`. Let `J = PadicTest.tiltNearZeros c I`, so the maps of
tests killing `I` are those whose tilt factors, uniquely, through the perfect algebra `R♭ ⧸ J`.
Then restriction of cohomology to these maps is onto as soon as `R♭ ⊗ M → (R♭ ⧸ J) ⊗ M` is, and a
section that dies along these maps has image zero in `(R♭ ⧸ J) ⊗ M`. It is a separate lemma so that
`tiltTheory` stays small for the kernel. -/
lemma tiltTheory_suppU {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p]
    [Algebra Ω ℂ_[p]] (M : ModuleCat OFlat)
    (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) (c : PadicTest)
    (I : Ideal c.GenericRing) :
    let J : Ideal (TiltRing c) := c.nearZeros I fun f ↦ ker (tilt.map f).hom
    let q : tilt.obj c ⟶ CommAlgCat.of OFlat (c.TiltRing ⧸ J) := CommAlgCat.ofHom (mkₐ OFlat J)
    (Function.Surjective ((moduleCoeff (tensorCoeff M)).map q) → ∀ n : ℕ,
      Function.Surjective (H.map (tilt ⋙ moduleCoeff (tensorCoeff M))
        (freeAb.map (killingMaps (ringOf (genericTestOver Ω)) I).ι) n)) ∧
    ∀ x : (tilt ⋙ moduleCoeff (tensorCoeff M)).obj c,
      (∀ (d : PadicTest) (f : c ⟶ d), ⟨f⟩ ∈ (killingMaps (ringOf (genericTestOver Ω)) I) d →
        (tilt ⋙ moduleCoeff (tensorCoeff M)).map f x = 0) →
      (moduleCoeff (tensorCoeff M)).map q x = 0 := by
  intro J q
  refine surjective_and_map_eq_zero_of_quotient_sieve tilt
    (R := killingMaps (ringOf (genericTestOver Ω)) I) q
    (fun {d} f hf ↦ by
      have h_kill : ∀ y ∈ J, (tilt.map f).hom y = 0 := fun y ⟨a, ha, hy⟩ ↦
        hy d f (by simp [show mapGeneric f a = 0 from le_comap_of_map_le hf.le ha])
      refine ⟨ofHom (liftₐ _ (tilt.map f).hom h_kill), rfl, fun g hg ↦ ?_⟩
      ext ⟨y⟩
      exact ConcreteCategory.congr_hom hg y)
    (fun f g hg ↦ (map_eq_bot_iff_le_ker _).2 <| c.le_ker_of_tiltNearZeros_le_ker I f fun y hy ↦
      RingHom.mem_ker.mpr <| (ConcreteCategory.congr_hom hg y).symm.trans
        (mk_ker.ge.trans (ker_le_comap (K := ker g.hom) _) hy))
    (@ac (CommAlgCat.of OFlat (c.TiltRing ⧸ J)) (c.perfectRing_quotient_tiltNearZeros I))

/-- The theory (`New.Variety.Theory`, for the prime `ℓ = p`) on `p`-adic tests along `R ↦ R[1/p]`
(`New.Variety.genericTestOver`), with coefficients `R ↦ R♭ ⊗_{O♭} M`. It needs `p` invertible in
`Ω`, and every perfect `O♭`-algebra acyclic for these coefficients (`ac`,
`New.Variety.IsAcyclicOnPerfect`). For an ideal `I` of `R[1/p]`, the maps of tests that kill `I` are
those whose tilt factors, uniquely, through the perfect quotient `R♭ ⧸ J`, with
`J = PadicTest.tiltNearZeros c I`. Besides `p` killing the coefficients and Zariski descent (tilting
and `· ⊗ M` keep products), this gives the two other properties of a theory: restriction of
cohomology to these maps is onto, and a section that dies along them vanishes near every maximal
ideal containing `I`. -/
def tiltTheoryU {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (M : ModuleCat OFlat) (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) :
    Theory (genericTestOver Ω) :=
  have h_supp := tiltTheory_suppU Ω M ac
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


/-- Compact-edition form (grh-compact/src/Lib/PadicComparison/Primitive/TiltedTheory.lean), with the
readable edition's lemma names. -/
def tiltTheoryC {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (M : ModuleCat OFlat) (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) :
    Theory (genericTestOver Ω) :=
  let J (c : PadicTest) (I : Ideal c.GenericRing) : Ideal (TiltRing c) :=
    c.nearZeros I fun f ↦ ker (tilt.map f).hom
  have B (c : PadicTest) (I : Ideal c.GenericRing) :=
    surjective_and_map_eq_zero_of_quotient_sieve tilt
      (R := killingMaps (ringOf (genericTestOver Ω)) I)
      (CommAlgCat.ofHom (mkₐ OFlat (J c I)))
      (fun {d} f hf ↦ by
        have h_kill : ∀ y ∈ J c I, (tilt.map f).hom y = 0 := fun y ⟨a, ha, hy⟩ ↦
          hy d f (by simp [show mapGeneric f a = 0 from le_comap_of_map_le hf.le ha])
        refine ⟨ofHom (liftₐ _ (tilt.map f).hom h_kill), rfl, fun g hg ↦ ?_⟩
        ext ⟨y⟩
        exact ConcreteCategory.congr_hom hg y)
      (fun f g hg ↦ (map_eq_bot_iff_le_ker _).2 <| c.le_ker_of_tiltNearZeros_le_ker I f fun y hy ↦
        RingHom.mem_ker.mpr <| (ConcreteCategory.congr_hom hg y).symm.trans
          (mk_ker.ge.trans (ker_le_comap (K := ker g.hom) _) hy))
      (@ac (CommAlgCat.of OFlat (c.TiltRing ⧸ J c I)) (c.perfectRing_quotient_tiltNearZeros I))
  ⟨⟨tilt ⋙ moduleCoeff (tensorCoeff M), fun c x ↦ congr(⟨$(by simp [natCast_eq_zero_of_algebra_oFlat,
    ← Nat.cast_smul_eq_nsmul OFlat])⟩), letI : EmbeddedInQpBar p ℚ := {}
    hasZariskiDescent_genericOver (𝟭 _) ⟨exists_isQuotientByElem, (bijective_prod_tilt · · ·
    |>.map_prod (moduleCoeff (tensorRight _) ⋙ forget _))⟩⟩,
    (B · · |>.1 (ULift.map_surjective.2 (LinearMap.rTensor_surjective _ Quot.exists_rep))),
    fun c I x h n _ l ↦ (c.mem_nearZeros_of_rTensor_eq_zero I M x.down congr($((B ..).2 x h).1)).elim
    fun a h ↦ ⟨_, (n.sub_mem_iff_left (l h.1)).1.mt n.one_notMem, (congr(⟨$(h.2 · · ·)⟩))⟩⟩

end New.Variety

end
