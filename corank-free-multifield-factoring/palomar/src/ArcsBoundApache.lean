/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AnnihilatorProduct
public import DedekindEulerProducts
public import PrimeToPCyclotomic
public import PrimitiveConductorFactors
public import PrimitiveEulerProducts
public import QuotientKernel

@[expose] public section

open Ideal NumberField Nat DirichletCharacter
open IsCyclotomicExtension.Rat
open scoped BigOperators Pointwise IsMulCommutative

noncomputable section

namespace ArcsBound

attribute [local instance] Classical.propDecidable

local instance (q : ℕ) [NeZero q] : Fintype (DirichletCharacter ℂ q) :=
  Fintype.ofFinite _

private theorem map_le_kernel_iff {q : ℕ} [NeZero q] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {q} ℚ L] (H : Subgroup Gal(L/ℚ)) (χ : DirichletCharacter ℂ q) :
    H.map (galEquivZMod q L).toMonoidHom ≤ χ.toUnitHom.ker ↔
      ∀ σ ∈ H, χ (galEquivZMod q L σ) = 1 := by
  constructor
  · intro h σ hσ
    have hx := h (Subgroup.mem_map_of_mem (galEquivZMod q L).toMonoidHom hσ)
    have he : χ.toUnitHom (galEquivZMod q L σ) = 1 := MonoidHom.mem_ker.mp hx
    simpa only [MulChar.coe_toUnitHom, Units.val_one] using congrArg Units.val he
  · rintro h u ⟨σ, hσ, rfl⟩
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.toUnitHom_eq, Units.val_one]
    exact h σ hσ

private theorem rationalFactor_eq_product (q : ℕ) [NeZero q] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {q} ℚ L] (K : IntermediateField ℚ L) (p : Primes) (s : ℂ) :
    DedekindEulerProducts.rationalEulerFactor K p.1 s =
      ∏ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
        ∀ σ ∈ K.fixingSubgroup, χ (galEquivZMod q L σ) = 1),
        (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))⁻¹ := by
  letI : Fact (Nat.Prime p.1) := ⟨p.2⟩
  letI : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {q} ℚ L
  let e := galEquivZMod q L
  let 𝔭 : Ideal ℤ := span {(p.1 : ℤ)}
  letI : 𝔭.IsMaximal := Int.ideal_span_isMaximal_of_prime p.1
  letI : NeZero 𝔭 := ⟨by simp [𝔭, Ideal.zero_eq_bot, p.2.ne_zero]⟩
  obtain ⟨⟨Q, hQ, hQover⟩⟩ := 𝔭.nonempty_primesOver (S := 𝓞 L)
  let P := Q.under (𝓞 K)
  letI : P.IsMaximal := .of_liesOver_isMaximal P 𝔭
  let I := (Q.inertia Gal(L/ℚ)).map e.toMonoidHom
  let r : Gal(L/ℚ) →* Gal(K/ℚ) := AlgEquiv.restrictNormalHom K
  let f := r.comp e.symm.toMonoidHom
  let J := P.inertia Gal(K/ℚ)
  let H := f.ker ⊔ I
  let m := q / p.1 ^ q.factorization p.1
  let M := primeToPSubfield q p.1 L
  let z := (p : ℂ) ^ (-s)
  letI : NeZero m := ⟨(Nat.ordCompl_pos p.1 (NeZero.ne q)).ne'⟩
  obtain ⟨σ, hGen, hUnit⟩ := exists_primeToP_frobenius_lift q p.1 L Q
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨w, hw⟩ := (show Function.Surjective r from AlgEquiv.restrictNormalHom_surjective L) g
    exact ⟨e w, by simpa only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using hw⟩
  have hI : I.map f = J := by
    have hcomp : f.comp e.toMonoidHom = r := by ext g; simp [f]
    change ((Q.inertia Gal(L/ℚ)).map e.toMonoidHom).map f = (Q.under (𝓞 K)).inertia Gal(K/ℚ)
    rw [Subgroup.map_map, hcomp, show r = ResidueRestriction.restrictIntegers K L from
      (ResidueRestriction.restrictIntegers_eq_restrictNormalHom K L).symm]
    exact ResidueRestriction.map_inertia K L Q
  have hGenK : MulAction.stabilizer Gal(K/ℚ) P = J ⊔ Subgroup.zpowers (r σ) := by
    have hMap := ResidueRestriction.map_stabilizer K L Q
    rw [hGen, Subgroup.map_sup, MonoidHom.map_zpowers, ResidueRestriction.map_inertia,
      ResidueRestriction.restrictIntegers_eq_restrictNormalHom] at hMap
    exact hMap.symm
  have hKer : f.ker = K.fixingSubgroup.map e.toMonoidHom := by
    ext u
    rw [Subgroup.mem_map_equiv, MonoidHom.mem_ker, ← K.restrictNormalHom_ker, MonoidHom.mem_ker]
    rfl
  have hClass (χ : DirichletCharacter ℂ q) :
      (∀ u ∈ H, χ u = 1) ↔
        (∀ τ ∈ K.fixingSubgroup, χ (e τ) = 1) ∧ Nat.Coprime p.1 χ.conductor := by
    have heq : (∀ u ∈ H, χ u = 1) ↔ H ≤ χ.toUnitHom.ker := by
      simp only [SetLike.le_def, MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom,
        Units.val_one]
    rw [heq]
    change (f.ker ⊔ (Q.inertia Gal(L/ℚ)).map e.toMonoidHom ≤ χ.toUnitHom.ker) ↔ _
    rw [sup_le_iff, hKer, inertia_eq_primeToP_fixingSubgroup q p.1 L Q]
    change ((_ ≤ χ.toUnitHom.ker) ∧ ((_ : Subgroup Gal(L/ℚ)).map
      (galEquivZMod q L).toMonoidHom ≤ χ.toUnitHom.ker)) ↔ _
    rw [map_le_kernel_iff, map_le_kernel_iff]
    refine and_congr_right fun _ ↦ ?_
    exact (mem_intermediateFieldEquivSubgroupChar_iff q L ℂ M χ).symm.trans
      ((mem_intermediateFieldEquivSubgroupChar_iff_conductor_dvd q L ℂ M
        (Nat.ordCompl_dvd q p.1) χ).trans (conductor_dvd_ordCompl_iff p.2 χ))
  have heval (χ : DirichletCharacter ℂ q) (hχ : Nat.Coprime p.1 χ.conductor) :
      χ.primitiveCharacter p = χ (e σ) := by
    have hThrough : χ.FactorsThrough m :=
      (χ.mem_conductorSet_iff).mp ((χ.mem_conductorSet_iff_conductor_dvd
        (Nat.ordCompl_dvd q p.1)).mpr ((conductor_dvd_ordCompl_iff p.2 χ).mpr hχ))
    obtain ⟨hmq, ψ, rfl⟩ := hThrough
    exact primitiveCharacter_apply_of_unitsMap hmq
      (Nat.coprime_ordCompl p.2 (NeZero.ne q)) ψ (e σ) hUnit
  let all := Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
    ∀ τ ∈ K.fixingSubgroup, χ (e τ) = 1)
  let good := Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
    ∀ u ∈ H, χ u = 1)
  have hSubset : good ⊆ all := by
    intro χ hχ
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    simpa only [all, Finset.mem_filter, Finset.mem_univ, true_and] using (hClass χ).mp hχ |>.1
  have hProd :
      (∏ χ ∈ all, (1 - χ.primitiveCharacter p * z)⁻¹) =
        (∏ χ ∈ good, (1 - χ (e σ) * z))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    calc
      _ = ∏ χ ∈ good, (1 - χ.primitiveCharacter p * z)⁻¹ := by
        symm
        apply Finset.prod_subset hSubset
        intro χ hA hNot
        have hχ : ¬Nat.Coprime p.1 χ.conductor := by
          intro hc
          apply hNot
          simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hClass χ).mpr ⟨(Finset.mem_filter.mp hA).2, hc⟩
        simp [primitiveCharacter_apply_prime_eq_zero χ hχ]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro χ hχ
        rw [heval χ ((hClass χ).mp (Finset.mem_filter.mp hχ).2).2]
  change DedekindEulerProducts.rationalEulerFactor K p.1 s =
    ∏ χ ∈ all, (1 - χ.primitiveCharacter p * z)⁻¹
  have hAnn : (∏ χ ∈ good, (1 - χ (e σ) * z)) =
      (1 - z ^ orderOf (QuotientGroup.mk' H (e σ))) ^
        (Nat.card ((ZMod q)ˣ ⧸ H) / orderOf (QuotientGroup.mk' H (e σ))) := by
    convert prod_sub_annihilator H (e σ) z using 1
    apply Finset.prod_congr
    · ext χ
      simp [good]
    · intro _ _
      rfl
  rw [hProd, hAnn]
  let E := QuotientKernel.quotientEquiv f I hf
  have hCard : Nat.card ((ZMod q)ˣ ⧸ H) = Nat.card (Gal(K/ℚ) ⧸ J) := by
    rw [← hI]
    exact Nat.card_congr E.toEquiv
  have hOrder : orderOf (QuotientGroup.mk' H (e σ)) =
      orderOf (QuotientGroup.mk' J (r σ)) := by
    rw [← hI]
    simpa only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
      using QuotientKernel.orderOf_quotient_mk f I hf (e σ)
  have hInertia : orderOf (QuotientGroup.mk' J (r σ)) = 𝔭.inertiaDegIn (𝓞 K) :=
    (ResidueRestriction.orderOf_modInertia_eq_of_sup_zpowers K 𝔭 P (r σ) hGenK).trans
      (Ideal.inertiaDegIn_eq_inertiaDeg 𝔭 P Gal(K/ℚ)).symm
  have hCount := ResidueRestriction.ncard_primesOver_eq_card_modInertia_div_orderOf
    K 𝔭 P (r σ) hGenK
  rw [hCard, hOrder, ← hCount, hInertia]
  simp only [DedekindEulerProducts.rationalEulerFactor, 𝔭, z, Complex.cpow_nat_mul, inv_pow]

/-- Dedekind zeta of a cyclotomic subfield factors over the primitive characters
associated to that subfield. -/
theorem dedekindZeta_sottocampo (q : ℕ) [NeZero q] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {q} ℚ L] (K : IntermediateField ℚ L) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      ∏ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
          ∀ σ ∈ K.fixingSubgroup, χ (IsCyclotomicExtension.Rat.galEquivZMod q L σ) = 1),
        letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
        DirichletCharacter.LFunction χ.primitiveCharacter s := by
  letI : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {q} ℚ L
  have hDedekind := DedekindEulerProducts.dedekindZeta_hasProd_grouped K hs
  have hDirichlet := hasProd_primitiveLFunctions (Finset.univ.filter
    (fun χ : DirichletCharacter ℂ q => ∀ σ ∈ K.fixingSubgroup, χ (galEquivZMod q L σ) = 1)) hs
  exact hDedekind.unique (hDirichlet.congr_fun (fun p ↦ rationalFactor_eq_product q L K p s))

#print axioms dedekindZeta_sottocampo

end ArcsBound
