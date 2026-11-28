import Definitions.Def_DetDLP_OpenAIAppendixD
import Theorems.Thm_DetDLP_m13a_irred_poly_machine

open Polynomial DetDLP DetDLP.AppendixD4 DetDLP.ResidualScalarOracle

namespace ClosedLean.RingBridge
noncomputable section

open DetDLP_M13A_IrredHermite

private theorem binary_coeff (w : List Bool) :
    (∀ i, (polynomial ℤ w).coeff i = 0 ∨ (polynomial ℤ w).coeff i = 1) ∧
    ∀ i, w.length ≤ i → (polynomial ℤ w).coeff i = 0 := by
  induction w with
  | nil => simp [polynomial]
  | cons b w ih =>
    simp only [polynomial, coeff_add, coeff_C_mul_X_pow, List.length_cons]
    constructor
    · intro i
      by_cases e : w.length = i
      · subst i; rw [ih.2 _ le_rfl]; cases b <;> simp
      · simpa [e, Ne.symm e] using ih.1 i
    · intro i hi
      simp [show i ≠ w.length by omega, ih.2 i (by omega)]

/-- The replay's irreducible finder supplies an admitted temporary ring of every positive degree. -/
theorem temporary_modulus (κ : ℕ) (hκ : 0 < κ) :
    let f := polynomial ℤ (findIrredPoly κ)
    let input := List.replicate κ true ++ List.replicate (2^κ) false
    f.Monic ∧ f.natDegree = κ ∧ RingOK f ∧ irredMachine input = findIrredPoly κ := by
  let f := polynomial ℤ (findIrredPoly κ)
  obtain ⟨hm,hd,hi⟩ := m13a_irred_poly_machine.2.1 κ hκ
  have hp : 0 < f.natDegree := hd.symm ▸ hκ
  refine ⟨hm,hd,⟨hp,hi,fun i _ => (binary_coeff (findIrredPoly κ)).1 i⟩,?_⟩
  let inp := List.replicate κ true ++ List.replicate (2^κ) false
  have hcount : (inp.filter id).length = κ := by simp [inp]
  have hsize : 2^κ ≤ inp.length := by simp [inp]
  have spec := m13a_irred_poly_machine.2.2 inp
  dsimp only at spec
  rw [hcount] at spec
  exact spec hsize

private abbrev modPoly (f : ℤ[X]) (P : ℕ) := f.map (Int.castRingHom (ZMod (2^P)))

/-- Constants identify the full linear quotient, including the modulus X + 1. -/
def linearConstants {f : ℤ[X]} (hf : f.Monic) (h1 : f.natDegree = 1) (P : ℕ) :
    ZMod (2^P) ≃+* U f P := RingEquiv.ofBijective (AdjoinRoot.of _) (by
  let a : ZMod (2^P) := -((f.coeff 0 : ℤ) : ZMod (2^P))
  have he : modPoly f P = X - C a := by
    conv_lhs => unfold modPoly; rw [hf.eq_X_add_C h1]
    simp [a]
  change Function.Bijective (AdjoinRoot.of (modPoly f P))
  rw [he]
  exact (quotientSpanXSubCAlgEquiv a).symm.bijective)

private def baseMap {f : ℤ[X]} (hf : f.Monic) (h1 : f.natDegree = 1) (g : ℤ[X]) (P : ℕ) :
    U f P →+* U g P := (AdjoinRoot.of _).comp (linearConstants hf h1 P).symm.toRingHom

/-- Apply a coefficient homomorphism while leaving the truncation variable fixed. -/
private def truncMap {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) (l : ℕ) :
    AdjoinRoot ((X : R[X])^l) →+* AdjoinRoot ((X : S[X])^l) :=
  AdjoinRoot.map h _ _ (by simp)

private theorem truncMap_mk {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) (l : ℕ)
    (v : R[X]) : truncMap h l (AdjoinRoot.mk _ v) = AdjoinRoot.mk _ (v.map h) := by
  have e : (truncMap h l).comp (AdjoinRoot.mk _) = (AdjoinRoot.mk _).comp (mapRingHom h) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [truncMap]
    · simp [truncMap]
  exact DFunLike.congr_fun e v

private theorem truncMap_repr {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S) (l : ℕ)
    (x : AdjoinRoot ((X : R[X])^l)) :
    AdjoinRoot.modByMonicHom (monic_X_pow l) (truncMap h l x) =
    (AdjoinRoot.modByMonicHom (monic_X_pow l) x).map h := by
  obtain ⟨v,rfl⟩ := AdjoinRoot.mk_surjective x
  simp only [truncMap_mk, AdjoinRoot.modByMonicHom_mk, map_modByMonic h (monic_X_pow l),
    Polynomial.map_pow, Polynomial.map_X]

/-- Inclusion from a caller's linear modulus into a temporary extension. -/
def embed {f : ℤ[X]} (hf : f.Monic) (h1 : f.natDegree = 1) (g : ℤ[X]) (l P : ℕ) :
    B f l P →+* B g l P := truncMap (baseMap hf h1 g P) l

private theorem repr_of_scalar {g : ℤ[X]} (hg : g.Monic) (hd : 0 < g.natDegree)
    (P : ℕ) (a : ZMod (2^P)) :
    AdjoinRoot.modByMonicHom (hg.map _) (AdjoinRoot.of (modPoly g P) a) = C a := by
  nontriviality ZMod (2^P)
  rw [← AdjoinRoot.mk_C, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (hg.map _)).mpr]
  apply degree_C_le.trans_lt
  rw [degree_eq_natDegree ((hg.map (Int.castRingHom (ZMod (2^P)))).ne_zero), hg.natDegree_map]
  exact_mod_cast hd

/-- The target's constant coordinate agrees with the source. Every other coordinate is zero. -/
theorem word_embed {f g : ℤ[X]} (hf : f.Monic) (h1 : f.natDegree = 1)
    (hg : g.Monic) (hd : 0 < g.natDegree) {l P : ℕ} (x : B f l P) (j : Fin l)
    (i : Fin g.natDegree) : word g l P hg (embed hf h1 g l P x) j i =
    if i.val = 0 then word f l P hf x j ⟨0, by omega⟩ else 0 := by
  unfold ResidualScalarOracle.word embed
  rw [truncMap_repr, coeff_map]
  let b := (AdjoinRoot.modByMonicHom (monic_X_pow l) x).coeff j.val
  obtain ⟨a,ha⟩ := (linearConstants hf h1 P).surjective b
  change ((AdjoinRoot.modByMonicHom _ (baseMap hf h1 g P b)).coeff i.val).val =
    if i.val = 0 then ((AdjoinRoot.modByMonicHom _ b).coeff 0).val else 0
  rw [← ha]
  have base : baseMap hf h1 g P ((linearConstants hf h1 P) a) = AdjoinRoot.of _ a := by simp [baseMap]
  rw [base, repr_of_scalar hg hd]
  change _ = if i.val = 0 then
    ((AdjoinRoot.modByMonicHom _ (AdjoinRoot.of (modPoly f P) a)).coeff 0).val else 0
  rw [repr_of_scalar hf (by omega)]
  by_cases hi : i.val = 0 <;> simp [coeff_C, hi]

/-- Reconstruct in the source ring from the constant coordinate of each outer coefficient. -/
def descend (f : ℤ[X]) {g : ℤ[X]} (hg : g.Monic) (l P : ℕ) (y : B g l P) : B f l P :=
  AdjoinRoot.mk _ (∑ j : Fin l, monomial j.val (AdjoinRoot.of (modPoly f P)
    ((AdjoinRoot.modByMonicHom (hg.map _)
      ((AdjoinRoot.modByMonicHom (monic_X_pow l) y).coeff j.val)).coeff 0)))

theorem descend_embed {f g : ℤ[X]} (hf : f.Monic) (h1 : f.natDegree = 1)
    (hg : g.Monic) (hd : 0 < g.natDegree) {l P : ℕ} (x : B f l P) :
    descend f hg l P (embed hf h1 g l P x) = x := by
  unfold descend embed
  rw [truncMap_repr]
  simp only [coeff_map, baseMap, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, repr_of_scalar hg hd, coeff_C_zero]
  change AdjoinRoot.mk _ (∑ j : Fin l, monomial j.val ((linearConstants hf h1 P)
    ((linearConstants hf h1 P).symm ((AdjoinRoot.modByMonicHom (monic_X_pow l) x).coeff j.val)))) = x
  simp only [RingEquiv.apply_symm_apply]
  obtain ⟨v,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.modByMonicHom_mk, sum_modByMonic_coeff (monic_X_pow l) (degree_X_pow_le (R := U f P) l)]
  exact AdjoinRoot.mk_leftInverse (monic_X_pow (R := U f P) l) (AdjoinRoot.mk _ v)

/-- A closed contraction can run over the temporary extension and descend once at the end. -/
theorem descend_contract {f g : ℤ[X]} (hf : f.Monic) (h1 : f.natDegree = 1)
    (hg : g.Monic) (hd : 0 < g.natDegree) {l P : ℕ} (G : Graph) (T : Tensor G (B f l P)) :
    descend f hg l P (BTNContract G (fun v α => embed hf h1 g l P (T v α))) = BTNContract G T := by
  have h : embed hf h1 g l P (BTNContract G T) =
      BTNContract G (fun v α => embed hf h1 g l P (T v α)) := by simp [BTNContract]
  rw [← h, descend_embed hf h1 hg hd]

#print axioms temporary_modulus
#print axioms word_embed
#print axioms descend_embed
#print axioms descend_contract
end
end ClosedLean.RingBridge
