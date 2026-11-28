import Guard
import Theorems.Thm_DetDLP_d4_unroll_guard_and_residual_bounds

namespace OneStepGuard
open Polynomial Finset DetDLP.AppendixD4 DetDLP.ResidualScalarOracle
open ReplayAux_DetDLP_d4_unroll_guard_and_residual_bounds.DetDLP
noncomputable section
set_option autoImplicit false

abbrev Jet (f : ℤ[X]) (l : ℕ) := IntegralJetTower.Z Local f l
def specialize (f : ℤ[X]) (l q : ℕ) : Jet f l →+* B f l q :=
  IntegralJetTower.zMap (Rat.padicIntegerToZModPow 2 q) f l

/-- Public coefficient order, interpreted first in the 2-local order. -/
def representative {f : ℤ[X]} {l q : ℕ} (hf : f.Monic) (x : B f l q) : Jet f l :=
  AdjoinRoot.mk _ (∑ j : Fin l, monomial j.val (AdjoinRoot.mk _
    (∑ i : Fin f.natDegree, monomial i.val (word f l q hf x j i : Local))))

theorem specialize_repr {f : ℤ[X]} {l q : ℕ} (hf : f.Monic) (n : ℕ) (x : B f l q) :
    specialize f l n (representative hf x) = lift hf n x := by
  unfold specialize representative lift IntegralJetTower.zMap IntegralJetTower.uMap MonicSpecialization.specialize
  simp only [← C_mul_X_pow_eq_monomial, map_sum, map_mul, map_pow, map_natCast, AdjoinRoot.mk_X,
    AdjoinRoot.mk_C, AdjoinRoot.map_root, AdjoinRoot.map_of]

private theorem reconstruct {R : Type} [CommRing R] {g : R[X]} (hg : g.Monic) {d : ℕ}
    (hd : g.degree ≤ d) (z : AdjoinRoot g) :
    (AdjoinRoot.mk g) (∑ i : Fin d, monomial i.val ((AdjoinRoot.modByMonicHom hg z).coeff i.val)) = z := by
  have h := sum_modByMonic_coeff hg (p := AdjoinRoot.modByMonicHom hg z) hd
  rw [← AdjoinRoot.modByMonicHom_mk hg, AdjoinRoot.mk_leftInverse hg z] at h
  rw [h, AdjoinRoot.mk_leftInverse hg]

theorem specialize_repr_self {f : ℤ[X]} {l q : ℕ} (hf : f.Monic) (x : B f l q) :
    specialize f l q (representative hf x) = x := by
  rw [specialize_repr]
  unfold lift word
  simp only [ZMod.natCast_zmod_val]
  simp_rw [reconstruct (hf.map _) (degree_map_le.trans (degree_le_natDegree (p := f)))]
  exact reconstruct (monic_X_pow l) (degree_X_pow_le _) x

private theorem scalar_kernel (q : ℕ) (x : Local) (hx : Rat.padicIntegerToZModPow 2 q x = 0) :
    (2 : Local)^q ∣ x := by
  let r : ℚ := x.val
  have hn := Rat.padicIntegerToZModPow_mul_den 2 q x
  rw [hx, zero_mul] at hn
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd r.num (2^q)).mp hn.symm
  have hpad := PadicInt.isUnit_den (p := 2) r
    (Padic.norm_rat_le_one (Rat.padicValuation_le_one_iff.mp x.property))
  have hu : IsUnit (r.den : ZMod 2) := by simpa using hpad.map (PadicInt.toZMod : ℤ_[2] →+* ZMod 2)
  have hu' : IsUnit (r.den : Local) := by
    simpa only [Int.cast_natCast] using (local_unit (b := (r.den : ℤ)) (by simpa using hu.ne_zero))
  refine ⟨(z : Local) * Ring.inverse (r.den : Local), ?_⟩
  have he : x * (r.den : Local) = (r.num : Local) := by
    apply Subtype.ext
    exact r.mul_den_eq_num
  rw [hz] at he
  push_cast at he
  calc
    x = (x * (r.den : Local)) * Ring.inverse _ := (Ring.mul_inverse_cancel_right _ _ hu').symm
    _ = _ := by rw [he, mul_assoc]

theorem specialize_congr {f : ℤ[X]} {l q : ℕ} (hf : f.Monic) {x y : Jet f l}
    (h : specialize f l q x = specialize f l q y) : (2 : Jet f l)^q ∣ x-y :=
  IntegralJetTower.divides _ f l hf q (scalar_kernel q) _ (by change specialize f l q (x-y) = 0; rw [map_sub, h, sub_self])

/-- D.16 at child precision suffices. The target uses a separate canonical lift
for each of the 64 actual child residues. -/
theorem point_replacement {M a u l p : ℕ} {f : ℤ[X]} (hf : f.Monic) (huM : u ≤ M)
    (t : Node a u) (k : Fin (points M a)) {m : ℕ}
    (Z : Fin m → Fin 64 → B f l (p + increase M a u (level t.val))) (F : Jet f l)
    (hlocal : specialize f l (p + increase M a u (level t.val)) F = ∑ b, ∏ g, Z b g) :
    AdjoinRoot.of _ (weight p huM t f k) * (∑ b, ∏ g, lift hf (p + loss M a u 0) (Z b g)) =
    AdjoinRoot.of _ (weight p huM t f k) * specialize f l (p + loss M a u 0) F := by
  let A := ∑ b, ∏ g, representative hf (Z b g)
  have h : (2 : Jet f l)^(p + increase M a u (level t.val)) ∣ A - F := by
    apply specialize_congr hf
    simp only [A, map_sum, map_prod, specialize_repr_self, hlocal]
  apply step_error
  simpa only [A, map_sub, map_pow, map_ofNat, map_sum, map_prod, specialize_repr] using
    map_dvd (specialize f l (p + loss M a u 0)) h

/-- Error in the parent contributes zero after multiplication by the full guard. -/
theorem parent_replacement {p G l : ℕ} {f : ℤ[X]} (hf : f.Monic) (P : Jet f l) (x : B f l p)
    (h : specialize f l p P = x) :
    2^G * specialize f l (p+G) P = 2^G * lift hf (p+G) x := by
  have hd := specialize_congr hf (y := representative hf x) (h.trans (specialize_repr_self hf x).symm)
  have he := map_dvd (specialize f l (p+G)) hd
  simp only [map_sub, map_pow, map_ofNat, specialize_repr] at he
  apply guarded_error (G := G) (d := 0) (p := p) (q := p) (by omega) (by omega)
    (DlpBridge.two_pow_B ..) (by simp) he

/-- Assuming the characteristic-zero Hermite identity and the local D.16 identities,
transfer recombination to the exact heterogeneous-precision finite rings. -/
theorem recombine {M a u l p : ℕ} {f : ℤ[X]} (hf : f.Monic) (huM : u ≤ M)
    (m : Node a u → ℕ) (Z : (t : Node a u) → Fin (points M a) → Fin (m t) → Fin 64 →
       B f l (p + increase M a u (level t.val)))
    (F : Node a u → Fin (points M a) → Jet f l) (P : Jet f l) (x : B f l p)
    (hlocal : ∀ t k, specialize f l (p + increase M a u (level t.val)) (F t k) = ∑ b, ∏ g, Z t k b g)
    (hparent : specialize f l p P = x)
    (hexact : (∑ t, ∑ k, AdjoinRoot.of _ (rawWeight M t f k) *
        IntegralJetTower.zMap Local.subtype f l (F t k)) = IntegralJetTower.zMap Local.subtype f l P) :
    (∑ t, ∑ k, AdjoinRoot.of _ (weight p huM t f k) *
      (∑ b, ∏ g, lift hf (p + loss M a u 0) (Z t k b g))) = 2^(loss M a u 0) * lift hf _ x := by
  let G := loss M a u 0
  have hscaled : (∑ t, ∑ k, AdjoinRoot.of _ (normalized huM t f k) * F t k) = 2^G * P := by
    apply IntegralJetTower.inject Local.subtype f l hf Subtype.val_injective
    simp only [map_sum, map_mul, map_pow, map_ofNat]
    have hmap (y : Integral f) : IntegralJetTower.zMap Local.subtype f l (AdjoinRoot.of _ y) =
        AdjoinRoot.of _ (incl f y) := by
      unfold IntegralJetTower.zMap MonicSpecialization.specialize; rw [AdjoinRoot.map_of]; rfl
    simp_rw [hmap, normalized_eq, map_mul, map_pow, map_ofNat, mul_assoc, ← mul_sum]
    rw [hexact]
  simp_rw [point_replacement hf huM _ _ _ _ (hlocal _ _)]
  have hfinite := congrArg (specialize f l (p+G)) hscaled
  simp only [map_sum, map_mul, map_pow, map_ofNat] at hfinite
  have hmap (y : Integral f) : specialize f l (p+G) (AdjoinRoot.of _ y) =
      AdjoinRoot.of _ (reduce f (p+G) y) := by
    unfold specialize IntegralJetTower.zMap MonicSpecialization.specialize; rw [AdjoinRoot.map_of]; rfl
  simp only [hmap] at hfinite
  exact hfinite.trans (parent_replacement hf P x hparent)

#print axioms point_replacement
#print axioms parent_replacement
#print axioms recombine
end
end OneStepGuard
