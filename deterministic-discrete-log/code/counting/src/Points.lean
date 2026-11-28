import Bridge
import Mathlib.RingTheory.Polynomial.Resultant.Basic

namespace OneStepGuard
open Polynomial Finset DetDLP.AppendixD4 DetDLP.ResidualScalarOracle
open scoped Cslib.Circuits.Frontier.TensorNetwork WithZero
noncomputable section
abbrev Local := (Rat.padicValuation 2).integer
abbrev Integral (f : ℤ[X]) := AdjoinRoot (f.map (Int.castRingHom Local))
abbrev Rational (f : ℤ[X]) := AdjoinRoot (f.map (Int.castRingHom ℚ))

/-- Change the coefficient ring of the monic order. -/
def baseChange {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) (f : ℤ[X]) :
    AdjoinRoot (f.map (Int.castRingHom R)) →+* AdjoinRoot (f.map (Int.castRingHom S)) :=
  AdjoinRoot.map ρ _ _ (by rw [Polynomial.map_map, Subsingleton.elim (ρ.comp (Int.castRingHom R)) (Int.castRingHom S)])

def digitPoly (R : Type*) [CommRing R] (e k : ℕ) : R[X] :=
  ∑ i : Fin e, monomial i.val (if k.testBit i.val then 1 else 0)

theorem map_digitPoly {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) (e k : ℕ) :
    (digitPoly R e k).map ρ = digitPoly S e k := by
  simp [digitPoly, Polynomial.map_sum, apply_ite ρ]

private theorem digit_degree (R : Type*) [CommRing R] (e k : ℕ) :
    (digitPoly R e k).degree < e := by
  simp only [digitPoly, ← C_mul_X_pow_eq_monomial]
  exact degree_sum_fin_lt _

private theorem digit_inj {e k j : ℕ} (hk : k < 2^e) (hj : j < 2^e)
    (h : digitPoly (ZMod 2) e k = digitPoly (ZMod 2) e j) : k = j := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < e
  · let z : Fin e := ⟨i, hi⟩
    have hh := congrArg (fun P : (ZMod 2)[X] => P.coeff z.val) h
    simp only [digitPoly, finsetSum_coeff, coeff_monomial, Fin.val_eq_val, sum_ite_eq',
      mem_univ, if_true] at hh
    change (if k.testBit i then (1 : ZMod 2) else 0) = (if j.testBit i then 1 else 0) at hh
    cases hk' : k.testBit i <;> cases hj' : j.testBit i <;> simp_all
  · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (hk.trans_le hpow), Nat.testBit_lt_two_pow (hj.trans_le hpow)]

theorem local_unit {b : ℤ} (hb : (b : ZMod 2) ≠ 0) : IsUnit (b : Local) := by
  have hn : b ≠ 0 := by rintro rfl; simp at hb
  have hv := padicValInt.eq_zero_of_not_dvd (p := 2)
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mpr hb)
  refine isUnit_iff_exists_inv.mpr ⟨⟨(b : ℚ)⁻¹, ?_⟩, ?_⟩
  · change Rat.padicValuation 2 ((b : ℚ)⁻¹) ≤ 1
    rw [map_inv₀, Rat.padicValuation_intCast_of_ne_zero 2 hn, hv]
    simp
  · apply Subtype.ext
    exact mul_inv_cancel₀ (by exact_mod_cast hn)

def digitPoint (R : Type*) [CommRing R] (f : ℤ[X]) (k : ℕ) :
    AdjoinRoot (f.map (Int.castRingHom R)) := AdjoinRoot.mk _ (digitPoly R f.natDegree k)

theorem baseChange_point {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) (f : ℤ[X]) (k : ℕ) :
    baseChange ρ f (digitPoint R f k) = digitPoint S f k := by
  simp [baseChange, digitPoint, digitPoly, ← C_mul_X_pow_eq_monomial]
  apply sum_congr rfl
  intro i _
  split <;> simp_all

/-- The integer resultant is odd. Its Bezout identity supplies the inverse in the
2-local monic order, before any reduction to a finite precision. -/
theorem point_sub_unit {f : ℤ[X]} (hf : f.Monic) (hok : RingOK f) {k j : ℕ}
    (hk : k < 2^f.natDegree) (hj : j < 2^f.natDegree) (hne : k ≠ j) :
    IsUnit (digitPoint Local f k - digitPoint Local f j) := by
  let e := f.natDegree
  let g := digitPoly ℤ e k - digitPoly ℤ e j
  let μ := Int.castRingHom (ZMod 2)
  let f' := f.map μ
  let g' := g.map μ
  have hf' : f'.Monic := hf.map μ
  have he : f'.natDegree = e := hf.natDegree_map μ
  have hg : g.degree < e := lt_of_le_of_lt (degree_sub_le ..) (max_lt (digit_degree ..) (digit_degree ..))
  have hg' : g'.degree < e := (degree_map_le ..).trans_lt hg
  have hg'0 : g' ≠ 0 := by
    simp only [g', g, Polynomial.map_sub, map_digitPoly, sub_ne_zero]
    exact fun h => hne (digit_inj hk hj h)
  have hdeg : g'.natDegree < e := (natDegree_lt_iff_degree_lt hg'0).mpr hg'
  have hc : IsCoprime f' g' := (hok.2.1.isCoprime_or_dvd g').resolve_right
    (fun h => (Nat.not_le_of_lt hdeg) (he ▸ natDegree_le_of_dvd h hg'0))
  let b := resultant f g e e
  have hm : μ b = resultant f' g' e e := (resultant_map_map ..).symm
  have hr : IsUnit (resultant f' g' e e) := by
    nth_rw 2 [← Nat.add_sub_of_le hdeg.le]
    rw [resultant_add_right_deg _ _ _ _ _ le_rfl, ← he, coeff_natDegree, hf'.leadingCoeff,
      one_pow, one_mul]
    exact (isUnit_resultant_iff_isCoprime hf').mpr hc
  have hb : IsUnit (b : Local) := local_unit (by change μ b ≠ 0; rw [hm]; exact hr.ne_zero)
  obtain ⟨P, Q, _, _, hbez⟩ := exists_mul_add_mul_eq_C_resultant f g (m := e) (n := e)
    le_rfl ((natDegree_lt_iff_degree_lt (by
      intro hz; apply hg'0; simp [g', hz])).mpr hg).le (Or.inl (Nat.ne_of_gt hok.1))
  let μI := Int.castRingHom Local
  let m := (AdjoinRoot.mk (f.map μI)).comp (Polynomial.mapRingHom μI)
  have hmf : m f = 0 := AdjoinRoot.mk_self
  have hmg : m g = digitPoint Local f k - digitPoint Local f j := by
    simp [m, g, digitPoint, map_digitPoly, e, μI]
  have hb' := congrArg m hbez
  simp only [map_add, map_mul, hmf, zero_mul, zero_add, hmg] at hb'
  apply isUnit_of_mul_isUnit_left (y := m Q)
  rw [hb']
  simpa [m, AdjoinRoot.mk_C] using hb.map (AdjoinRoot.of (f.map μI))

end
end OneStepGuard
