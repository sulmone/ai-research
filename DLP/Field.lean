module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# DLP Module M1: finite-field representation

For a prime `p` and an irreducible polynomial `f : Polynomial (ZMod p)` of degree
`n = f.natDegree ≥ 1` we set up the field `F = AdjoinRoot f` (the model
`F = F_p[T]/(f)` of `bilinear.tex`), its cardinality `q = p ^ n`, the bit length
`b = ⌈log₂ q⌉`, the canonical discrete-log function `dlp`, and the canonical
coordinate lift of the paper (`lift` of `bilinear.tex` §1.1).
-/

open Finset Polynomial
open scoped BigOperators

namespace DLP

variable {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}

instance : NeZero p := NeZero.of_pos (Nat.Prime.pos Fact.out)

/-! ### The field `F = AdjoinRoot f` -/

section Setup

variable [hfi : Fact (Irreducible f)]

/-- `f ≠ 0` follows from irreducibility. -/
theorem f_ne_zero : f ≠ 0 := hfi.out.ne_zero

/-- `0 < f.natDegree`: an irreducible polynomial over a field has positive degree
(nonzero constants are units). -/
theorem natDegree_pos : 0 < f.natDegree := Irreducible.natDegree_pos hfi.out

/-- `F = AdjoinRoot f` is a field. -/
noncomputable instance : Field (AdjoinRoot f) := AdjoinRoot.instField

/-- `F = AdjoinRoot f` is finite. -/
noncomputable instance : Fintype (AdjoinRoot f) :=
  Fintype.ofEquiv (Fin f.natDegree → ZMod p)
    (AdjoinRoot.powerBasisAux f_ne_zero).equivFun.symm.toEquiv

/-- Cardinality `q = p ^ n`. -/
theorem card_eq : Fintype.card (AdjoinRoot f) = p ^ f.natDegree := by
  rw [← Fintype.card_congr (AdjoinRoot.powerBasisAux f_ne_zero).equivFun.symm.toEquiv,
    Fintype.card_pi]
  simp

/-- The characteristic of `F` is `p`, i.e. `(p : F) = 0`. -/
theorem char_eq : ((p : ℕ) : AdjoinRoot f) = 0 := by
  rw [← map_natCast (AdjoinRoot.mk f), ← Polynomial.C_eq_natCast, ZMod.natCast_self, C_0]
  exact map_zero (AdjoinRoot.mk f)

/-- `q > 1`. -/
theorem card_pos : 1 < Fintype.card (AdjoinRoot f) := by
  rw [card_eq]
  calc 2 ≤ p := Nat.Prime.two_le Fact.out
    _ ≤ p ^ f.natDegree := Nat.le_self_pow natDegree_pos.ne' _

/-- A natural number vanishes in `F` exactly when it is divisible by `p`. -/
theorem natCast_eq_zero_iff (n : ℕ) : (n : AdjoinRoot f) = 0 ↔ p ∣ n := by
  rw [← map_natCast (AdjoinRoot.mk f), AdjoinRoot.mk_eq_zero, ← Polynomial.C_eq_natCast]
  constructor
  · intro hdvd
    by_contra hnot
    have hne : (n : ZMod p) ≠ 0 := fun h0 => hnot (ZMod.natCast_eq_zero_iff n p |>.mp h0)
    have hC : (C ((n : ZMod p)) : Polynomial (ZMod p)) ≠ 0 := by
      intro h0
      apply hne
      have h1 : (C ((n : ZMod p)) : Polynomial (ZMod p)).coeff 0 = (n : ZMod p) :=
        Polynomial.coeff_C_zero
      rw [h0] at h1
      exact h1.symm
    have hd := Polynomial.natDegree_le_of_dvd hdvd hC
    rw [Polynomial.natDegree_C] at hd
    have hp : 0 < f.natDegree := natDegree_pos
    omega
  · intro h
    have h0 : (C ((n : ZMod p)) : Polynomial (ZMod p)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff n p |>.mpr h, C_0]
    rw [h0]
    exact dvd_zero f

/-- In `F` we have `q - 1 = -1`, since `q = p ^ n` and `(p : F) = 0`. -/
theorem card_sub_one_eq_neg_one :
    ((Fintype.card (AdjoinRoot f) - 1 : ℕ) : AdjoinRoot f) = -1 := by
  have h2 : 1 ≤ p ^ f.natDegree := le_of_lt card_pos |>.trans_eq card_eq
  rw [card_eq, Nat.cast_sub h2, Nat.cast_pow, char_eq, zero_pow (ne_of_gt natDegree_pos)]
  ring

end Setup

/-! ### `q`, `M` and the bit length -/

/-- `q = p ^ n`, the number of elements of `F = AdjoinRoot f` (`bilinear.tex` §1.1). -/
def qCard (p : ℕ) (f : Polynomial (ZMod p)) : ℕ := p ^ f.natDegree

/-- `M = q - 1`, the number of nonzero elements of `F`. -/
def ordBound (p : ℕ) (f : Polynomial (ZMod p)) : ℕ := qCard p f - 1

/-- Bit length `b = ⌈log₂ q⌉` (`bilinear.tex` §1.1). -/
def bitLength (p : ℕ) (f : Polynomial (ZMod p)) : ℕ := Nat.clog 2 (qCard p f)

section Constants

variable [hfi : Fact (Irreducible f)]

theorem qCard_eq : qCard p f = Fintype.card (AdjoinRoot f) := card_eq.symm

theorem ordBound_eq : ordBound p f = Fintype.card (AdjoinRoot f) - 1 := by
  rw [ordBound, qCard_eq]

/-- `p ∤ M`. -/
theorem prime_not_dvd_ordBound : ¬ p ∣ ordBound p f := by
  rw [ordBound, qCard]
  intro hdvd
  have h1 : p ^ f.natDegree ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self p natDegree_pos.ne')
  have h2 : p ^ f.natDegree - 1 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdvd
  have h4 : 1 ≤ p ^ f.natDegree := (le_of_lt card_pos).trans_eq card_eq
  have h3 : 1 ≡ 0 [MOD p] := by
    have h5 : p ^ f.natDegree = p ^ f.natDegree - 1 + 1 := by omega
    rw [h5] at h1
    exact (h2.add (Nat.ModEq.refl 1)).symm.trans h1
  exact Nat.Prime.not_dvd_one Fact.out (Nat.modEq_zero_iff_dvd.mp h3)

set_option linter.unusedSectionVars false in
/-- `q ≤ 2 ^ b`: the bit length bounds the field size. -/
theorem qCard_le_two_pow_bitLength : qCard p f ≤ 2 ^ bitLength p f := by
  rw [bitLength]
  exact Nat.le_pow_clog (by decide) (qCard p f)

/-- `b ≥ 1` (since `q ≥ 2`). -/
theorem bitLength_pos : 0 < bitLength p f := by
  have h1 : 1 < qCard p f := by rw [qCard_eq]; exact card_pos
  exact Nat.clog_pos (by decide) h1

end Constants

/-! ### The canonical discrete log -/

section Dlog

variable [hfi : Fact (Irreducible f)] {a h : AdjoinRoot f}

/-- The cyclic subgroup `<a>` generated by a nonzero `a`, as the submonoid of
its natural-number powers (inside the unit group it agrees with
`Subgroup.zpowers (Units.mk0 a ha)`, see `mem_cyclicSub_iff_zpowers`). -/
noncomputable def cyclicSub (a : AdjoinRoot f) : Submonoid (AdjoinRoot f) :=
  Submonoid.powers a

/-- Membership in `<a>` is exactly being a natural-number power of `a`. -/
theorem mem_cyclicSub_iff {a : AdjoinRoot f} (h : AdjoinRoot f) :
    h ∈ cyclicSub a ↔ ∃ x : ℕ, a ^ x = h :=
  Submonoid.mem_powers_iff h a

/-- Membership in `<a>` agrees with membership in the subgroup generated by the
unit `Units.mk0 a ha`. -/
theorem mem_cyclicSub_iff_zpowers {a h : AdjoinRoot f} (ha : a ≠ 0) (hh0 : h ≠ 0) :
    h ∈ cyclicSub a ↔ (Units.mk0 h hh0 : (AdjoinRoot f)ˣ) ∈
      Subgroup.zpowers (Units.mk0 a ha) := by
  rw [mem_cyclicSub_iff]
  constructor
  · rintro ⟨x, hx⟩
    have hu : ((Units.mk0 a ha) ^ (x : ℤ) : (AdjoinRoot f)ˣ) = Units.mk0 h hh0 := by
      rw [zpow_natCast, Units.ext_iff, Units.val_pow_eq_pow_val]
      simp [hx]
    rw [zpow_natCast] at hu
    have hmem : ((Units.mk0 a ha) ^ x : (AdjoinRoot f)ˣ) ∈
        Subgroup.zpowers (Units.mk0 a ha) := Subgroup.npow_mem_zpowers _ x
    rw [hu] at hmem
    exact hmem
  · intro hmem
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hfin : IsOfFinOrder (Units.mk0 a ha) := isOfFinOrder_of_finite _
    have hpow : (Units.mk0 h hh0 : (AdjoinRoot f)ˣ) ∈
        Submonoid.powers (Units.mk0 a ha) :=
      hfin.mem_powers_iff_mem_zpowers |>.mpr hmem
    obtain ⟨x, hx⟩ := Submonoid.mem_powers_iff _ _ |>.mp hpow
    refine ⟨x, ?_⟩
    have hu : (Units.mk0 a ha ^ x : (AdjoinRoot f)ˣ) = Units.mk0 h hh0 := hx
    rw [Units.ext_iff, Units.val_pow_eq_pow_val] at hu
    exact hu

/-- If `h ∈ <a>` there is a power `x < orderOf a` with `a ^ x = h`. -/
theorem exists_pow_eq_of_mem {a : AdjoinRoot f} (ha : a ≠ 0) (h : AdjoinRoot f)
    (hh : h ∈ cyclicSub a) :
    ∃ x : ℕ, a ^ x = h ∧ x < orderOf (Units.mk0 a ha) := by
  obtain ⟨x, hx⟩ := (mem_cyclicSub_iff h).mp hh
  have hfin : IsOfFinOrder (Units.mk0 a ha) := isOfFinOrder_of_finite _
  have hd : ((Units.mk0 a ha) ^ orderOf (Units.mk0 a ha) : (AdjoinRoot f)ˣ) = 1 :=
    pow_orderOf_eq_one _
  have hpowd : a ^ orderOf (Units.mk0 a ha) = 1 := by
    have hval := congrArg (fun u : (AdjoinRoot f)ˣ => (u : AdjoinRoot f)) hd
    rw [Units.val_pow_eq_pow_val, Units.val_one] at hval
    exact hval
  refine ⟨x % orderOf (Units.mk0 a ha), ?_, Nat.mod_lt _ hfin.orderOf_pos⟩
  have key : a ^ (x % orderOf (Units.mk0 a ha)) = a ^ x := by
    have e1 : a ^ (x % orderOf (Units.mk0 a ha)) *
        a ^ (orderOf (Units.mk0 a ha) * (x / orderOf (Units.mk0 a ha))) =
        a ^ (x % orderOf (Units.mk0 a ha) + orderOf (Units.mk0 a ha) *
          (x / orderOf (Units.mk0 a ha))) := (pow_add _ _ _).symm
    rw [Nat.mod_add_div x (orderOf (Units.mk0 a ha))] at e1
    have e2 : a ^ (orderOf (Units.mk0 a ha) * (x / orderOf (Units.mk0 a ha))) = 1 := by
      rw [pow_mul, hpowd, one_pow]
    rw [e2, mul_one] at e1
    exact e1
  exact key.trans hx

/-- Powers of `a` are injective below `orderOf a`. -/
theorem pow_inj_Iio_orderOf {a : AdjoinRoot f} (ha : a ≠ 0) {u v : ℕ}
    (hu : u < orderOf (Units.mk0 a ha)) (hv : v < orderOf (Units.mk0 a ha))
    (huv : a ^ u = a ^ v) : u = v := by
  have h1 : (Units.mk0 a ha ^ u : (AdjoinRoot f)ˣ) = Units.mk0 a ha ^ v := by
    ext
    simpa [Units.val_pow_eq_pow_val] using huv
  exact pow_injOn_Iio_orderOf (Set.mem_Iio.mpr hu) (Set.mem_Iio.mpr hv) h1

open scoped Classical in
/-- Canonical discrete log (`bilinear.tex` §1.1): `none` if `h ∉ ⟨a⟩`, otherwise
the least `x` with `a ^ x = h` (which is then `< orderOf a`). -/
noncomputable def dlp {a : AdjoinRoot f} (_ha : a ≠ 0) (h : AdjoinRoot f) : Option ℕ :=
  if hh : h ∈ cyclicSub a then some (Nat.find ((mem_cyclicSub_iff h).mp hh)) else none

/-- The canonical dlog returns `none` exactly off the cyclic subgroup. -/
theorem dlp_eq_none_iff {a : AdjoinRoot f} (ha : a ≠ 0) (h : AdjoinRoot f) :
    dlp ha h = none ↔ h ∉ cyclicSub a := by
  rw [dlp]
  by_cases hh : h ∈ cyclicSub a
  · rw [dite_eq_left hh]
    exact ⟨fun hn => absurd hn (Option.some_ne_none _), fun hn => absurd hh hn⟩
  · rw [dite_eq_right hh]
    exact ⟨fun _ => hh, fun _ => rfl⟩

/-- The canonical dlog on the subgroup: `some x` with `x` the least natural
satisfying `a ^ x = h`, and `x < orderOf a`. -/
theorem dlp_spec {a : AdjoinRoot f} (ha : a ≠ 0) (h : AdjoinRoot f)
    (hh : h ∈ cyclicSub a) :
    ∃ x : ℕ, dlp ha h = some x ∧ a ^ x = h ∧
      (∀ y : ℕ, a ^ y = h → x ≤ y) ∧ x < orderOf (Units.mk0 a ha) := by
  obtain ⟨x0, hx0, hlt0⟩ := exists_pow_eq_of_mem ha h hh
  have hex : ∃ y : ℕ, a ^ y = h := ⟨x0, hx0⟩
  have hmin : ∀ y : ℕ, a ^ y = h → Nat.find hex ≤ y := fun y hy => Nat.find_le hy
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, hmin, ?_⟩
  · rw [dlp, dite_eq_left hh]
  · exact (Nat.find_le hx0).trans_lt hlt0

/-- Least-log counting (first half of `bilinear.tex` Lemma `lem:member`): with
`d = orderOf a`, `d ∣ M` and least logarithm `x < d`, the solutions `i < M` of
`a ^ i = h` are exactly `x + k·d` with `k < M / d`. -/
theorem solution_coset {a h : AdjoinRoot f} (ha : a ≠ 0) {M x : ℕ}
    (hdM : orderOf (Units.mk0 a ha) ∣ M) (hxd : x < orderOf (Units.mk0 a ha))
    (hx : a ^ x = h) :
    {i ∈ Finset.range M | a ^ i = h} =
      Finset.image (fun k : ℕ => x + k * orderOf (Units.mk0 a ha))
        (Finset.range (M / orderOf (Units.mk0 a ha))) := by
  have hfin : IsOfFinOrder (Units.mk0 a ha) := isOfFinOrder_of_finite _
  have hd0 : 0 < orderOf (Units.mk0 a ha) := hfin.orderOf_pos
  obtain ⟨w, hw⟩ := hdM
  have hwd : M / orderOf (Units.mk0 a ha) = w := by
    rw [hw]
    exact Nat.mul_div_cancel_left _ hd0
  have hpowd : a ^ orderOf (Units.mk0 a ha) = 1 := by
    have h1 : (Units.mk0 a ha ^ orderOf (Units.mk0 a ha) : (AdjoinRoot f)ˣ) = 1 :=
      pow_orderOf_eq_one _
    have hval := congrArg (fun u : (AdjoinRoot f)ˣ => (u : AdjoinRoot f)) h1
    rw [Units.val_pow_eq_pow_val, Units.val_one] at hval
    exact hval
  have hpowmod : ∀ u : ℕ, a ^ (u % orderOf (Units.mk0 a ha)) = a ^ u := by
    intro u
    have hsum : u % orderOf (Units.mk0 a ha) + (u / orderOf (Units.mk0 a ha)) *
      orderOf (Units.mk0 a ha) = u := Nat.mod_add_div' u _
    calc a ^ (u % orderOf (Units.mk0 a ha))
        = a ^ (u % orderOf (Units.mk0 a ha)) *
            a ^ ((u / orderOf (Units.mk0 a ha)) * orderOf (Units.mk0 a ha)) := by
          rw [pow_mul', hpowd, one_pow, mul_one]
      _ = a ^ (u % orderOf (Units.mk0 a ha) + (u / orderOf (Units.mk0 a ha)) *
            orderOf (Units.mk0 a ha)) := (pow_add _ _ _).symm
      _ = a ^ u := by rw [hsum]
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hiM, hih⟩
    have himod : i % orderOf (Units.mk0 a ha) = x := by
      have h1 : a ^ (i % orderOf (Units.mk0 a ha)) = a ^ i := hpowmod i
      have h2 : a ^ (x % orderOf (Units.mk0 a ha)) = a ^ x := by
        rw [Nat.mod_eq_of_lt hxd]
      have h3 : a ^ (i % orderOf (Units.mk0 a ha)) =
          a ^ (x % orderOf (Units.mk0 a ha)) :=
        h1.trans (hih.trans (hx.symm.trans h2.symm))
      have h4 : x % orderOf (Units.mk0 a ha) = i % orderOf (Units.mk0 a ha) :=
        pow_inj_Iio_orderOf ha (Nat.mod_lt _ hd0) (Nat.mod_lt _ hd0) h3.symm
      rw [← h4, Nat.mod_eq_of_lt hxd]
    refine ⟨i / orderOf (Units.mk0 a ha), ?_, ?_⟩
    · rw [hwd]
      exact Nat.div_lt_of_lt_mul (by rw [← hw]; exact hiM)
    · have hsum : i = i % orderOf (Units.mk0 a ha) +
        (i / orderOf (Units.mk0 a ha)) * orderOf (Units.mk0 a ha) :=
        Nat.mod_add_div' i _ |>.symm
      omega
  · rintro ⟨k, hkM, rfl⟩
    rw [hwd] at hkM
    have hk' : k * orderOf (Units.mk0 a ha) + orderOf (Units.mk0 a ha) ≤
        w * orderOf (Units.mk0 a ha) := by
      have hk2 : (k + 1) * orderOf (Units.mk0 a ha) ≤ w * orderOf (Units.mk0 a ha) :=
        Nat.mul_le_mul_right _ (by omega)
      have hk3 : (k + 1) * orderOf (Units.mk0 a ha) =
        k * orderOf (Units.mk0 a ha) + orderOf (Units.mk0 a ha) := by ring
      omega
    refine ⟨?_, ?_⟩
    · have hxlt : x < orderOf (Units.mk0 a ha) := hxd
      have hM' : w * orderOf (Units.mk0 a ha) = M := by
        rw [Nat.mul_comm]; exact hw.symm
      omega
    · rw [pow_add]
      have e2 : a ^ (k * orderOf (Units.mk0 a ha)) = 1 := by
        rw [pow_mul', hpowd, one_pow]
      rw [e2, mul_one]
      exact hx

end Dlog

/-! ### Canonical coordinates and lifts (`bilinear.tex` §1.1) -/

section Lift

variable [hfi : Fact (Irreducible f)] (hmonic : f.Monic)

/-- The canonical lift `ṽ ∈ ZMod p[T]` of `v ∈ F`: the polynomial of degree `< n`
representing `v` (`bilinear.tex` §1.1). -/
noncomputable def liftPoly (v : AdjoinRoot f) : Polynomial (ZMod p) :=
  AdjoinRoot.modByMonicHom hmonic v

/-- The canonical coordinates of `v`: the coefficients of `ṽ`. -/
noncomputable def coords (v : AdjoinRoot f) : Fin f.natDegree → ZMod p :=
  fun i => (liftPoly hmonic v).coeff i

/-- The canonical lift `ṽ ∈ ℤ[T]`: coefficients are the least residues in
`[0, p - 1]` (`bilinear.tex` §1.1). -/
noncomputable def liftInt (v : AdjoinRoot f) : Polynomial ℤ :=
  ∑ i : Fin f.natDegree, monomial i ((coords hmonic v i).val)

/-- Coefficient of a sum of monomials indexed by `Fin n`. -/
theorem coeff_sum_monomial {R : Type*} [CommSemiring R] {n : ℕ} (j : ℕ) (c : Fin n → R) :
    (∑ i : Fin n, monomial i (c i)).coeff j = if h : j < n then c ⟨j, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro i _ hij
      simp only [Polynomial.coeff_monomial]
      rw [ite_eq_right (fun hcon => hij (Fin.ext hcon))]
    · intro hcon
      exact absurd (Finset.mem_univ _) hcon
  · rw [Finset.sum_eq_zero]
    intro i _
    simp only [Polynomial.coeff_monomial]
    rw [ite_eq_right (fun hcon => hj (by rw [← hcon]; exact i.isLt))]

omit hfi in
/-- The polynomial lift represents `v` in `F`. -/
theorem liftPoly_mk (v : AdjoinRoot f) : AdjoinRoot.mk f (liftPoly hmonic v) = v :=
  AdjoinRoot.mk_leftInverse hmonic v

/-- `ṽ` has degree `< n`. -/
theorem liftPoly_natDegree_lt (v : AdjoinRoot f) :
    (liftPoly hmonic v).natDegree < f.natDegree := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective v
  rw [liftPoly, AdjoinRoot.modByMonicHom_mk]
  have hd : degree (g %ₘ f) < degree f := degree_modByMonic_lt g hmonic
  by_cases h0 : g %ₘ f = 0
  · simp [h0, natDegree_pos]
  · have hd' : degree (g %ₘ f) < (f.natDegree : WithBot ℕ) := by
      rwa [Polynomial.degree_eq_natDegree hmonic.ne_zero] at hd
    exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hd'

omit hfi in
/-- A polynomial of degree `< n` is the sum of its monomials. -/
theorem eq_sum_monomial_of_natDegree_lt {r : Polynomial (ZMod p)}
    (hr : r.natDegree < f.natDegree) :
    r = ∑ i : Fin f.natDegree, monomial i (r.coeff i) := by
  ext j
  rw [coeff_sum_monomial]
  split_ifs with hj
  · rfl
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

omit hfi in
theorem coords_liftPoly (v : AdjoinRoot f) (i : Fin f.natDegree) :
    (liftPoly hmonic v).coeff i = coords hmonic v i := rfl

omit hfi in
/-- Coefficients of the integer lift are least residues in `[0, p - 1]`. -/
theorem liftInt_coeff_lt (v : AdjoinRoot f) (j : ℕ) :
    (liftInt hmonic v).coeff j < p := by
  rw [liftInt, coeff_sum_monomial j (fun i => ((coords hmonic v i).val : ℤ))]
  split_ifs with hj
  · exact Nat.cast_lt.mpr (ZMod.val_lt _)
  · have hp : 0 < p := Nat.Prime.pos Fact.out
    omega

/-- The integer lift reduces to the `ZMod p` lift. -/
theorem liftInt_map (v : AdjoinRoot f) :
    (liftInt hmonic v).map (Int.castRingHom (ZMod p)) = liftPoly hmonic v := by
  rw [liftInt, Polynomial.map_sum]
  have hrw : liftPoly hmonic v = ∑ i : Fin f.natDegree, monomial i (coords hmonic v i) :=
    eq_sum_monomial_of_natDegree_lt (liftPoly_natDegree_lt hmonic v)
  rw [hrw]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_monomial]
  congr 1
  simp

end Lift

end DLP
