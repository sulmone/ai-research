module

public import Mathlib

@[expose] public section

/-!
# Non-Maximal Quadratic-Order `2`-Torsion Switch & Multi-Slot Coin-Parity Theorem

Formalizes the quadratic-order switch engine (`hexagon:2612.02791v1`, Lemma 3.1) and its
multi-slot `i.i.d.` coin-parity upgrade (eliminating the `1 / R_priv` active-slot mark loss):
1. In the (generally non-maximal) quadratic order `QuadOrder N = ℤ[√(-3N)]` with `N = u * v`
   and `IsCoprime u (3 * v)`, the two-generator ideal `U = Ideal.span {u + θ, -3v + θ}`
   satisfies `U^2 = Ideal.span {u - 3v + 2θ}` identically (`switchIdeal_sq_eq_span_alpha`),
   with `quadNorm (u * v) (u - 3v + 2θ) = (u + 3v)^2`.
2. The CRT switch ratio `(u + 3v) / (u - 3v)` flips relative sign `(-1 mod u, +1 mod v)`,
   and for any composite `N = u * v` (`1 < u, 1 < v`), unit `2 * Y mod N`, and congruence
   `X^2 ≡ Y^2 (mod N)`, at least one of `gcd(X - Y, N)` or `gcd(X' - Y, N)` under a relative
   CRT sign flip is a nontrivial divisor `1 < d < N` of `N` (`crt_switch_nontrivial_gcd`).
3. For **any** nonempty active subset `S ⊆ ι` of private slots (`S.Nonempty`), flipping
   independent fair switch coins `c : ι → ZMod 2` (`T_i ↦ T_i U^{c_i}`) hits each parity
   `target ∈ ZMod 2` on **exact** half of all `2^|ι|` coin assignments
   (`multi_slot_coin_parity_card`), yielding `≥ 2^(|ι| - 1)` factor-splitting coin vectors
   with **zero** `1 / |ι|` mark-guessing loss (`multi_slot_switch_at_least_half_split`).
-/

namespace NonMaximalSwitch

open scoped BigOperators

/-- The quadratic order `ℤ[√(-3N)]` represented via `Zsqrtd (-3 * N)`. -/
abbrev QuadOrder (N : ℤ) := Zsqrtd (-3 * N)

def theta (N : ℤ) : QuadOrder N := ⟨0, 1⟩

def ofInt (N k : ℤ) : QuadOrder N := ⟨k, 0⟩

def quadNorm (N : ℤ) (z : QuadOrder N) : ℤ :=
  z.re ^ 2 + 3 * N * z.im ^ 2

theorem quadNorm_mul (N : ℤ) (z w : QuadOrder N) :
    quadNorm N (z * w) = quadNorm N z * quadNorm N w := by
  unfold quadNorm
  simp
  ring

def g1 (u v : ℤ) : QuadOrder (u * v) := ⟨u, 1⟩

def g2 (u v : ℤ) : QuadOrder (u * v) := ⟨-3 * v, 1⟩

def alpha (u v : ℤ) : QuadOrder (u * v) := ⟨u - 3 * v, 2⟩

def switchIdeal (u v : ℤ) : Ideal (QuadOrder (u * v)) :=
  Ideal.span {g1 u v, g2 u v}

theorem quadNorm_alpha (u v : ℤ) :
    quadNorm (u * v) (alpha u v) = (u + 3 * v) ^ 2 := by
  unfold quadNorm alpha
  ring

theorem g1_mul_g1 (u v : ℤ) :
    g1 u v * g1 u v = ofInt (u * v) u * alpha u v := by
  ext <;> simp [g1, alpha, ofInt] <;> ring

theorem g2_mul_g2 (u v : ℤ) :
    g2 u v * g2 u v = ofInt (u * v) (-3 * v) * alpha u v := by
  ext <;> simp [g2, alpha, ofInt] <;> ring

theorem g1_mul_g2 (u v : ℤ) :
    g1 u v * g2 u v = theta (u * v) * alpha u v := by
  ext <;> simp [g1, g2, alpha, theta] <;> ring

/-- Ideal quotient `{ x | x * c ∈ K }` as an explicit `Ideal R`. -/
def colonElem {R : Type*} [CommRing R] (K : Ideal R) (c : R) : Ideal R where
  carrier := { x | x * c ∈ K }
  add_mem' ha hb := by
    change (_ + _) * c ∈ K
    rw [add_mul]
    exact K.add_mem ha hb
  zero_mem' := by
    change 0 * c ∈ K
    rw [zero_mul]
    exact K.zero_mem
  smul_mem' r x hx := by
    change (r • x) * c ∈ K
    rw [smul_eq_mul, mul_assoc]
    exact K.mul_mem_left r hx

/-- Exact principal-square identity `U^2 = (u - 3v + 2θ)` in the non-maximal order `ℤ[√(-3uv)]`
whenever `gcd(u, 3v) = 1`. -/
theorem switchIdeal_sq_eq_span_alpha (u v : ℤ) (hcop : IsCoprime u (3 * v)) :
    switchIdeal u v ^ 2 = Ideal.span {alpha u v} := by
  set K : Ideal (QuadOrder (u * v)) := Ideal.span {alpha u v}
  have halpha_mem : alpha u v ∈ K := Ideal.subset_span (Set.mem_singleton _)
  have hg11 : g1 u v * g1 u v ∈ K := by
    rw [g1_mul_g1]
    exact K.mul_mem_left _ halpha_mem
  have hg22 : g2 u v * g2 u v ∈ K := by
    rw [g2_mul_g2]
    exact K.mul_mem_left _ halpha_mem
  have hg12 : g1 u v * g2 u v ∈ K := by
    rw [g1_mul_g2]
    exact K.mul_mem_left _ halpha_mem
  have hle1 : switchIdeal u v ≤ colonElem K (g1 u v) := by
    unfold switchIdeal
    rw [Ideal.span_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz2
    · exact hg11
    · rcases Set.mem_singleton_iff.mp hz2 with rfl
      change g2 u v * g1 u v ∈ K
      rw [mul_comm (g2 u v) (g1 u v)]
      exact hg12
  have hle2 : switchIdeal u v ≤ colonElem K (g2 u v) := by
    unfold switchIdeal
    rw [Ideal.span_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz2
    · exact hg12
    · rcases Set.mem_singleton_iff.mp hz2 with rfl
      exact hg22
  apply le_antisymm
  · rw [sq, Ideal.mul_le]
    intro x hx y hy
    have hlex : switchIdeal u v ≤ colonElem K x := by
      unfold switchIdeal
      rw [Ideal.span_le]
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz2
      · change g1 u v * x ∈ K
        rw [mul_comm (g1 u v) x]
        exact hle1 hx
      · rcases Set.mem_singleton_iff.mp hz2 with rfl
        change g2 u v * x ∈ K
        rw [mul_comm (g2 u v) x]
        exact hle2 hx
    change x * y ∈ K
    rw [mul_comm x y]
    exact hlex hy
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    obtain ⟨r, s, hrs⟩ := hcop
    have hbez :
        ofInt (u * v) r * (g1 u v * g1 u v) + ofInt (u * v) (-s) * (g2 u v * g2 u v) =
          alpha u v := by
      rw [g1_mul_g1, g2_mul_g2]
      ext <;> simp [ofInt, alpha]
      · linear_combination ((u - 3 * v) : ℤ) * hrs
      · linear_combination (2 : ℤ) * hrs
    rw [← hbez, sq]
    have hg1_in : g1 u v ∈ switchIdeal u v :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hg2_in : g2 u v ∈ switchIdeal u v :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have ht1 : ofInt (u * v) r * (g1 u v * g1 u v) ∈ switchIdeal u v * switchIdeal u v := by
      rw [← mul_assoc (ofInt (u * v) r) (g1 u v) (g1 u v)]
      exact Ideal.mul_mem_mul ((switchIdeal u v).mul_mem_left _ hg1_in) hg1_in
    have ht2 : ofInt (u * v) (-s) * (g2 u v * g2 u v) ∈ switchIdeal u v * switchIdeal u v := by
      rw [← mul_assoc (ofInt (u * v) (-s)) (g2 u v) (g2 u v)]
      exact Ideal.mul_mem_mul ((switchIdeal u v).mul_mem_left _ hg2_in) hg2_in
    exact (switchIdeal u v * switchIdeal u v).add_mem ht1 ht2

/-- The numerator and constant-term denominator of the private root multiplier
`±(u + 3v) / (u - 3v)` satisfy `(u + 3v) ≡ -(u - 3v) (mod u)` and `(u + 3v) ≡ +(u - 3v) (mod v)`. -/
theorem switch_multiplier_mod_u_and_v (u v : ℤ) :
    u ∣ (u + 3 * v) + (u - 3 * v) ∧ v ∣ (u + 3 * v) - (u - 3 * v) := by
  constructor
  · refine ⟨2, ?_⟩; ring
  · refine ⟨6, ?_⟩; ring

lemma not_dvd_two_mul_of_coprime {d u v Y : ℤ}
    (hd1 : 1 < d) (hdN : d ∣ u * v) (hcop : IsCoprime (2 * Y) (u * v)) :
    ¬ (d ∣ 2 * Y) := by
  intro hd2Y
  obtain ⟨a, b, hab⟩ := hcop
  have hd_one : d ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right hd2Y a) (dvd_mul_of_dvd_right hdN b)
  have hle : d ≤ 1 := Int.le_of_dvd zero_lt_one hd_one
  omega

lemma nontrivial_gcd_of_not_pm {N Z Y : ℤ}
    (hN : 1 < N) (hsq : N ∣ Z ^ 2 - Y ^ 2)
    (hnot_minus : ¬ (N ∣ Z - Y)) (hnot_plus : ¬ (N ∣ Z + Y)) :
    1 < (Int.gcd (Z - Y) N : ℤ) ∧ (Int.gcd (Z - Y) N : ℤ) < N ∧
      (Int.gcd (Z - Y) N : ℤ) ∣ N := by
  let g : ℤ := (Int.gcd (Z - Y) N : ℤ)
  have hg_dvd_Z : g ∣ Z - Y := Int.gcd_dvd_left (Z - Y) N
  have hg_dvd_N : g ∣ N := Int.gcd_dvd_right (Z - Y) N
  have hg_nonneg : 0 ≤ g := Nat.cast_nonneg _
  have hg_ne_zero : g ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hg_dvd_N
    omega
  have hg_ne_one : g ≠ 1 := by
    intro h1
    have hnat : Int.gcd (Z - Y) N = 1 := Int.ofNat.inj h1
    have hcop : IsCoprime (Z - Y) N := Int.isCoprime_iff_gcd_eq_one.mpr hnat
    have hprod : N ∣ (Z - Y) * (Z + Y) := by
      have hrw : (Z - Y) * (Z + Y) = Z ^ 2 - Y ^ 2 := by ring
      rw [hrw]
      exact hsq
    exact hnot_plus (hcop.symm.dvd_of_dvd_mul_left hprod)
  have hg_le_N : g ≤ N := Int.le_of_dvd (by omega) hg_dvd_N
  have hg_ne_N : g ≠ N := by
    intro hN_eq
    rw [hN_eq] at hg_dvd_Z
    exact hnot_minus hg_dvd_Z
  exact ⟨by omega, by omega, hg_dvd_N⟩

/-- Deterministic CRT switch dichotomy: for any composite `N = u * v` (`1 < u, 1 < v`) with
`gcd(u, v) = 1`, unit `2 * Y` mod `N`, congruence `X^2 ≡ Y^2 (mod N)`, and switched root `X'`
flipping relative sign between `u` and `v`, at least one of `gcd(X - Y, N)` or `gcd(X' - Y, N)`
is a strict nontrivial divisor of `N`. -/
theorem crt_switch_nontrivial_gcd
    (u v X X' Y : ℤ)
    (hu : 1 < u) (hv : 1 < v) (huv : IsCoprime u v)
    (hcop2Y : IsCoprime (2 * Y) (u * v))
    (hsq : (u * v) ∣ X ^ 2 - Y ^ 2)
    (hflip : (u ∣ X' + X ∧ v ∣ X' - X) ∨ (u ∣ X' - X ∧ v ∣ X' + X)) :
    (1 < (Int.gcd (X - Y) (u * v) : ℤ) ∧ (Int.gcd (X - Y) (u * v) : ℤ) < u * v ∧
        (Int.gcd (X - Y) (u * v) : ℤ) ∣ u * v) ∨
      (1 < (Int.gcd (X' - Y) (u * v) : ℤ) ∧ (Int.gcd (X' - Y) (u * v) : ℤ) < u * v ∧
        (Int.gcd (X' - Y) (u * v) : ℤ) ∣ u * v) := by
  have hN : 1 < u * v := by nlinarith
  have hu_dvd_N : u ∣ u * v := dvd_mul_right u v
  have hv_dvd_N : v ∣ u * v := dvd_mul_left v u
  have hsq' : (u * v) ∣ X' ^ 2 - Y ^ 2 := by
    have hdiff : (u * v) ∣ X' ^ 2 - X ^ 2 := by
      apply huv.mul_dvd
      · rcases hflip with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact dvd_trans h1 ⟨X' - X, by ring⟩
        · exact dvd_trans h1 ⟨X' + X, by ring⟩
      · rcases hflip with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact dvd_trans h2 ⟨X' + X, by ring⟩
        · exact dvd_trans h2 ⟨X' - X, by ring⟩
    have hrw : X' ^ 2 - Y ^ 2 = (X' ^ 2 - X ^ 2) + (X ^ 2 - Y ^ 2) := by ring
    rw [hrw]
    exact dvd_add hdiff hsq
  by_cases hX : ¬ ((u * v) ∣ X - Y) ∧ ¬ ((u * v) ∣ X + Y)
  · exact Or.inl (nontrivial_gcd_of_not_pm hN hsq hX.1 hX.2)
  · right
    have hX_or : (u * v) ∣ X - Y ∨ (u * v) ∣ X + Y := by
      by_cases h1 : (u * v) ∣ X - Y
      · exact Or.inl h1
      · by_cases h2 : (u * v) ∣ X + Y
        · exact Or.inr h2
        · exact False.elim (hX ⟨h1, h2⟩)
    apply nontrivial_gcd_of_not_pm hN hsq'
    · intro hX'_minus
      rcases hflip with ⟨hu_flip, hv_flip⟩ | ⟨hu_flip, hv_flip⟩
      · rcases hX_or with hXm | hXp
        · have hu2Y : u ∣ 2 * Y := by
            have h1 : u ∣ X - Y := dvd_trans hu_dvd_N hXm
            have h2 : u ∣ X' - Y := dvd_trans hu_dvd_N hX'_minus
            have hrw : 2 * Y = (X' + X) - (X' - Y) - (X - Y) := by ring
            rw [hrw]
            exact dvd_sub (dvd_sub hu_flip h2) h1
          exact not_dvd_two_mul_of_coprime hu hu_dvd_N hcop2Y hu2Y
        · have hv2Y : v ∣ 2 * Y := by
            have h1 : v ∣ X + Y := dvd_trans hv_dvd_N hXp
            have h2 : v ∣ X' - Y := dvd_trans hv_dvd_N hX'_minus
            have hrw : 2 * Y = (X + Y) + (X' - X) - (X' - Y) := by ring
            rw [hrw]
            exact dvd_sub (dvd_add h1 hv_flip) h2
          exact not_dvd_two_mul_of_coprime hv hv_dvd_N hcop2Y hv2Y
      · rcases hX_or with hXm | hXp
        · have hv2Y : v ∣ 2 * Y := by
            have h1 : v ∣ X - Y := dvd_trans hv_dvd_N hXm
            have h2 : v ∣ X' - Y := dvd_trans hv_dvd_N hX'_minus
            have hrw : 2 * Y = (X' + X) - (X' - Y) - (X - Y) := by ring
            rw [hrw]
            exact dvd_sub (dvd_sub hv_flip h2) h1
          exact not_dvd_two_mul_of_coprime hv hv_dvd_N hcop2Y hv2Y
        · have hu2Y : u ∣ 2 * Y := by
            have h1 : u ∣ X + Y := dvd_trans hu_dvd_N hXp
            have h2 : u ∣ X' - Y := dvd_trans hu_dvd_N hX'_minus
            have hrw : 2 * Y = (X + Y) + (X' - X) - (X' - Y) := by ring
            rw [hrw]
            exact dvd_sub (dvd_add h1 hu_flip) h2
          exact not_dvd_two_mul_of_coprime hu hu_dvd_N hcop2Y hu2Y
    · intro hX'_plus
      rcases hflip with ⟨hu_flip, hv_flip⟩ | ⟨hu_flip, hv_flip⟩
      · rcases hX_or with hXm | hXp
        · have hv2Y : v ∣ 2 * Y := by
            have h1 : v ∣ X - Y := dvd_trans hv_dvd_N hXm
            have h2 : v ∣ X' + Y := dvd_trans hv_dvd_N hX'_plus
            have hrw : 2 * Y = (X' + Y) - (X' - X) - (X - Y) := by ring
            rw [hrw]
            exact dvd_sub (dvd_sub h2 hv_flip) h1
          exact not_dvd_two_mul_of_coprime hv hv_dvd_N hcop2Y hv2Y
        · have hu2Y : u ∣ 2 * Y := by
            have h1 : u ∣ X + Y := dvd_trans hu_dvd_N hXp
            have h2 : u ∣ X' + Y := dvd_trans hu_dvd_N hX'_plus
            have hrw : 2 * Y = (X' + Y) + (X + Y) - (X' + X) := by ring
            rw [hrw]
            exact dvd_sub (dvd_add h2 h1) hu_flip
          exact not_dvd_two_mul_of_coprime hu hu_dvd_N hcop2Y hu2Y
      · rcases hX_or with hXm | hXp
        · have hu2Y : u ∣ 2 * Y := by
            have h1 : u ∣ X - Y := dvd_trans hu_dvd_N hXm
            have h2 : u ∣ X' + Y := dvd_trans hu_dvd_N hX'_plus
            have hrw : 2 * Y = (X' + Y) - (X' - X) - (X - Y) := by ring
            rw [hrw]
            exact dvd_sub (dvd_sub h2 hu_flip) h1
          exact not_dvd_two_mul_of_coprime hu hu_dvd_N hcop2Y hu2Y
        · have hv2Y : v ∣ 2 * Y := by
            have h1 : v ∣ X + Y := dvd_trans hv_dvd_N hXp
            have h2 : v ∣ X' + Y := dvd_trans hv_dvd_N hX'_plus
            have hrw : 2 * Y = (X' + Y) + (X + Y) - (X' + X) := by ring
            rw [hrw]
            exact dvd_sub (dvd_add h2 h1) hv_flip
          exact not_dvd_two_mul_of_coprime hv hv_dvd_N hcop2Y hv2Y

/-- End-to-end non-maximal ratio instantiation of `crt_switch_nontrivial_gcd`: under the exact
coprimality `IsCoprime u (3 * v)` of `switchIdeal_sq_eq_span_alpha`, any switched root `X'`
satisfying `(u - 3v) X' ≡ ±(u + 3v) X (mod u * v)` automatically satisfies the CRT sign-flip
hypothesis `hflip`, hence at least one of `gcd(X - Y, u * v)` or `gcd(X' - Y, u * v)` is a
strict nontrivial divisor of `u * v`. -/
theorem crt_switch_ratio_nontrivial_gcd
    (u v X X' Y : ℤ)
    (hu : 1 < u) (hv : 1 < v) (huv : IsCoprime u v)
    (hcop3v : IsCoprime u (3 * v))
    (hcop2Y : IsCoprime (2 * Y) (u * v))
    (hsq : (u * v) ∣ X ^ 2 - Y ^ 2)
    (hratio :
      (u * v) ∣ (u - 3 * v) * X' - (u + 3 * v) * X ∨
        (u * v) ∣ (u - 3 * v) * X' + (u + 3 * v) * X) :
    (1 < (Int.gcd (X - Y) (u * v) : ℤ) ∧ (Int.gcd (X - Y) (u * v) : ℤ) < u * v ∧
        (Int.gcd (X - Y) (u * v) : ℤ) ∣ u * v) ∨
      (1 < (Int.gcd (X' - Y) (u * v) : ℤ) ∧ (Int.gcd (X' - Y) (u * v) : ℤ) < u * v ∧
        (Int.gcd (X' - Y) (u * v) : ℤ) ∣ u * v) := by
  obtain ⟨a, b, hab⟩ := hcop3v
  have hcop_u : IsCoprime u (u - 3 * v) :=
    ⟨a + b, -b, by linear_combination hab⟩
  have hcop_v : IsCoprime v (u - 3 * v) :=
    ⟨3 * a + 3 * b, a, by linear_combination hab⟩
  obtain ⟨hmult_u, hmult_v⟩ := switch_multiplier_mod_u_and_v u v
  have hu_dvd_N : u ∣ u * v := dvd_mul_right u v
  have hv_dvd_N : v ∣ u * v := dvd_mul_left v u
  have hflip : (u ∣ X' + X ∧ v ∣ X' - X) ∨ (u ∣ X' - X ∧ v ∣ X' + X) := by
    rcases hratio with hplus | hminus
    · left
      have hu_rel : u ∣ (u - 3 * v) * X' - (u + 3 * v) * X := dvd_trans hu_dvd_N hplus
      have hv_rel : v ∣ (u - 3 * v) * X' - (u + 3 * v) * X := dvd_trans hv_dvd_N hplus
      have hu_prod : u ∣ (u - 3 * v) * (X' + X) := by
        have hrw : (u - 3 * v) * (X' + X) =
            ((u - 3 * v) * X' - (u + 3 * v) * X) + ((u + 3 * v) + (u - 3 * v)) * X := by ring
        rw [hrw]
        exact dvd_add hu_rel (dvd_mul_of_dvd_left hmult_u X)
      have hv_prod : v ∣ (u - 3 * v) * (X' - X) := by
        have hrw : (u - 3 * v) * (X' - X) =
            ((u - 3 * v) * X' - (u + 3 * v) * X) + ((u + 3 * v) - (u - 3 * v)) * X := by ring
        rw [hrw]
        exact dvd_add hv_rel (dvd_mul_of_dvd_left hmult_v X)
      exact ⟨hcop_u.dvd_of_dvd_mul_left hu_prod, hcop_v.dvd_of_dvd_mul_left hv_prod⟩
    · right
      have hu_rel : u ∣ (u - 3 * v) * X' + (u + 3 * v) * X := dvd_trans hu_dvd_N hminus
      have hv_rel : v ∣ (u - 3 * v) * X' + (u + 3 * v) * X := dvd_trans hv_dvd_N hminus
      have hu_prod : u ∣ (u - 3 * v) * (X' - X) := by
        have hrw : (u - 3 * v) * (X' - X) =
            ((u - 3 * v) * X' + (u + 3 * v) * X) - ((u + 3 * v) + (u - 3 * v)) * X := by ring
        rw [hrw]
        exact dvd_sub hu_rel (dvd_mul_of_dvd_left hmult_u X)
      have hv_prod : v ∣ (u - 3 * v) * (X' + X) := by
        have hrw : (u - 3 * v) * (X' + X) =
            ((u - 3 * v) * X' + (u + 3 * v) * X) - ((u + 3 * v) - (u - 3 * v)) * X := by ring
        rw [hrw]
        exact dvd_sub hv_rel (dvd_mul_of_dvd_left hmult_v X)
      exact ⟨hcop_u.dvd_of_dvd_mul_left hu_prod, hcop_v.dvd_of_dvd_mul_left hv_prod⟩
  exact crt_switch_nontrivial_gcd u v X X' Y hu hv huv hcop2Y hsq hflip

lemma zmod2_add_one_ne (x : ZMod 2) : x + 1 ≠ x := by
  intro h
  have : (1 : ZMod 2) = 0 := by linear_combination h
  exact one_ne_zero this

lemma zmod2_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hlt : z.val < 2 := ZMod.val_lt z
  have hv : z.val = 0 ∨ z.val = 1 := by omega
  rcases hv with h0 | h1
  · left
    exact (ZMod.val_eq_zero z).mp h0
  · right
    rw [← ZMod.natCast_zmod_val z, h1]
    rfl

lemma zmod2_eq_or_eq_add_one (x t : ZMod 2) : x = t ∨ x = t + 1 := by
  rcases zmod2_zero_or_one (x - t) with h0 | h1
  · left
    linear_combination h0
  · right
    linear_combination h1

lemma zmod2_add_one_involutive (x : ZMod 2) : x + 1 + 1 = x := by
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
  calc
    x + 1 + 1 = x + ((2 : ℕ) : ZMod 2) := by norm_num; ring
    _ = x + 0 := by rw [h2]
    _ = x := add_zero x

/-- Exact `i.i.d.` multi-slot coin-parity theorem: for **any** nonempty subset `S : Finset ι`
of private slots and either parity `target : ZMod 2`, exactly half of all `2^|ι|` switch-coin
vectors `c : ι → ZMod 2` satisfy `∑ i ∈ S, c i = target`. -/
theorem multi_slot_coin_parity_card
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) (target : ZMod 2) :
    2 * (Finset.univ.filter (fun c : ι → ZMod 2 => (∑ i ∈ S, c i) = target)).card =
      2 ^ Fintype.card ι := by
  obtain ⟨i0, hi0⟩ := hS
  let flip : (ι → ZMod 2) → (ι → ZMod 2) :=
    fun c j => if j = i0 then c j + 1 else c j
  have hflip_inv : ∀ c : ι → ZMod 2, flip (flip c) = c := by
    intro c
    ext j
    dsimp [flip]
    split_ifs
    · exact zmod2_add_one_involutive (c j)
    · rfl
  have hflip_sum : ∀ c : ι → ZMod 2, (∑ i ∈ S, flip c i) = (∑ i ∈ S, c i) + 1 := by
    intro c
    have hrw : ∀ i ∈ S, flip c i = c i + (if i = i0 then (1 : ZMod 2) else 0) := by
      intro i _
      dsimp [flip]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hrw, Finset.sum_add_distrib, Finset.sum_ite_eq' S i0 (fun _ => (1 : ZMod 2))]
    simp [hi0]
  set A := Finset.univ.filter (fun c : ι → ZMod 2 => (∑ i ∈ S, c i) = target)
  set B := Finset.univ.filter (fun c : ι → ZMod 2 => ¬ ((∑ i ∈ S, c i) = target))
  have hbij : A.card = B.card := by
    refine Finset.card_bij (fun c _ => flip c) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hflip_sum, hc.2]
      exact zmod2_add_one_ne target
    · intro c1 _ c2 _ h12
      calc
        c1 = flip (flip c1) := (hflip_inv c1).symm
        _ = flip (flip c2) := by rw [h12]
        _ = c2 := hflip_inv c2
    · intro c hc
      rw [Finset.mem_filter] at hc
      refine ⟨flip c, ?_, hflip_inv c⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hflip_sum]
      rcases zmod2_eq_or_eq_add_one (∑ i ∈ S, c i) target with h0 | h1
      · exact False.elim (hc.2 h0)
      · rw [h1]
        exact zmod2_add_one_involutive target
  have htot : A.card + B.card = (Finset.univ : Finset (ι → ZMod 2)).card := by
    have := Finset.card_filter_add_card_filter_not
      (fun c : ι → ZMod 2 => (∑ i ∈ S, c i) = target) (s := Finset.univ)
    exact this
  have hcard_univ : (Finset.univ : Finset (ι → ZMod 2)).card = 2 ^ Fintype.card ι := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card 2]
  omega

/-- Combined multi-slot switch lower bound: given any invariant nonempty dependency `S ⊆ ι`
whose unswitched root `X` and odd-parity switched root `X'` satisfy the CRT sign-flip hypothesis,
**at least half** (`2 * count ≥ 2^|ι|`) of all `2^|ι|` switch-coin assignments `c : ι → ZMod 2`
yield a nontrivial factor `gcd(root(c) - Y, u * v)` of `N = u * v`. -/
theorem multi_slot_switch_at_least_half_split
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty)
    (u v X X' Y : ℤ)
    (hu : 1 < u) (hv : 1 < v) (huv : IsCoprime u v)
    (hcop2Y : IsCoprime (2 * Y) (u * v))
    (hsq : (u * v) ∣ X ^ 2 - Y ^ 2)
    (hflip : (u ∣ X' + X ∧ v ∣ X' - X) ∨ (u ∣ X' - X ∧ v ∣ X' + X)) :
    let root : (ι → ZMod 2) → ℤ := fun c => if (∑ i ∈ S, c i) = 0 then X else X'
    2 ^ Fintype.card ι ≤
      2 * (Finset.univ.filter (fun c : ι → ZMod 2 =>
        1 < (Int.gcd (root c - Y) (u * v) : ℤ) ∧
          (Int.gcd (root c - Y) (u * v) : ℤ) < u * v ∧
          (Int.gcd (root c - Y) (u * v) : ℤ) ∣ u * v)).card := by
  intro root
  rcases crt_switch_nontrivial_gcd u v X X' Y hu hv huv hcop2Y hsq hflip with hX | hX'
  · have hhalf := multi_slot_coin_parity_card S hS (0 : ZMod 2)
    have hsub :
        (Finset.univ.filter (fun c : ι → ZMod 2 => (∑ i ∈ S, c i) = 0)).card ≤
          (Finset.univ.filter (fun c : ι → ZMod 2 =>
            1 < (Int.gcd (root c - Y) (u * v) : ℤ) ∧
              (Int.gcd (root c - Y) (u * v) : ℤ) < u * v ∧
              (Int.gcd (root c - Y) (u * v) : ℤ) ∣ u * v)).card := by
      apply Finset.card_le_card
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hrc : root c = X := by simp [root, hc.2]
      rw [hrc]
      exact hX
    omega
  · have hhalf := multi_slot_coin_parity_card S hS (1 : ZMod 2)
    have hsub :
        (Finset.univ.filter (fun c : ι → ZMod 2 => (∑ i ∈ S, c i) = 1)).card ≤
          (Finset.univ.filter (fun c : ι → ZMod 2 =>
            1 < (Int.gcd (root c - Y) (u * v) : ℤ) ∧
              (Int.gcd (root c - Y) (u * v) : ℤ) < u * v ∧
              (Int.gcd (root c - Y) (u * v) : ℤ) ∣ u * v)).card := by
      apply Finset.card_le_card
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hne : (∑ i ∈ S, c i) ≠ 0 := by
        rw [hc.2]
        exact one_ne_zero
      have hrc : root c = X' := by simp [root, hne]
      rw [hrc]
      exact hX'
    omega

end NonMaximalSwitch

#print axioms NonMaximalSwitch.switchIdeal_sq_eq_span_alpha
#print axioms NonMaximalSwitch.crt_switch_nontrivial_gcd
#print axioms NonMaximalSwitch.crt_switch_ratio_nontrivial_gcd
#print axioms NonMaximalSwitch.multi_slot_coin_parity_card
#print axioms NonMaximalSwitch.multi_slot_switch_at_least_half_split
