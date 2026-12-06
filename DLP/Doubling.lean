module

public import Mathlib

@[expose] public section

/-!
# DLP Path B, Module M3: doubling recovery (`lem:double`, `prop:recover` of `bilinear.pdf`)

Deterministic doubling recovery of the discrete logarithm in a finite group,
parameterized over `[CommGroup G] [Fintype G] [DecidableEq G]`. Only a single element
`a : G` and its powers are used, so the module applies in particular to `Fˣ` of a
finite field `[Field F] [Fintype F]` with `IsCyclic Fˣ` (cyclicity is not needed for
the statements below; the counting oracle only sees `a` and `h`).

Main definitions:
* `DLP.dlpCount a h m` : exact interval count `c([0,m))` = number of `i < m` with
  `a ^ i = h` (the exact counting oracle of `prop:recover`).
* `DLP.Lseq M t` : doubling schedule `L_0 = 1`, `L_{t+1} = min M (2 L_t)`.
* `DLP.dbl` : doubling stage (queries `c(Lseq M t)`, `t = 0, 1, ...`, until the first
  nonzero count).
* `DLP.bisectQ` : bisection stage on `(lo, hi]` for the least `m` with `c(m) ≠ 0`.
* `DLP.recoverQ` / `DLP.recover` : full recovery algorithm, returning
  `(number of oracle queries, Option ℕ)` / `Option ℕ`.

Main results:
* `DLP.dlpCount_eq` : exact counting identity for a member `h = a ^ x`, `x < orderOf a`:
  `c([0,m)) = 0` if `m ≤ x`, else `(m-1-x)/orderOf a + 1`.
* `DLP.dlpCount_full`, `DLP.dlpCount_full_pos_iff` : `c([0,M)) = M / orderOf a` and the
  membership criterion `0 < c([0,M)) ↔ h ∈ ⟨a⟩` when `orderOf a ∣ M` (`lem:member`).
* `DLP.doubling_ineq` : the doubling inequality `x < L ≤ 2*P ≤ 2*x < x + d` (`lem:double`).
* `DLP.doubling_isolation` : `c([0,m)) = [m > x]` for every `0 ≤ m ≤ L` (`lem:double`).
* `DLP.recover_correct_member`, `DLP.recover_correct_nonmember` : exact correctness
  (`prop:recover`).
* `DLP.recoverQ_query_bound` : at most `2 * Nat.clog 2 M + 1` queries (`prop:recover`).
-/

namespace DLP

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The exact interval count oracle: `c([0,m))`, the number of exponents `i < m`
with `a ^ i = h`. -/
def dlpCount (a h : G) (m : ℕ) : ℕ := ((Finset.range m).filter (fun i => a ^ i = h)).card

/-- The doubling schedule: `L_0 = 1`, `L_{t+1} = min M (2 * L_t)`. -/
def Lseq (M : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => min M (2 * Lseq M t)

lemma Lseq_le (M : ℕ) (hM : 1 ≤ M) (t : ℕ) : Lseq M t ≤ M := by
  induction t with
  | zero => simp only [Lseq]; exact hM
  | succ t ih => simp only [Lseq]; exact min_le_left _ _

lemma Lseq_ge (M : ℕ) (hM : 1 ≤ M) (t : ℕ) : min M (2 ^ t) ≤ Lseq M t := by
  induction t with
  | zero =>
      have h1 : min M (2 ^ 0) = 1 := by
        rw [Nat.pow_zero]
        exact min_eq_right hM
      simp only [Lseq]
      rw [h1]
  | succ t ih =>
      have hp : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2t1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      simp only [Lseq]
      rcases le_total (2 ^ t) M with h2tM | hMt
      · rw [min_eq_right h2tM] at ih
        by_cases hM' : 2 ^ (t + 1) ≤ M
        · rw [min_eq_right hM', hp]
          refine le_min (by omega) ?_
          omega
        · push Not at hM'
          rw [min_eq_left (le_of_lt hM')]
          exact le_min (le_refl _) (by omega)
      · rw [min_eq_left hMt] at ih
        by_cases hM' : 2 ^ (t + 1) ≤ M
        · exfalso
          omega
        · push Not at hM'
          rw [min_eq_left (le_of_lt hM')]
          exact le_min (le_refl _) (by omega)

lemma Lseq_pos (M : ℕ) (hM : 1 ≤ M) (t : ℕ) : 0 < Lseq M t := by
  have h1 := Lseq_ge M hM t
  have h2 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  omega

/-! ### The counting identity -/

/-- For `h = a ^ x` with `x < orderOf a`, the exact count on `[0, m)` is `0` if `m ≤ x`
and `(m-1-x)/orderOf a + 1` otherwise. -/
theorem dlpCount_eq (a h : G) {x : ℕ} (hx : h = a ^ x) (hxd : x < orderOf a) (m : ℕ) :
    dlpCount a h m = if m ≤ x then 0 else (m - 1 - x) / orderOf a + 1 := by
  classical
  set d := orderOf a with hd_def
  have hd0 : 0 < d := orderOf_pos a
  have hiff : ∀ i : ℕ, a ^ i = h ↔ i % d = x := by
    intro i
    rw [hx, pow_eq_pow_iff_modEq]
    constructor
    · intro hmod
      have h1 : i % d = x % d := hmod
      rwa [Nat.mod_eq_of_lt hxd] at h1
    · intro h2
      exact h2.trans (Nat.mod_eq_of_lt hxd).symm
  set S := (Finset.range m).filter (fun i => a ^ i = h) with hS
  have hmem : ∀ i, i ∈ S ↔ i < m ∧ i % d = x := by
    intro i
    simp only [hS, Finset.mem_filter, Finset.mem_range, hiff]
  rw [dlpCount, ← hS]
  by_cases hm : m ≤ x
  · have hSempty : S = ∅ := by
      refine Finset.ext fun i => ?_
      constructor
      · intro hiS
        obtain ⟨him, himod⟩ := (hmem i).1 hiS
        have hid : i < d := by omega
        rw [Nat.mod_eq_of_lt hid] at himod
        exact absurd himod (by omega)
      · intro hcon
        exact absurd hcon (Finset.notMem_empty i)
    rw [hSempty, Finset.card_empty, ite_eq_left hm]
  · have hxm : x < m := by omega
    set N := (m - 1 - x) / d + 1 with hN
    have hcard : S.card = (Finset.range N).card := by
      refine Finset.card_bij' (fun i (_ : i ∈ S) => (i - x) / d)
        (fun k (_ : k ∈ Finset.range N) => x + k * d) ?_ ?_ ?_ ?_
      · -- mapsTo: `(i - x) / d < N`
        intro i hiS
        obtain ⟨him, hix⟩ := Finset.mem_filter.1 hiS
        rw [Finset.mem_range] at him
        rw [hiff] at hix
        have hge : x ≤ i := by
          by_contra hlt
          push Not at hlt
          have hid : i < d := by omega
          rw [Nat.mod_eq_of_lt hid] at hix
          omega
        have hle : (i - x) / d ≤ (m - 1 - x) / d := Nat.div_le_div_right (by omega)
        exact Finset.mem_range.2 (by omega)
      · -- mapsTo: `x + k * d ∈ S`
        intro k hk
        have hkN : k < N := Finset.mem_range.1 hk
        have hk2 : k ≤ (m - 1 - x) / d := by omega
        have hkd : k * d ≤ m - 1 - x := by
          calc k * d ≤ (m - 1 - x) / d * d := Nat.mul_le_mul_right d hk2
            _ ≤ m - 1 - x := Nat.div_mul_le_self (m - 1 - x) d
        have him : x + k * d < m := by omega
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 him, ?_⟩
        rw [hiff, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxd]
      · -- left inverse
        intro i hiS
        obtain ⟨him, hix⟩ := Finset.mem_filter.1 hiS
        rw [Finset.mem_range] at him
        rw [hiff] at hix
        have hge : x ≤ i := by
          by_contra hlt
          have hid : i < d := by omega
          rw [Nat.mod_eq_of_lt hid] at hix
          omega
        have h1 : d * (i / d) + i % d = i := Nat.div_add_mod i d
        have h2 : d * (i / d) = i - x := Nat.eq_sub_of_add_eq (by rw [hix] at h1; exact h1)
        have hdvd : d ∣ i - x := ⟨i / d, h2.symm⟩
        have hmul : d * ((i - x) / d) = i - x := Nat.mul_div_cancel' hdvd
        have hfi : (i - x) / d * d = i - x := by rw [Nat.mul_comm]; exact hmul
        omega
      · -- right inverse
        intro k hk
        have h1 : (x + k * d) - x = k * d := by omega
        rw [h1, Nat.mul_comm k d, Nat.mul_div_cancel_left k hd0]
    rw [hcard, Finset.card_range, hN, ite_eq_right hm]

/-- `c([0,m)) = 0 ↔ m ≤ x` for a member `h = a^x`, `x < orderOf a`. -/
theorem dlpCount_zero_iff (a h : G) {x : ℕ} (hx : h = a ^ x) (hxd : x < orderOf a) (m : ℕ) :
    dlpCount a h m = 0 ↔ m ≤ x := by
  by_cases hm : m ≤ x
  · constructor
    · intro _; exact hm
    · intro hle
      rw [dlpCount_eq a h hx hxd m, ite_eq_left hle]
  · constructor
    · intro hc
      rw [dlpCount_eq a h hx hxd m, ite_eq_right hm] at hc
      have hpos0 : 0 ≤ (m - 1 - x) / orderOf a := Nat.zero_le _
      omega
    · exact fun hcon => absurd hcon hm

/-- `0 < c([0,m)) ↔ x < m` for a member. -/
theorem dlpCount_pos_iff (a h : G) {x : ℕ} (hx : h = a ^ x) (hxd : x < orderOf a) (m : ℕ) :
    0 < dlpCount a h m ↔ x < m := by
  by_cases hm : m ≤ x
  · refine ⟨fun hc => ?_, fun hcon => absurd hcon (Nat.not_lt.2 hm)⟩
    have h0 : dlpCount a h m = 0 := (dlpCount_zero_iff a h hx hxd m).2 hm
    omega
  · refine ⟨fun hc => ?_, fun hlt => ?_⟩
    · by_contra hcon
      exact absurd ((dlpCount_zero_iff a h hx hxd m).2 (Nat.not_lt.1 hcon))
        (Nat.ne_of_gt hc)
    · rw [dlpCount_eq a h hx hxd m, ite_eq_right hm]
      have hpos0 : 0 ≤ (m - 1 - x) / orderOf a := Nat.zero_le _
      omega

omit [Fintype G] in
/-- The interval count is monotone in the interval length. -/
theorem dlpCount_mono (a h : G) {m n : ℕ} (hmn : m ≤ n) :
    dlpCount a h m ≤ dlpCount a h n := by
  refine Finset.card_le_card ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨Nat.lt_of_lt_of_le hi.1 hmn, hi.2⟩

/-- `lem:member` count identity: for a member `h = a^x`, `x < orderOf a`, with
`orderOf a ∣ M`, the full count is `c([0,M)) = M / orderOf a`. -/
theorem dlpCount_full (a h : G) {x : ℕ} (hx : h = a ^ x) (hxd : x < orderOf a) {M : ℕ}
    (hM : 0 < M) (hdM : orderOf a ∣ M) : dlpCount a h M = M / orderOf a := by
  have hd0 : 0 < orderOf a := orderOf_pos a
  have hdleM : orderOf a ≤ M := Nat.le_of_dvd hM hdM
  obtain ⟨q, hq⟩ := hdM
  have hMq : M / orderOf a = q := by rw [hq]; exact Nat.mul_div_cancel_left q hd0
  have hq1 : 1 ≤ q := by rw [← hMq]; exact Nat.div_pos hdleM hd0
  have hdq : orderOf a ≤ orderOf a * q := Nat.le_mul_of_pos_right _ (by omega : 0 < q)
  have hxM : x < M := by omega
  have h1 : dlpCount a h M = (M - 1 - x) / orderOf a + 1 := by
    rw [dlpCount_eq a h hx hxd M, ite_eq_right (by omega : ¬ M ≤ x)]
  rw [h1]
  have hkey : M - 1 - x = (orderOf a - 1 - x) + orderOf a * (q - 1) := by
    have e1 : orderOf a * (q - 1) = orderOf a * q - orderOf a := by
      rw [Nat.mul_sub, Nat.mul_one]
    rw [e1, hq]
    omega
  have hdiv : (M - 1 - x) / orderOf a = q - 1 := by
    rw [hkey, Nat.add_mul_div_left _ _ hd0,
      Nat.div_eq_of_lt (by omega : orderOf a - 1 - x < orderOf a)]
    simp
  rw [hdiv, hMq]
  omega

/-- Membership criterion (`lem:member`): `h ∈ ⟨a⟩ ↔ c([0,M)) ≠ 0`, when
`orderOf a ∣ M` and `M > 0` (then `c([0,M)) = M / orderOf a > 0` for a member). -/
theorem dlpCount_full_pos_iff (a h : G) {M : ℕ} (hM : 0 < M) (hdM : orderOf a ∣ M) :
    0 < dlpCount a h M ↔ h ∈ Submonoid.powers a := by
  have hd0 : 0 < orderOf a := orderOf_pos a
  have hdleM : orderOf a ≤ M := Nat.le_of_dvd hM hdM
  constructor
  · intro hc
    have hne : ((Finset.range M).filter (fun i => a ^ i = h)).Nonempty :=
      Finset.card_pos.1 hc
    obtain ⟨i, hi⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact (Submonoid.mem_powers_iff h a).2 ⟨i, hi.2⟩
  · rintro ⟨x, hx⟩
    have hx' : a ^ x = h := hx
    have hx'd : x % orderOf a < orderOf a := Nat.mod_lt _ hd0
    have hmem' : h = a ^ (x % orderOf a) := by
      rw [← hx', (pow_mod_orderOf a x)]
    have hcount : dlpCount a h M = M / orderOf a := dlpCount_full a h hmem' hx'd hM hdM
    rw [hcount]
    exact Nat.div_pos hdleM hd0

/-! ### The doubling isolation lemma (`lem:double`) -/

omit [Fintype G] [DecidableEq G] in
/-- The doubling inequality of `lem:double`: with `P = L_{t-1}` and `L = L_t`, where `t`
is the least index with `L_t > x`, for `x > 0` we have
`x < L ≤ 2*P ≤ 2*x < x + orderOf a`. -/
theorem doubling_ineq (a h : G) {x M t : ℕ} (_hx : h = a ^ x) (hxd : x < orderOf a)
    (_hM : 1 ≤ M) (hx0 : 0 < x) (hEx : ∃ s, x < Lseq M s) (ht : t = Nat.find hEx) :
    x < Lseq M t ∧ Lseq M t ≤ 2 * Lseq M (t - 1) ∧
      2 * Lseq M (t - 1) ≤ 2 * x ∧ 2 * x < x + orderOf a := by
  have hspec : x < Lseq M t := by rw [ht]; exact Nat.find_spec hEx
  have hmin : ∀ s, s < t → Lseq M s ≤ x := by
    intro s hs
    have h2 : s < Nat.find hEx := by rw [ht] at hs; exact hs
    have := Nat.find_min hEx h2
    omega
  have ht1 : 1 ≤ t := by
    by_contra ht1
    push Not at ht1
    have ht0 : t = 0 := by omega
    rw [ht0] at hspec
    simp only [Lseq] at hspec
    omega
  have hP : Lseq M (t - 1) ≤ x := hmin _ (show t - 1 < t by omega)
  have hL : Lseq M t = min M (2 * Lseq M (t - 1)) := by
    have hfe : (t - 1) + 1 = t := by omega
    rw [← hfe, Lseq, Nat.add_sub_cancel]
  refine ⟨hspec, ?_, Nat.mul_le_mul_left 2 hP, ?_⟩
  · rw [hL]
    exact min_le_right _ _
  · omega

/-- `lem:double` (doubling isolation): there is a `t` such that every earlier prefix
count is zero, `x < Lseq M t`, and `c([0,m)) = [m > x]` for every `m ≤ Lseq M t`. -/
theorem doubling_isolation (a h : G) {x : ℕ} (hx : h = a ^ x) (hxd : x < orderOf a)
    (M : ℕ) (hM : 1 ≤ M) (hdM : orderOf a ≤ M) :
    ∃ t, (∀ s, s < t → dlpCount a h (Lseq M s) = 0) ∧ x < Lseq M t ∧
      (∀ m, m ≤ Lseq M t → dlpCount a h m = if x < m then 1 else 0) := by
  have hxM : x < M := by omega
  have hEx : ∃ s, x < Lseq M s := ⟨x + 1, by
    have h2 : min M (2 ^ (x + 1)) ≤ Lseq M (x + 1) := Lseq_ge M hM _
    have h3 : x + 1 < 2 ^ (x + 1) := Nat.lt_pow_self (by norm_num : 1 < 2)
    omega⟩
  refine ⟨Nat.find hEx, ?_, Nat.find_spec hEx, ?_⟩
  · intro s hs
    have hle : Lseq M s ≤ x := by
      have := Nat.find_min hEx hs
      omega
    exact (dlpCount_zero_iff a h hx hxd _).2 hle
  · intro m hmL
    by_cases hmx : m ≤ x
    · rw [ite_eq_right (by omega : ¬ x < m)]
      exact (dlpCount_zero_iff a h hx hxd m).2 hmx
    · push Not at hmx
      rw [ite_eq_left hmx]
      have h1 : dlpCount a h m = (m - 1 - x) / orderOf a + 1 := by
        rw [dlpCount_eq a h hx hxd m]
        simp [hmx]
      have hlt : m - 1 - x < orderOf a := by
        by_cases hx0 : x = 0
        · subst hx0
          have ht0 : Nat.find hEx = 0 := by
            have h2 : Nat.find hEx ≤ 0 := Nat.find_le (by simp [Lseq])
            omega
          have hL1 : Lseq M (Nat.find hEx) = 1 := by rw [ht0]; rfl
          omega
        · have ht1 : 1 ≤ Nat.find hEx := by
            by_contra ht
            push Not at ht
            have ht0 : Nat.find hEx = 0 := by omega
            have hx1 : x < Lseq M 0 := by
              have h2 : x < Lseq M (Nat.find hEx) := Nat.find_spec hEx
              rw [ht0] at h2
              exact h2
            simp only [Lseq] at hx1
            omega
          have hP : Lseq M (Nat.find hEx - 1) ≤ x := by
            have := Nat.find_min hEx (show Nat.find hEx - 1 < Nat.find hEx by omega)
            omega
          have hL2 : Lseq M (Nat.find hEx) ≤ 2 * Lseq M (Nat.find hEx - 1) := by
            have hfe : Nat.find hEx = (Nat.find hEx - 1) + 1 := by omega
            rw [hfe, Lseq]
            exact min_le_right _ _
          omega
      simp only [h1, Nat.div_eq_of_lt hlt]

/-! ### The doubling stage -/

/-- The doubling stage with fuel: queries `c` at `Lseq M t, Lseq M (t+1), ...` and
returns `(number of queries, first interval length with nonzero count)`. -/
def dbl (c : ℕ → ℕ) (M : ℕ) : ℕ → ℕ → ℕ × Option ℕ
  | 0, _ => (0, none)
  | fuel + 1, t =>
      if c (Lseq M t) ≠ 0 then (1, some (Lseq M t))
      else
        let r := dbl c M fuel (t + 1)
        (r.1 + 1, r.2)

theorem dbl_queries (c : ℕ → ℕ) (M : ℕ) : ∀ (fuel t : ℕ), (dbl c M fuel t).1 ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro t; simp [dbl]
  | succ fuel ih =>
      intro t
      simp only [dbl]
      split
      · omega
      · have h := ih (t + 1)
        omega

/-- If all counts on the queried range vanish, the doubling stage returns `none`
after exactly `fuel` queries. -/
theorem dbl_none (c : ℕ → ℕ) (M : ℕ) : ∀ (fuel t : ℕ),
    (∀ s, t ≤ s → s ≤ t + fuel → c (Lseq M s) = 0) →
    dbl c M fuel t = (fuel, none) := by
  intro fuel
  induction fuel with
  | zero => intro t _; simp [dbl]
  | succ fuel ih =>
      intro t hz
      simp only [dbl]
      simp only [hz t (le_refl _) (by omega), Ne, not_true_eq_false, ite_false]
      rw [ih (t + 1) (fun s hs1 hs2 => hz s (by omega) (by omega))]

/-- If `t₀` is the first index in `[t, t₀)` with a nonzero count, the doubling stage
returns it after `t₀ - t + 1` queries. -/
theorem dbl_some (c : ℕ → ℕ) (M : ℕ) : ∀ (fuel t t0 : ℕ),
    t ≤ t0 → t0 < t + fuel →
    (∀ s, t ≤ s → s < t0 → c (Lseq M s) = 0) →
    c (Lseq M t0) ≠ 0 →
    dbl c M fuel t = (t0 - t + 1, some (Lseq M t0)) := by
  intro fuel
  induction fuel with
  | zero =>
      intro t t0 ht1 ht2 _ _
      exact absurd ht2 (by omega)
  | succ fuel ih =>
      intro t t0 ht1 ht2 hz hc0
      by_cases ht0t : t = t0
      · subst ht0t
        simp [dbl, hc0]
      · have htc : c (Lseq M t) = 0 := hz t (le_refl _) (by omega)
        simp only [dbl, htc, Ne, not_true_eq_false, ite_false]
        rw [ih (t + 1) t0 (by omega) (by omega)
          (fun s hs1 hs2 => hz s (by omega) (by omega)) hc0]
        congr 1
        omega

/-! ### The bisection stage -/

/-- The bisection stage with fuel: on `(lo, hi]` with `c lo = 0`, `0 < c hi`, finds the
least `m ∈ (lo, hi]` with `c m ≠ 0`. -/
def bisectQ (c : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ × Option ℕ
  | 0, lo, hi => if hi = lo + 1 then (0, some hi) else (0, none)
  | fuel + 1, lo, hi =>
      if hi = lo + 1 then (0, some hi)
      else
        let mid := (lo + hi) / 2
        if c mid ≠ 0 then
          let r := bisectQ c fuel lo mid
          (r.1 + 1, r.2)
        else
          let r := bisectQ c fuel mid hi
          (r.1 + 1, r.2)

theorem bisectQ_queries (c : ℕ → ℕ) : ∀ (fuel lo hi : ℕ), (bisectQ c fuel lo hi).1 ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro lo hi; simp only [bisectQ]; split <;> simp
  | succ fuel ih =>
      intro lo hi
      simp only [bisectQ]
      split
      · simp
      · split
        · have h := ih lo ((lo + hi) / 2)
          simpa using h
        · have h := ih ((lo + hi) / 2) hi
          simpa using h

/-- Specification of the bisection stage. -/
theorem bisectQ_spec (c : ℕ → ℕ) (hmono : ∀ m n : ℕ, m ≤ n → c m ≤ c n) :
    ∀ (fuel lo hi : ℕ), lo < hi → hi - lo ≤ 2 ^ fuel → c lo = 0 → 0 < c hi →
    ∃ q m0, bisectQ c fuel lo hi = (q, some m0) ∧ q ≤ fuel ∧ c m0 ≠ 0 ∧
      lo < m0 ∧ m0 ≤ hi ∧ (∀ m, lo < m → m < m0 → c m = 0) := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi hlt _ hlo hhi
      have heq : hi = lo + 1 := by omega
      refine ⟨0, hi, ?_, by omega, Nat.ne_of_gt hhi, hlt, le_refl _, ?_⟩
      · simp [bisectQ, heq]
      · intro m hm1 _
        omega
  | succ fuel ih =>
      intro lo hi hlt hlen hlo hhi
      by_cases heq : hi = lo + 1
      · subst heq
        refine ⟨0, lo + 1, ?_, by omega, Nat.ne_of_gt hhi, hlt, le_refl _, ?_⟩
        · simp [bisectQ]
        · intro m hm1 _
          omega
      · have hge : lo + 2 ≤ hi := by omega
        by_cases hcm : c ((lo + hi) / 2) = 0
        · -- recurse right on `(mid, hi]`
          have hmidlo : lo < (lo + hi) / 2 := by omega
          have hmidhi : (lo + hi) / 2 < hi := by omega
          have hlen' : hi - (lo + hi) / 2 ≤ 2 ^ fuel := by
            have hn : hi - lo ≤ 2 * 2 ^ fuel := by omega
            omega
          obtain ⟨q, m0, hbeq, hq, hcm0, hm1, hm2, hleast⟩ :=
            ih ((lo + hi) / 2) hi hmidhi hlen' hcm hhi
          refine ⟨q + 1, m0, ?_, by omega, hcm0, by omega, hm2, ?_⟩
          · simp only [bisectQ, ite_eq_right heq, ite_eq_right (not_not_intro hcm), hbeq]
          · intro m hm1' hm2'
            by_cases hml : m ≤ (lo + hi) / 2
            · have hle : c m ≤ c ((lo + hi) / 2) := hmono m _ hml
              omega
            · push Not at hml
              exact hleast m hml hm2'
        · -- recurse left on `(lo, mid]`
          push Not at hcm
          have hmidlo : lo < (lo + hi) / 2 := by omega
          have hmidhi : (lo + hi) / 2 < hi := by omega
          have hlen' : (lo + hi) / 2 - lo ≤ 2 ^ fuel := by
            have hn : hi - lo ≤ 2 * 2 ^ fuel := by omega
            omega
          obtain ⟨q, m0, hbeq, hq, hcm0, hm1, hm2, hleast⟩ :=
            ih lo ((lo + hi) / 2) hmidlo hlen' hlo
              (by omega : 0 < c ((lo + hi) / 2))
          refine ⟨q + 1, m0, ?_, by omega, hcm0, hm1, by omega, ?_⟩
          · simp only [bisectQ, ite_eq_right heq, ite_eq_left hcm, hbeq]
          · intro m hm1' hm2'
            by_cases hml : m ≤ (lo + hi) / 2
            · exact hleast m hm1' hm2'
            · push Not at hml
              omega

/-! ### The full recovery algorithm (`prop:recover`) -/

/-- Bisection dispatch: on `none` do nothing, on `some L` bisect on `(0, L]`. -/
def recoverAux (c : ℕ → ℕ) (M : ℕ) (o : Option ℕ) : ℕ × Option ℕ :=
  match o with
  | none => (0, none)
  | some L => bisectQ c (Nat.clog 2 M) 0 L

/-- The full recovery algorithm: doubling stage followed by bisection, returning
`(total number of interval-count queries, recovered logarithm)`. -/
def recoverQ (c : ℕ → ℕ) (M : ℕ) : ℕ × Option ℕ :=
  let r := dbl c M (Nat.clog 2 M + 1) 0
  (r.1 + (recoverAux c M r.2).1, (recoverAux c M r.2).2.map (fun m => m - 1))

/-- The recovery algorithm as a plain `Option ℕ`. -/
def recover (c : ℕ → ℕ) (M : ℕ) : Option ℕ := (recoverQ c M).2

lemma recoverQ_eq (c : ℕ → ℕ) (M : ℕ) (q : ℕ) (o : Option ℕ)
    (h : dbl c M (Nat.clog 2 M + 1) 0 = (q, o)) :
    recoverQ c M =
      (q + (recoverAux c M o).1, (recoverAux c M o).2.map (fun m => m - 1)) := by
  simp only [recoverQ, h]

/-- Query bound (`prop:recover`): at most `2 * Nat.clog 2 M + 1` interval-count queries. -/
theorem recoverQ_query_bound (c : ℕ → ℕ) (M : ℕ) (_hM : 1 ≤ M) :
    (recoverQ c M).1 ≤ 2 * Nat.clog 2 M + 1 := by
  obtain ⟨q, o, hdbl⟩ : ∃ q o, dbl c M (Nat.clog 2 M + 1) 0 = (q, o) := ⟨_, _, rfl⟩
  have h1 : (dbl c M (Nat.clog 2 M + 1) 0).1 ≤ Nat.clog 2 M + 1 := dbl_queries c M _ _
  have hq1 : q ≤ Nat.clog 2 M + 1 := by rw [hdbl] at h1; exact h1
  have h2 : ∀ o : Option ℕ, (recoverAux c M o).1 ≤ Nat.clog 2 M := by
    intro o
    cases o with
    | none => simp [recoverAux]
    | some L => exact bisectQ_queries c _ _ _
  rw [recoverQ_eq c M q o hdbl]
  cases o with
  | none =>
      have hb : (recoverAux c M none).1 = 0 := by simp [recoverAux]
      simp only [recoverAux]
      simp
      omega
  | some L =>
      have hb := bisectQ_queries c (Nat.clog 2 M) 0 L
      simp only [recoverAux]
      simp
      omega

/-- Exact correctness for a member (`prop:recover`): if `h = a ^ x` with
`x < orderOf a ≤ M`, the algorithm recovers `x`. -/
theorem recover_correct_member (a h : G) {x : ℕ} (hx : h = a ^ x) (hxd : x < orderOf a)
    {M : ℕ} (hM : 1 ≤ M) (hdM : orderOf a ≤ M) :
    recover (dlpCount a h) M = some x := by
  have hmono : ∀ m n : ℕ, m ≤ n → dlpCount a h m ≤ dlpCount a h n :=
    fun m n hmn => dlpCount_mono a h hmn
  have hzero := dlpCount_zero_iff a h hx hxd
  have hEx : ∃ s, x < Lseq M s := ⟨x + 1, by
    have h2 : min M (2 ^ (x + 1)) ≤ Lseq M (x + 1) := Lseq_ge M hM _
    have h3 : x + 1 < 2 ^ (x + 1) := Nat.lt_pow_self (by norm_num : 1 < 2)
    have h4 : x < M := by omega
    omega⟩
  obtain ⟨t0, ht0lt, ht0min⟩ : ∃ t0, x < Lseq M t0 ∧ ∀ s, s < t0 → Lseq M s ≤ x :=
    ⟨Nat.find hEx, Nat.find_spec hEx, fun s hs => by
      have := Nat.find_min hEx hs
      omega⟩
  have ht0K : t0 ≤ Nat.clog 2 M := by
    by_contra h
    push Not at h
    have h4 : Lseq M (t0 - 1) ≤ x := ht0min _ (show t0 - 1 < t0 by omega)
    have hpow : M ≤ 2 ^ (t0 - 1) := by
      have h6 : Nat.clog 2 M ≤ t0 - 1 := by omega
      have h7 : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num) M
      have h8 : 2 ^ Nat.clog 2 M ≤ 2 ^ (t0 - 1) := Nat.pow_le_pow_right (by norm_num) h6
      omega
    have h10 : M ≤ Lseq M (t0 - 1) := by
      have h9 := Lseq_ge M hM (t0 - 1)
      rw [min_eq_left hpow] at h9
      exact h9
    omega
  have hdbl : dbl (dlpCount a h) M (Nat.clog 2 M + 1) 0
      = (t0 + 1, some (Lseq M t0)) := by
    refine dbl_some (dlpCount a h) M _ _ _ (Nat.zero_le _) ?_ ?_ ?_
    · omega
    · intro s _ hs2
      exact (hzero _).2 (ht0min s hs2)
    · intro hc0
      exact absurd ((hzero _).1 hc0) (Nat.not_le.mpr ht0lt)
  have hL1 : 0 < Lseq M t0 := Lseq_pos M hM _
  have hK2 : Lseq M t0 ≤ 2 ^ Nat.clog 2 M := by
    have h1 := Lseq_le M hM t0
    have h2 : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num) M
    omega
  have hc0' : dlpCount a h 0 = 0 := by simp [dlpCount]
  have hch : 0 < dlpCount a h (Lseq M t0) :=
    (dlpCount_pos_iff a h hx hxd _).2 ht0lt
  obtain ⟨q2, m0, hbeq, hq2, hcm0, hm01, hm02, hleast⟩ :=
    bisectQ_spec (dlpCount a h) hmono (Nat.clog 2 M) 0 (Lseq M t0)
      hL1 hK2 hc0' hch
  have hm0 : m0 = x + 1 := by
    have hpx : x < m0 := by
      by_contra hcon
      exact hcm0 ((hzero m0).2 (Nat.not_lt.1 hcon))
    have h2 : ∀ m, 0 < m → m < m0 → m ≤ x := fun m hm3 hm4 =>
      (hzero m).1 (hleast m hm3 hm4)
    by_contra h3
    push Not at h3
    exact absurd (h2 (x + 1) (by omega) (by omega)) (by omega)
  rw [recover, recoverQ_eq (dlpCount a h) M _ _ hdbl]
  simp only [recoverAux, hbeq]
  simp [hm0]

omit [Fintype G] in
/-- Exact correctness for a non-member (`prop:recover`): if `a ^ i ≠ h` for every `i`,
the algorithm reports failure. -/
theorem recover_correct_nonmember (a h : G) (hno : ∀ i, a ^ i ≠ h) {M : ℕ} (_hM : 1 ≤ M) :
    recoverQ (dlpCount a h) M = (Nat.clog 2 M + 1, none) := by
  have h0 : ∀ m, dlpCount a h m = 0 := by
    intro m
    have hempty : ((Finset.range m).filter (fun i => a ^ i = h)) = ∅ := by
      refine Finset.ext fun i => ?_
      constructor
      · intro hiS
        obtain ⟨him, hieq⟩ := Finset.mem_filter.1 hiS
        exact absurd hieq (hno i)
      · intro hcon
        exact absurd hcon (Finset.notMem_empty i)
    simp [dlpCount, hempty]
  have hdbl : dbl (dlpCount a h) M (Nat.clog 2 M + 1) 0 = (Nat.clog 2 M + 1, none) :=
    dbl_none (dlpCount a h) M _ 0 (fun s _ _ => h0 _)
  rw [recoverQ_eq (dlpCount a h) M _ _ hdbl]
  simp [recoverAux]

#print axioms DLP.dlpCount_eq
#print axioms DLP.dlpCount_full
#print axioms DLP.dlpCount_full_pos_iff
#print axioms DLP.doubling_ineq
#print axioms DLP.doubling_isolation
#print axioms DLP.recover_correct_member
#print axioms DLP.recover_correct_nonmember
#print axioms DLP.recoverQ_query_bound

end DLP
