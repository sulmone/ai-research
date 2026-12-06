module

public import DLP.Engine.Rate
public import CountedRecursion.PartAPrinted
public import PrintedStatement
public import ClauseBound.Alg.TopArith
public import ClauseBound.Alg.CertTop
public import PaddedDescent.F.FuelCert
public import ToTuring.Lib.List2
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Tactic

@[expose] public section

namespace DLP.Engine

open Groundwork Groundwork.Prog Printed
open Levels.Gen (K)

theorem level_two {x₀ : ℕ} (hx : 18 ≤ x₀) (l : ℕ) : 2 ≤ K x₀ l := by
  induction l with
  | zero =>
    change 2 ^ 1 ≤ 2 ^ x₀
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | succ l ih => exact ih.trans (ExplicitCost.partAPrinted.K_lt x₀ l hx).le

private theorem index_lt_level_size {x₀ : ℕ} (hx : 18 ≤ x₀) (l : ℕ) :
    l + 2 ≤ K x₀ l := by
  induction l with
  | zero => exact level_two hx 0
  | succ l ih =>
    have := ExplicitCost.partAPrinted.K_lt x₀ l hx
    omega

abbrev SearchState := ℕ × ℕ × ℕ

def advance (cap : ℕ) (s : SearchState) : SearchState :=
  if (s.2.1 * s.2.2) ^ 2 ≤ cap then (s.1 + 1, 8 * s.2.1, (s.2.1 * s.2.2) ^ 2) else s

def search (x₀ : ℕ) (cap : List Unit) : SearchState :=
  cap.foldl (fun s _ => advance cap.length s) (0, K x₀ 0, K x₀ 0)

private theorem search_poly (x₀ : ℕ) : PolyT (search x₀) := by
  refine PolyT.foldl_add (l := id) (a := fun _ => (0, K x₀ 0, K x₀ 0))
    (g := fun cap s (_ : Unit) => advance cap.length s) PolyT.id' (PolyT.const _)
    (by unfold advance; fun_prop) ⟨fun n => 3 * n + 32,
      ((PB.const 3).mul PB.id').add (PB.const 32), ?_⟩
  intro cap s u hu
  unfold advance
  split
  · rename_i h
    have hs : len s = len s.1 + len s.2 + 2 := len_pair s.1 s.2
    have hp : len s.2 = len s.2.1 + len s.2.2 + 2 := len_pair s.2.1 s.2.2
    have ha : len (s.1 + 1) ≤ len s.1 + 3 := by
      rw [len_nat, len_nat]
      have hs := Nat.lt_size_self s.1
      have hp : 0 < 2 ^ s.1.size := Nat.two_pow_pos _
      have hb : (s.1 + 1).size ≤ s.1.size + 1 := Nat.size_le.2 (by rw [pow_succ]; omega)
      omega
    have hm := PolyT.len_mul_le 8 s.2.1
    have hn := len_nat_mono h
    have hc : len cap.length ≤ 3 * cap.length + 2 := by
      rw [len_nat]
      have := Nat.size_le.2 (Nat.lt_two_pow_self (n := cap.length))
      omega
    have hl := len_units cap
    have h8 : len (8 : ℕ) = 14 := by rw [len_nat]; decide
    simp only [len_pair] at hs ⊢
    omega
  · omega

private theorem searchInvariant (x₀ cap : ℕ) (hcap : K x₀ 0 ≤ cap) (L : List Unit) :
    let s := L.foldl (fun s _ => advance cap s) (0, K x₀ 0, K x₀ 0)
    s.2.1 = 2 ^ (3 * s.1 + x₀) ∧ s.2.2 = K x₀ s.1 ∧ K x₀ s.1 ≤ cap ∧
      (s.1 = L.length ∨ cap < K x₀ (s.1 + 1)) := by
  induction L using List.reverseRecOn with
  | nil => exact ⟨by simp [K], rfl, hcap, .inl rfl⟩
  | append_singleton L u ih =>
    rw [List.foldl_append]
    dsimp only [List.foldl_cons, List.foldl_nil]
    let s := L.foldl (fun s _ => advance cap s) (0, K x₀ 0, K x₀ 0)
    change (advance cap s).2.1 = 2 ^ (3 * (advance cap s).1 + x₀) ∧
      (advance cap s).2.2 = K x₀ (advance cap s).1 ∧ K x₀ (advance cap s).1 ≤ cap ∧
      ((advance cap s).1 = (L ++ [u]).length ∨ cap < K x₀ ((advance cap s).1 + 1))
    obtain ⟨hf, hk, hle, hstop⟩ := ih
    change s.2.1 = 2 ^ (3 * s.1 + x₀) at hf
    change s.1 = L.length ∨ cap < K x₀ (s.1 + 1) at hstop
    have hnext : (s.2.1 * s.2.2) ^ 2 = K x₀ (s.1 + 1) := by rw [hf, hk]; rfl
    unfold advance
    rw [hnext]
    split
    · rename_i hc
      refine ⟨?_, rfl, hc, .inl ?_⟩
      · change 8 * s.2.1 = 2 ^ (3 * (s.1 + 1) + x₀)
        rw [hf, show 3 * (s.1 + 1) + x₀ = 3 + (3 * s.1 + x₀) by omega, pow_add 2 3]
        rfl
      · simp only [List.length_append, List.length_cons, List.length_nil]
        rcases hstop with h | h
        · exact congrArg (· + 1) h
        · omega
    · exact ⟨hf, hk, hle, .inr (by omega)⟩

private theorem search_spec {x₀ : ℕ} (hx : 18 ≤ x₀) (cap : List Unit)
    (hcap : K x₀ 0 ≤ cap.length) :
    let s := search x₀ cap
    s.2.2 = K x₀ s.1 ∧ K x₀ s.1 ≤ cap.length ∧ cap.length < K x₀ (s.1 + 1) := by
  obtain ⟨_, hk, hle, h | h⟩ := searchInvariant x₀ cap.length hcap cap
  · have hindex := index_lt_level_size hx ((search x₀ cap).1 + 1)
    change (search x₀ cap).1 = cap.length at h
    exact ⟨hk, hle, by omega⟩
  · exact ⟨hk, hle, h⟩

private theorem search_level_le (x₀ : ℕ) (cap : List Unit) :
    (search x₀ cap).1 ≤ cap.length := by
  have step (L : List Unit) (s : SearchState) :
      (L.foldl (fun z _ => advance cap.length z) s).1 ≤ s.1 + L.length := by
    induction L generalizing s with
    | nil => simp
    | cons u L ih =>
      have hs : (advance cap.length s).1 ≤ s.1 + 1 := by unfold advance; split <;> simp
      exact (ih _).trans (by simp only [List.length_cons]; omega)
  simpa [search] using step cap (0, K x₀ 0, K x₀ 0)

private theorem search_bound (x₀ : ℕ) (cap : List Unit) :
    (search x₀ cap).2.2 ≤ max (K x₀ 0) cap.length := by
  have step (L : List Unit) (s : SearchState) (hs : s.2.2 ≤ max (K x₀ 0) cap.length) :
      (L.foldl (fun z _ => advance cap.length z) s).2.2 ≤ max (K x₀ 0) cap.length := by
    induction L generalizing s with
    | nil => exact hs
    | cons u L ih =>
      apply ih
      change (advance cap.length s).2.2 ≤ _
      unfold advance
      split
      · exact le_trans ‹_ ≤ cap.length› (le_max_right _ _)
      · exact hs
  exact step cap _ (le_max_left _ _)

/-- Pad small masses so that level zero is always available. -/
def paddedMass (x₀ n : ℕ) : ℕ := max (K x₀ 0 ^ 40) n

def root40 (n : ℕ) : List Unit :=
  unary (((List.range (n + 1)).filter fun k => decide (k ^ 40 ≤ n)).length - 1)

private theorem root40_unary {α : Type} [Enc α] {n : α → ℕ}
    (hn : Unary n) : PolyT fun x => root40 (n x) := by
  have hn' := hn.poly
  unfold root40 unary
  fun_prop

private theorem root40_spec (n : ℕ) : (root40 n).length = Nat.nthRoot 40 n := by
  let r := Nat.nthRoot 40 n
  have hr : r ^ 40 ≤ n := Nat.pow_nthRoot_le_iff.2 (Or.inl (by decide))
  have hrn : r ≤ n := (Nat.le_self_pow (by decide : 40 ≠ 0) r).trans hr
  let p := fun k : ℕ => decide (k ^ 40 ≤ n)
  let m := ((List.range (n + 1)).filter p).length
  have hp : ∀ a b, a ≤ b → p b = true → p a = true := by
    simpa [p] using fun (a b : ℕ) (hab : a ≤ b) (h : b ^ 40 ≤ n) =>
      (Nat.pow_le_pow_left hab 40).trans h
  have hkey := ClauseBound.Alg.TopArith.lt_length_filter_iff p hp (n + 1)
  have hlo : r < m := (hkey r (by omega)).1 (by simpa [p] using hr)
  have hhi : m ≤ r + 1 := by
    by_cases h : r + 1 < n + 1
    · by_contra! hh
      have hc : (r + 1) ^ 40 ≤ n := by simpa [p] using (hkey (r + 1) h).2 hh
      exact (not_le_of_gt (Nat.lt_pow_nthRoot_add_one (by decide : 40 ≠ 0) n)) hc
    · have hm : m ≤ n + 1 := by
        simpa [m] using List.length_filter_le p (List.range (n + 1))
      omega
  simpa [root40, unary, m] using (show m - 1 = r by omega)

def plan (x₀ n : ℕ) : SearchState :=
  search x₀ (root40 (paddedMass x₀ n))

/-- Largest level with K_ℓ^40 ≤ paddedMass x₀ n. -/
def level (x₀ n : ℕ) : ℕ := (plan x₀ n).1

/-- Number of clique vertices at the selected level. -/
def scheduledK (x₀ n : ℕ) : ℕ := (plan x₀ n).2.2

/-- Number of bins passed to Lemma 8(i). -/
def bins (k : ℕ) : ℕ := 3 * k ^ 8

theorem plan_spec {x₀ : ℕ} (hx : 18 ≤ x₀) (n : ℕ) :
    scheduledK x₀ n = K x₀ (level x₀ n) ∧
      scheduledK x₀ n ^ 40 ≤ paddedMass x₀ n ∧
      paddedMass x₀ n < K x₀ (level x₀ n + 1) ^ 40 := by
  have hbase : K x₀ 0 ≤ (root40 (paddedMass x₀ n)).length := by
    rw [root40_spec, Nat.le_nthRoot_iff (by decide : 40 ≠ 0)]
    exact le_max_left _ _
  obtain ⟨he, hle, hlt⟩ := search_spec hx _ hbase
  rw [root40_spec] at hle hlt
  exact ⟨he, by rw [scheduledK, plan, he]; exact (Nat.le_nthRoot_iff (by decide : 40 ≠ 0)).1 hle,
    (Nat.nthRoot_lt_iff (by decide : 40 ≠ 0)).1 hlt⟩

theorem plan_bounds {x₀ : ℕ} (hx : 18 ≤ x₀) (n : ℕ) :
    2 ≤ scheduledK x₀ n ∧ scheduledK x₀ n ^ 40 ≤ paddedMass x₀ n ∧
      paddedMass x₀ n < scheduledK x₀ n ^ 400 := by
  obtain ⟨he, hle, hlt⟩ := plan_spec hx n
  refine ⟨he ▸ level_two hx _, hle, hlt.trans_le ?_⟩
  rw [he, show (400 : ℕ) = 10 * 40 by decide, pow_mul]
  exact Nat.pow_le_pow_left (ExplicitCost.partAPrinted.K_le x₀ _ hx) 40

theorem scheduledK_unary {α : Type} [Enc α] {n : α → ℕ} (x₀ : ℕ)
    (hn : Unary n) : Unary fun x => scheduledK x₀ (n x) := by
  have hpad : Unary fun x => paddedMass x₀ (n x) := by
    unfold paddedMass
    exact ClauseBound.Alg.CertTop.unary_max (Unary.const _) hn
  have hroot := root40_unary hpad
  have hbound : Unary fun x => max (K x₀ 0) (root40 (paddedMass x₀ (n x))).length :=
    ClauseBound.Alg.CertTop.unary_max (Unary.const _) (Unary.of_length hroot)
  exact hbound.of_le (((search_poly x₀).comp hroot).snd.snd) fun x => search_bound x₀ _

/-- Convert the unary K shipped by grouping into the unary recursion level. -/
def levelArg (x₀ : ℕ) (p : List Unit × List Unit × List Unit) :
    List Unit × List Unit × List Unit :=
  (unary (search x₀ p.1).1, p.2)

theorem levelArg_poly (x₀ : ℕ) : PolyT (levelArg x₀) := by
  have hlen : Unary fun p : List Unit × List Unit × List Unit => p.1.length :=
    Unary.of_length PolyT.id'.fst
  have hs : Unary fun p : List Unit × List Unit × List Unit => (search x₀ p.1).1 :=
    hlen.of_le (((search_poly x₀).comp PolyT.id'.fst).fst) fun p => search_level_le x₀ p.1
  exact hs.prodMk PolyT.id'.snd

theorem levelArg_eq {x₀ : ℕ} (hx : 18 ≤ x₀) (l L B : ℕ) :
    levelArg x₀ (unary (K x₀ l), unary L, unary B) = (unary l, unary L, unary B) := by
  have hmono : StrictMono (K x₀) := strictMono_nat_of_lt_succ fun j =>
    ExplicitCost.partAPrinted.K_lt x₀ j hx
  obtain ⟨_, hle, hlt⟩ := search_spec hx (unary (K x₀ l))
    (by simpa [unary] using hmono.monotone (Nat.zero_le l))
  have hlen : (unary (K x₀ l)).length = K x₀ l := List.length_replicate
  rw [hlen] at hle hlt
  have he : (search x₀ (unary (K x₀ l))).1 = l := by
    have h₁ := hmono.le_iff_le.1 hle
    have h₂ := hmono.lt_iff_lt.1 hlt
    omega
  unfold levelArg
  rw [he]

/-- The level index grows as log log n. The corresponding 2^(ℓ/2) grows as √(log n). -/
theorem level_scale {x₀ : ℕ} (hx : 18 ≤ x₀) (n : ℕ) :
    let l := level x₀ n
    let b := (paddedMass x₀ n : ℝ)
    (2 : ℝ) ^ l ≤ Real.logb 2 b ∧
      Real.logb 2 b ≤ 400 * (3 * (x₀ : ℝ) + 6) * (2 : ℝ) ^ l := by
  intro l b
  obtain ⟨he, hkn, _⟩ := plan_spec hx n
  obtain ⟨hk, _, h400⟩ := plan_bounds hx n
  let k := scheduledK x₀ n
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkb : (k : ℝ) ≤ b := by
    change (k : ℝ) ≤ (paddedMass x₀ n : ℝ)
    exact_mod_cast (Nat.le_self_pow (by decide : 40 ≠ 0) k).trans hkn
  have hb : (2 : ℝ) ≤ b := hkr.trans hkb
  have hlogLo := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < (k : ℝ)) hkb
  have hb400 : b ≤ (k : ℝ) ^ 400 := by
    change (paddedMass x₀ n : ℝ) ≤ (k : ℝ) ^ 400
    exact_mod_cast (show paddedMass x₀ n ≤ k ^ 400 from h400.le)
  have hlogHi := log_polynomial hkr (by linarith : 0 < b) hb400
  have hkEq : k = K x₀ l := he
  have hx' : (18 : ℝ) ≤ x₀ := by exact_mod_cast hx
  rw [hkEq, ExplicitCost.partAPrinted.logK] at hlogLo hlogHi
  have hpowNat : l + 1 ≤ 2 ^ l := (Nat.lt_two_pow_self (n := l))
  have hpow : (l : ℝ) + 1 ≤ (2 : ℝ) ^ l := by exact_mod_cast hpowNat
  have hlin : 0 ≤ (3 * (x₀ : ℝ) - 1) * ((2 : ℝ) ^ l - 1) := by
    exact mul_nonneg (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) l])
  norm_num at hlogHi
  exact ⟨by nlinarith, by nlinarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) x₀]⟩

end DLP.Engine
