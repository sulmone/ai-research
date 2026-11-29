import Cover

namespace Bounds
open Ledger

-- A failed division propagates to every dependent endpoint check.
structure I where
  lo : Q
  hi : Q
  ok : Bool := true
  deriving DecidableEq

def pt (n : Q) : I := ⟨n, n, true⟩
def plus (p q : I) : I := ⟨p.lo+q.lo, p.hi+q.hi, p.ok && q.ok⟩
def neg (p : I) : I := ⟨-p.hi, -p.lo, p.ok⟩
def times (p q : I) : I :=
  let a := p.lo*q.lo
  let b := p.lo*q.hi
  let c := p.hi*q.lo
  let d := p.hi*q.hi
  ⟨min (min a b) (min c d), max (max a b) (max c d), p.ok && q.ok⟩
def recip (p : I) : I := ⟨1/p.hi, 1/p.lo, p.ok && decide (0 < p.lo ∨ p.hi < 0)⟩
instance : Add I := ⟨plus⟩
instance : Neg I := ⟨neg⟩
instance : Sub I := ⟨fun p q => plus p (neg q)⟩
instance : Mul I := ⟨times⟩
instance : Div I := ⟨fun p q => times p (recip q)⟩
instance (n : ℕ) : OfNat I n := ⟨pt n⟩
def sqrtCheck (p r : I) (unit : Q) : Bool := decide (p.ok = true ∧ 0 ≤ r.lo ∧
  r.lo^2 ≤ p.lo ∧ p.lo < (r.lo+unit)^2 ∧ 0 ≤ r.hi-unit ∧
  (r.hi-unit)^2 ≤ p.hi ∧ p.hi < r.hi^2)
def lower (p : I) : I := ⟨p.lo, p.lo, p.ok⟩
def upper (p : I) : I := ⟨p.hi, p.hi, p.ok⟩

def Holds (p : I) (x : ℝ) : Prop := (p.lo : ℝ) ≤ x ∧ x ≤ (p.hi : ℝ)
theorem pt_holds (x : Q) : Holds (pt x) x := ⟨le_rfl,le_rfl⟩
theorem plus_holds {p q x y} (hx : Holds p x) (hy : Holds q y) : Holds (p+q) (x+y) := by
  rcases hx with ⟨hl, hr⟩
  rcases hy with ⟨hs, ht⟩
  change ((_+_:Q):ℝ) ≤ _ ∧ _ ≤ ((_+_:Q):ℝ)
  push_cast
  exact ⟨add_le_add hl hs, add_le_add hr ht⟩
theorem neg_holds {p x} (hx : Holds p x) : Holds (-p) (-x) := by
  rcases hx with ⟨hl, hr⟩
  change ((-_:Q):ℝ) ≤ _ ∧ _ ≤ ((-_:Q):ℝ)
  push_cast
  exact ⟨neg_le_neg hr, neg_le_neg hl⟩
private theorem scaleBounds {l x r : ℝ} (hl : l ≤ x) (hr : x ≤ r) (s : ℝ) :
    min (l*s) (r*s) ≤ x*s ∧ x*s ≤ max (l*s) (r*s) := by
  rcases le_total 0 s with hp | hn
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_right hl hp),
      (mul_le_mul_of_nonneg_right hr hp).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_right hr hn),
      (mul_le_mul_of_nonpos_right hl hn).trans (le_max_left ..)⟩

theorem times_holds {p q x y} (hx : Holds p x) (hy : Holds q y) : Holds (p*q) (x*y) := by
  rcases hx with ⟨hl, hr⟩
  rcases hy with ⟨hs, ht⟩
  have a := scaleBounds hl hr y
  have b := scaleBounds hs ht (p.lo:ℝ)
  have c := scaleBounds hs ht (p.hi:ℝ)
  rw [mul_comm _ (p.lo:ℝ), mul_comm y (p.lo:ℝ), mul_comm (q.hi:ℝ) (p.lo:ℝ)] at b
  rw [mul_comm _ (p.hi:ℝ), mul_comm y (p.hi:ℝ), mul_comm (q.hi:ℝ) (p.hi:ℝ)] at c
  change ((min _ _:Q):ℝ) ≤ _ ∧ _ ≤ ((max _ _:Q):ℝ)
  push_cast
  exact ⟨(min_le_min b.1 c.1).trans a.1, a.2.trans (max_le_max b.2 c.2)⟩

theorem recip_holds {p x} (hx : Holds p x) (good : (recip p).ok = true) :
    Holds (recip p) (1/x) := by
  rcases hx with ⟨hl, hr⟩
  simp [recip] at good
  change ((1/_:Q):ℝ) ≤ _ ∧ _ ≤ ((1/_:Q):ℝ)
  push_cast
  rcases good.2 with hp | hn
  · have pos : 0 < (p.lo:ℝ) := by exact_mod_cast hp
    exact ⟨one_div_le_one_div_of_le (lt_of_lt_of_le pos hl) hr, one_div_le_one_div_of_le pos hl⟩
  · have neg : (p.hi:ℝ) < 0 := by exact_mod_cast hn
    constructor <;> apply (one_div_le_one_div_of_neg_of_le _ _) <;> linarith
theorem sqrt_holds {p r u x} (hx : Holds p x) (h : sqrtCheck p r u) (hu : 0 ≤ u) :
    Holds r (Real.sqrt x) := by
  simp only [sqrtCheck, decide_eq_true_eq] at h
  have lo : (r.lo:ℝ)^2 ≤ (p.lo:ℝ) := by exact_mod_cast h.2.2.1
  have hi : (p.hi:ℝ) < (r.hi:ℝ)^2 := by exact_mod_cast h.2.2.2.2.2.2
  have pos : 0 ≤ (r.hi:ℝ) := by exact_mod_cast (show 0 ≤ r.hi by linarith [h.2.2.2.2.1])
  exact ⟨Real.le_sqrt_of_sq_le (lo.trans hx.1), (Real.sqrt_le_iff.mpr ⟨pos, (hx.2.trans hi.le)⟩)⟩

#print axioms pt_holds
#print axioms plus_holds
#print axioms neg_holds
#print axioms scaleBounds
#print axioms times_holds
#print axioms recip_holds
#print axioms sqrt_holds
end Bounds
