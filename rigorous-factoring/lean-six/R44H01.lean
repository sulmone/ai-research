import Bridge

/-! The r44 interface's H01, restated for the Lean bridge from estimate (6) (release 2.1.0).

`lean-step3` cannot import this project, and this project cannot import `lean-step3`: the
r09 package (imported here through `lean-step2`) and the r41–r44 package (imported by
`lean-step3`) each have a different module named `Ledger`. So the r44 statement is restated
here. `Six.R44.tX`, `Six.R44.IsSmooth` and `Six.R44.SmoothOrders` are byte-for-byte copies of
`Step3.Hyp.tX`, `Step3.Hyp.IsSmooth` and `Step3.Hyp.SmoothOrders` in
`lean-step3/Step3/Hypotheses.lean`, which opens `Classical` as this file does. `Six.R44.scalar`
has the definition of `Round44.scalar` in `lean-margins-r41-r44/Round44.lean`. -/
noncomputable section
open Filter Set
open scoped Topology
open Classical

namespace Six.R44

/-- `t_X = √(log X · log log X)`. -/
noncomputable def tX (X : ℕ) : ℝ := Real.sqrt (Real.log X * Real.log (Real.log X))

def IsSmooth (y : ℝ) (h : ℕ) : Prop := ∀ q ∈ h.primeFactors, (q : ℝ) ≤ y

/-- **H01 SmoothOrders** (estimate (6); r09 verbatim). Used at `l = Round44.scalar = .707107`. -/
structure SmoothOrders (l : ℝ) : Prop where
  holds : ∃ S : Set ℕ,
    (∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      (((Finset.Ioc X (2 * X)).filter fun p => p ∈ S).card : ℝ) ≤ C * (X : ℝ) ^ (5 / 6 : ℝ)) ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop, ∀ p ∈ Finset.Ioc X (2 * X), p.Prime → p ∉ S →
      Real.sqrt p * Real.exp (-(1 / (2 * l) + η) * tX X) ≤
        (((Finset.Ioo (p + 2) (p + p)).filter fun (h : ℕ) =>
            ((h : ℝ) < p + Real.sqrt p / 2) ∧ h % 4 = 2 ∧
              IsSmooth (Real.exp (l * tX X)) h).card : ℝ)

/-- The r44 scalar exponent `l = .707107`: the definition of `Round44.scalar`. -/
def scalar : ℚ := (707107 / 1000000)

end Six.R44

namespace Six

/-- A copy of the private `realCell_natCast` of Bridge.lean. -/
theorem realCell_natCast_r44 (X : ℕ) :
    realCell (X : ℝ) = Finset.Ioc X (2 * X) := by
  unfold realCell
  rw [show (2 : ℝ) * X = ((2 * X : ℕ) : ℝ) by norm_num]
  simp only [Nat.floor_natCast]

/-- Restrict the real cell statement to natural cell starts, at the r44 scalar. The proof is
that of `theoremSix_to_H01`. -/
theorem theoremSix_to_R44H01 (H : EstimateSix R44.scalar) :
    R44.SmoothOrders (R44.scalar : ℝ) := by
  rcases H with ⟨S, _, ⟨C, hC⟩, hgood⟩
  refine ⟨S, ⟨C, ?_⟩, ?_⟩
  · intro X hX
    simpa using hC X (by exact_mod_cast hX)
  · intro η hη
    have ev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (hgood η hη)
    filter_upwards [ev] with X hX
    intro p hp hpprime hpS
    have h := hX p (by simpa only [realCell_natCast_r44] using hp) hpprime hpS
    exact h

end Six
