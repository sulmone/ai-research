import Step2.Hypotheses

/-!
# Step 2, phase A: vacuity checks

Two failure modes make a conditional theorem worthless:
1. the bundle is **unsatisfiable** for the real program (a wrong quantifier, a sign error,
   a probability bound above one), so the theorem is vacuously true;
2. the bundle is **satisfied by a dead program** (one that never factors), so it cannot carry
   the epoch's real content, or it smuggles the conclusion in.

Phase A implements the cheap checks below. The full plan (phase B) is in DESIGN.md §5:
an *oracle model* `oracleStages` whose stages succeed by construction (fields drawn from a
uniform law with an explicit divisibility count, `good := True`, requests that return a tree,
shapes drawn as random products of band primes) must satisfy the parametric part H03–H11
with zero `sorry`. H01 and H02 are closed statements: their consistency is not a Lean
question; they are cited theorems (Younis + RH; Deuring + Dirichlet GRH).

Quantifier trap found while writing this file: an earlier `ProbeSupply.caps` had
`∀ k, ∀ᶠ a, t* ≥ 40 d (n+1)^{k+1}`, which forces a super-polynomial probe count and is false
for the real H.22 `t*`. It now uses one existential exponent shared with the class bound.
-/

namespace Step2.Vacuity

open Step2 Step2.Program Step2.Hyp MeasureTheory

/-! ## Sanity: the probability lower bounds are at most one -/

theorem invShapeProb_pos (a : ℕ) : 0 < invShapeProb a := by
  unfold invShapeProb
  apply Nat.mul_pos
  · apply Nat.mul_pos <;> positivity
  · apply Finset.prod_pos
    intro h _
    rcases Nat.eq_zero_or_pos (slots a h) with hk | hk
    · rw [hk]; simp
    · apply pow_pos
      have hl : 0 < slotBits a h := by unfold slotBits Ledger.bitLength; omega
      positivity

/-- H06's lower bound `1/P'` is a genuine probability (at most one). -/
theorem shape_bound_le_one (a : ℕ) : (invShapeProb a : ENNReal)⁻¹ ≤ 1 := by
  have h : (1 : ENNReal) ≤ invShapeProb a := by exact_mod_cast invShapeProb_pos a
  exact ENNReal.inv_le_one.mpr h

/-! ## A dead program -/

/-- Every stage fails immediately and charges nothing. -/
def deadStages : Stages where
  rawField _ := pure ⟨0, 0, 0, []⟩
  acceptField _ _ := pure .fail
  probeSample _ _ := pure .fail
  drawShape _ _ := pure .fail
  harvestPass _ _ _ _ := false
  topRequest _ _ _ _ := pure .fail
  assembleRow _ _ _ _ := none
  assemble _ _ _ _ := pure ⟨1, []⟩
  liftRoot _ _ _ _ := pure .fail
  columnBound _ := 0
  confidence _ := 0
  probeCount _ := 0
  probeCap _ := 0

/-- H10 is satisfiable (by the dead program: both sides are the measure of `∅`). -/
theorem dead_rootFibre : RootFibre deadStages := by
  refine ⟨Filter.Eventually.of_forall fun a F ζ _ _ _ pub r _ => ?_⟩
  simp [Prog.prob, deadStages, Pure.pure, Prog.pure']

/-- H03 excludes the dead program: a sampler that never accepts violates `FieldLaw.accept`. -/
theorem dead_not_fieldLaw : ¬ FieldLaw deadStages := by
  rintro ⟨⟨p₀, hp₀, hev⟩, -⟩
  obtain ⟨a, ha⟩ := hev.exists
  have h0 : Prog.prob (deadStages.rawField a >>= deadStages.acceptField a)
      (fun r => ¬ r = .fail) = 0 := by
    simp [Prog.prob, deadStages, Bind.bind, Prog.bind', Pure.pure, Prog.pure']
  rw [h0] at ha
  exact absurd (ENNReal.ofReal_eq_zero.mp (le_antisymm ha zero_le)) (not_le.mpr hp₀)

end Step2.Vacuity
