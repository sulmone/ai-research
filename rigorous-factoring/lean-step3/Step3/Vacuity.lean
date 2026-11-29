import Step3.Hypotheses

/-!
# Step 3 (r44), phase A: vacuity checks

As in lean-step2: (1) the probability lower bounds are genuine probabilities; (2) a dead
program (every stage fails and charges nothing) violates the bundle, so the bundle carries the
epoch's content. Proved with standard axioms only.
-/

namespace Step3.Vacuity

open Step3 Step3.Program Step3.Hyp MeasureTheory Filter Topology

theorem invShapeProb_pos (a : ℕ) : 0 < invShapeProb a := by
  unfold invShapeProb
  have hl : ∀ (j : Side) i, 0 < (1024 * groupSlots a j i * groupSlotBits a j i) ^ groupSlots a j i ∨
      groupSlots a j i = 0 := by
    intro j i
    rcases Nat.eq_zero_or_pos (groupSlots a j i) with h | h
    · exact Or.inr h
    · left
      apply pow_pos
      have : 0 < groupSlotBits a j i := by unfold groupSlotBits bitLen; omega
      positivity
  have hprod : ∀ (j : Side) (L : List ℕ),
      0 < (L.map fun i => (1024 * groupSlots a j i * groupSlotBits a j i) ^ groupSlots a j i).prod := by
    intro j L
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.map_cons, List.prod_cons]
      rcases hl j i with h | h
      · exact Nat.mul_pos h ih
      · rw [h, pow_zero, one_mul]; exact ih
  have h1 := hprod .one (occupied .one)
  have h2 := hprod .two (occupied .two)
  positivity

/-- H06′'s lower bound `1/P′` is at most one. -/
theorem shape_bound_le_one (a : ℕ) : (invShapeProb a : ENNReal)⁻¹ ≤ 1 := by
  have h : (1 : ENNReal) ≤ invShapeProb a := by exact_mod_cast invShapeProb_pos a
  exact ENNReal.inv_le_one.mpr h

/-! ## A dead program -/

def deadStages : Stages where
  smallBatch _ := pure none
  rawField _ := pure ⟨0, 0, 0, [], 0⟩
  acceptField _ _ := pure .fail
  bankSetup _ _ := pure .fail
  probeSample _ _ := pure .fail
  topRequest _ _ _ _ _ := pure .fail
  assembleRow _ _ _ _ := none
  assemble _ _ _ _ := pure ⟨1, []⟩
  liftRoot _ _ _ _ := pure .fail
  slice42 _ _ := pure none
  guardA := 0
  rootY1 _ := 0
  rootY2 _ := 0
  columnBound _ := 0
  confidence _ := 0
  probeCount _ := 0
  probeCap _ := 0

/-- H03′ excludes a sampler that never accepts. -/
theorem dead_not_fieldLaw29 : ¬ FieldLaw29 deadStages := by
  rintro ⟨⟨p₀, hp₀, hev⟩, -⟩
  obtain ⟨a, ha⟩ := hev.exists
  have h0 : Prog.prob (deadStages.rawField a >>= deadStages.acceptField a)
      (AcceptedWith29 deadStages a) = 0 := by
    simp [Prog.prob, deadStages, Bind.bind, Prog.bind', Pure.pure, Prog.pure', AcceptedWith29]
  rw [h0] at ha
  exact absurd (ENNReal.ofReal_eq_zero.mp (le_antisymm ha zero_le)) (not_le.mpr hp₀)

/-- H14 excludes a bank stage that never covers: whatever `covers` is chosen. -/
theorem dead_not_bankCover (covers : ℕ → FieldData → Bank → Prop) :
    ¬ BankCover deadStages covers := by
  rintro ⟨ε, hε, hev⟩
  have hsmall : ∀ᶠ a in atTop, ε a < 1 / 2 := (hε.eventually (gt_mem_nhds (by norm_num)))
  obtain ⟨a, ha, hs⟩ := (hev.and hsmall).exists
  have hdraw : IsDraw deadStages a ⟨0, 0, 0, [], 0⟩ := ⟨fun _ => false, 0, rfl⟩
  have h := ha _ hdraw
  have h0 : Prog.prob (deadStages.bankSetup a ⟨0, 0, 0, [], 0⟩)
      (fun r => (∃ bk, r = .ok bk ∧ covers a ⟨0, 0, 0, [], 0⟩ bk) ∨
        ∃ u, r = .split u ∧ 1 < u ∧ u < a ∧ u ∣ a) = 0 := by
    simp [Prog.prob, deadStages, Pure.pure, Prog.pure']
  rw [h0] at h
  have : (1 : ℝ) - ε a ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm h zero_le)
  linarith

/-- H13 excludes a timed call that never returns: as soon as some admitted residual exists. -/
theorem dead_not_timedCall (hadm : ∃ᶠ a in atTop, ∃ j : Side, 2 ≤ 2 ^ gateExp a j) :
    ¬ TimedCall deadStages := by
  rintro ⟨hev⟩
  obtain ⟨a, ha, j, hj⟩ := (hev.and_frequently hadm).exists
  have h := ha j _ le_rfl hj
  have h0 : Prog.prob (deadStages.slice42 2 (sliceLen a j))
      (fun o => ∃ fs, o = some fs ∧ fs.prod = 2 ∧ ∀ p ∈ fs, p.Prime) = 0 := by
    simp [Prog.prob, deadStages, Pure.pure, Prog.pure']
  rw [h0] at h
  exact absurd h (by norm_num)

end Step3.Vacuity
