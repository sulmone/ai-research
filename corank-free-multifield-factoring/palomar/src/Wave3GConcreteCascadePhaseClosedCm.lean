/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteReaderFubiniCm
public import Wave3GScreenAndPoolLossCm
public import Wave3GConcretePhaseChronologyCm
public import CofinalMainCappedPrefixChanceCm
public import CofinalPrivateOversampleEligibleCm
public import CofinalRelativeLossCm
public import Wave3GConstantBatch

@[expose] public section

noncomputable section
namespace Wave3GConcreteCascadePhaseClosedCm

open BitTape BitXCode Filter Real IntegerInputScales
open PrivateVirtualUniform (prob prob_mono prob_or indicator)
open CofinalIdealWinningFloorCm (Seeded Word readEvent read_mass)
open KalaiCompositeRow (Classes classEquiv)
open Wave3GPrivateTenCenteredVisit (raw rawRate)
open FairStoppedSuffix FairStoppedSuffix.Reader
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000

/-! ### 1. The eligible-job failure reader -/

def eligibleJobFailed {N k : ℕ} (j : Option (Wave3GScreenAndPoolLossCm.EligibleJob N k)) :
    FairStoppedSuffix.Reader Bool :=
  match j with
  | none => .done false
  | some job =>
      job.reader.bind fun rs =>
        .done (decide (0 < CofinalMainCappedPrefixDebitCm.charged job.eligible job.rows rs))

/-! ### 2. The unbounded eligible-paid predicate -/

structure EligiblePaidUnbounded {N k : ℕ} (j : Wave3GScreenAndPoolLossCm.EligibleJob N k) : Prop where
  card : j.rows.length ≤ FifthOwnRationalPopulation.rationalCutoff N
  fit : ∀ row ∈ j.rows, row.original.endpoint.a ≤ N
  sound : ∀ row ∈ j.rows, MainStreamedDebitCm.SoundSource j.setting.s.Q j.setting.s.r
    (MainHybridReaderCm.source j.plan j.setting) row.factors
  good : ∀ row ∈ j.rows, j.eligible row → ∀ pe ∈ row.factors,
    (MainHybridFairReaderCm.root j.plan j.setting pe.1).mean MainStreamedDebitCm.failed ≤
      1 / (MainInternalDepthFirst.budgetScale N : ℝ)

/-! ### 3. The cascade fault predicate -/

def cascadeFaultOf (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    {Bpriv ζ : ℚ} {k before fresh : ℕ} {A : Type}
    (pfx : KalaiCompositeRow.Classes u v ×
      (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) → KalaiCompositeRow.Classes u v) →
      FairStoppedSuffix.Reader A)
    (jobOf : KalaiCompositeRow.Classes u v ×
      (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) → KalaiCompositeRow.Classes u v) →
      A → Option (Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k))
    (x : CofinalIdealWinningFloorCm.Seeded (KalaiCompositeRow.Classes u v)
      (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) (before + fresh)) : Prop :=
  CofinalIdealWinningFloorCm.readEvent
    (CofinalPrivateScreenDebitCm.missing rh cg
      (KalaiCompositeRow.classEquiv.symm x.1)
      (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i)))
    (fun flag => flag = true) (List.ofFn x.2.2) ∨
  CofinalIdealWinningFloorCm.readEvent
    ((pfx (x.1, x.2.1)).bind fun a =>
      (eligibleJobFailed (jobOf (x.1, x.2.1) a)).bind fun b => .done (b = true))
    (fun p => p) (List.ofFn x.2.2)

/-! ### 4. Auxiliary: the mean of `eligibleJobFailed` -/

private theorem mean_eligibleJobFailed_some {N k : ℕ}
    (job : Wave3GScreenAndPoolLossCm.EligibleJob N k) :
    (eligibleJobFailed (some job)).mean (fun b => indicator (b = true)) =
      job.reader.mean (fun rs =>
        indicator (0 < CofinalMainCappedPrefixDebitCm.charged job.eligible job.rows rs)) := by
  simp only [eligibleJobFailed]
  rw [Reader.mean_bind]
  congr 1
  funext rs
  simp only [Reader.mean, indicator]
  by_cases h : 0 < CofinalMainCappedPrefixDebitCm.charged job.eligible job.rows rs
  · simp [h]
  · simp [h]

private theorem mean_eligibleJobFailed_none {N k : ℕ} :
    (eligibleJobFailed (none : Option (Wave3GScreenAndPoolLossCm.EligibleJob N k))).mean
      (fun b => indicator (b = true)) = 0 := by
  simp [eligibleJobFailed, Reader.mean, indicator]

/-! ### 5. Auxiliary: nonnegativity of `charged` -/

private theorem charged_nonneg {N : ℕ} (eligible : CappedPrivateDescendantSlotCm.Row N → Prop) :
    ∀ (rows : List (CappedPrivateDescendantSlotCm.Row N)) (rs : List T),
      0 ≤ CofinalMainCappedPrefixDebitCm.charged eligible rows rs := by
  intro rows
  induction rows with
  | nil =>
    intro rs
    simp [CofinalMainCappedPrefixDebitCm.charged]
  | cons row rows ih =>
    intro rs
    cases rs with
    | nil => simp [CofinalMainCappedPrefixDebitCm.charged]
    | cons r rs =>
      simp only [CofinalMainCappedPrefixDebitCm.charged]
      have h1 : (0 : ℝ) ≤ (if eligible row then MainJoinedSignedDriverCm.failedReceipt r else 0) := by
        by_cases h : eligible row
        · rw [if_pos h]
          unfold MainJoinedSignedDriverCm.failedReceipt
          split <;> norm_num
        · rw [if_neg h]
      have h2 := ih rs
      linarith

/-! ### 6. The unconditional eventual cascade bound -/

theorem cascade_unconditional_eventual
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {Bpriv ζ : ℚ} (bp : (0 : ℝ) < Bpriv) (zp : (0 : ℝ) < ζ)
    (zSmall : (ζ : ℝ) ≤ 1 / 4000)
    (rawSmall : (Wave3GPrivateTenCenteredVisit.rawRate Bpriv ζ : ℝ) < 3) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)],
      u * v = N →
      ∀ {k before fresh : ℕ} {A : Type}
        (pfx : KalaiCompositeRow.Classes u v ×
          (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) → KalaiCompositeRow.Classes u v) →
          FairStoppedSuffix.Reader A)
        (jobOf : KalaiCompositeRow.Classes u v ×
          (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) → KalaiCompositeRow.Classes u v) →
          A → Option (Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k))
        (admit : CofinalIdealWinningFloorCm.Seeded (KalaiCompositeRow.Classes u v)
          (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) (before + fresh) → Prop),
        (∀ (I : KalaiClassLaw.Reduced (u * v))
          (draws : Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) → KalaiClassLaw.Reduced (u * v)),
          (CofinalPrivateScreenDebitCm.missing rh cg I draws).depth ≤ before) →
        (∀ y, ((pfx y).bind fun a =>
          (eligibleJobFailed (jobOf y a)).bind fun b => .done (b = true)).depth ≤ before + fresh) →
        (∀ y a j, jobOf y a = some j → EligiblePaidUnbounded j) →
        (1 / 4 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * IntegerInputScales.H (u * v)) ≤
          PrivateVirtualUniform.prob admit →
        PrivateVirtualUniform.prob
          (fun x => admit x ∧ cascadeFaultOf rh cg pfx jobOf x) ≤
          Wave3GConstantBatch.phasePrice .cascade * PrivateVirtualUniform.prob admit := by
  have hgap : (ζ : ℝ) / 32 < 1 := by
    have h1 : (ζ : ℝ) / 32 ≤ (1 / 4000) / 32 := by
      exact div_le_div_of_nonneg_right zSmall (by norm_num)
    have h2 : (1 / 4000 : ℝ) / 32 < 1 := by norm_num
    linarith
  filter_upwards [Wave3GScreenAndPoolLossCm.screen_missing_relative rh cg bp zp zSmall rawSmall,
    CofinalMainCappedPrefixChanceCm.finite,
    CofinalRelativeLossCm.restricted 1 (1 / 20) (1 / 4) ((ζ : ℝ) / 32) 1
      (by norm_num) (by norm_num) hgap]
    with N hmiss hcap hrel
  intro u v _ _ _ hN k before fresh A pfx jobOf admit hmissDepth hpfxDepth hpaid hfloor
  subst hN
  -- The first disjunct: screen-missing event
  have hfirst : PrivateVirtualUniform.prob
      (fun x : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) =>
        admit x ∧ CofinalIdealWinningFloorCm.readEvent
          (CofinalPrivateScreenDebitCm.missing rh cg
            (KalaiCompositeRow.classEquiv.symm x.1)
            (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i)))
          (fun flag => flag = true) (List.ofFn x.2.2)) ≤
      (1 / 20 : ℝ) * PrivateVirtualUniform.prob admit := by
    have hm := hmiss u v rfl before fresh admit hmissDepth hfloor
    have hpos_adm : 0 ≤ PrivateVirtualUniform.prob admit :=
      (mul_nonneg (by norm_num) (Real.exp_pos _).le).trans hfloor
    linarith
  -- The second disjunct: eligible-job failure event
  let secondDisjunct : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) → Prop :=
    fun x => CofinalIdealWinningFloorCm.readEvent
      ((pfx (x.1, x.2.1)).bind fun a =>
        (eligibleJobFailed (jobOf (x.1, x.2.1) a)).bind fun b => .done (b = true))
      (fun p => p) (List.ofFn x.2.2)
  have hsecond : PrivateVirtualUniform.prob secondDisjunct ≤
      1 * Real.exp (-1 * IntegerInputScales.H (u * v)) := by
    have hstage := Wave3GConcreteReaderFubiniCm.unconditional_stage_seeded
      (E := Classes u v) (A := A) (B := Bool)
      (n := raw (u * v) Bpriv ζ) (fuel := before + fresh)
      pfx (fun y a => eligibleJobFailed (jobOf y a))
      (fun y a b => b = true)
      (fun _ => True) secondDisjunct
      (Real.exp (-1 * IntegerInputScales.H (u * v)))
      (fun y => hpfxDepth y)
      (fun x _ hx => hx)
      ?_
    · simpa using hstage
    · intro y a
      cases h : jobOf y a with
      | none =>
        rw [mean_eligibleJobFailed_none]
        exact (Real.exp_pos _).le
      | some job =>
        rw [mean_eligibleJobFailed_some]
        have hpaid' := hpaid y a job h
        have hcap' := hcap (k := k) job.plan job.setting job.lo job.hi job.start job.rows
          job.eligible job.reader.depth hpaid'.card hpaid'.fit hpaid'.sound hpaid'.good le_rfl
        have hread := CofinalIdealWinningFloorCm.read_mass job.reader
          (fun rs => 0 < CofinalMainCappedPrefixDebitCm.charged job.eligible job.rows rs)
          job.reader.depth le_rfl
        dsimp only [Wave3GScreenAndPoolLossCm.EligibleJob.reader] at hread ⊢
        rw [← hread, show (-1 : ℝ) * IntegerInputScales.H (u * v) = -IntegerInputScales.H (u * v) by ring]
        exact hcap'
  have hsecondRel : PrivateVirtualUniform.prob
      (fun x => admit x ∧ secondDisjunct x) ≤ (1 / 20 : ℝ) * PrivateVirtualUniform.prob admit := by
    refine hrel (Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh)) admit
      secondDisjunct hfloor ?_
    simpa using hsecond
  -- Combine the two disjuncts
  have hsub : (fun x => admit x ∧ cascadeFaultOf rh cg pfx jobOf x) ≤
      fun x => (admit x ∧ CofinalIdealWinningFloorCm.readEvent
        (CofinalPrivateScreenDebitCm.missing rh cg
          (KalaiCompositeRow.classEquiv.symm x.1)
          (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i)))
        (fun flag => flag = true) (List.ofFn x.2.2)) ∨
        (admit x ∧ secondDisjunct x) := by
    intro x hx
    rcases hx.2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨hx.1, h⟩
  have hmono := prob_mono hsub
  have hor := prob_or
    (fun x => admit x ∧ CofinalIdealWinningFloorCm.readEvent
      (CofinalPrivateScreenDebitCm.missing rh cg
        (KalaiCompositeRow.classEquiv.symm x.1)
        (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i)))
      (fun flag => flag = true) (List.ofFn x.2.2))
    (fun x => admit x ∧ secondDisjunct x)
  have hsum : PrivateVirtualUniform.prob
      (fun x => admit x ∧ cascadeFaultOf rh cg pfx jobOf x) ≤
      (1 / 20 : ℝ) * PrivateVirtualUniform.prob admit +
        (1 / 20 : ℝ) * PrivateVirtualUniform.prob admit := by
    calc
      _ ≤ PrivateVirtualUniform.prob
            (fun x => (admit x ∧ CofinalIdealWinningFloorCm.readEvent
              (CofinalPrivateScreenDebitCm.missing rh cg
                (KalaiCompositeRow.classEquiv.symm x.1)
                (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i)))
              (fun flag => flag = true) (List.ofFn x.2.2)) ∨
              (admit x ∧ secondDisjunct x)) := hmono
      _ ≤ PrivateVirtualUniform.prob
            (fun x => admit x ∧ CofinalIdealWinningFloorCm.readEvent
              (CofinalPrivateScreenDebitCm.missing rh cg
                (KalaiCompositeRow.classEquiv.symm x.1)
                (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i)))
              (fun flag => flag = true) (List.ofFn x.2.2)) +
          PrivateVirtualUniform.prob (fun x => admit x ∧ secondDisjunct x) := hor
      _ ≤ _ := add_le_add hfirst hsecondRel
  have hprice : Wave3GConstantBatch.phasePrice .cascade = 1 / 10 := by
    simp [Wave3GConstantBatch.phasePrice]
  rw [hprice]
  calc
    _ ≤ (1 / 20 : ℝ) * PrivateVirtualUniform.prob admit +
          (1 / 20 : ℝ) * PrivateVirtualUniform.prob admit := hsum
    _ = (1 / 10 : ℝ) * PrivateVirtualUniform.prob admit := by ring

/-! ### 7. Deterministic unpacking of `¬ cascadeFaultOf` -/

theorem not_cascadeFaultOf_unpack
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] (pos : 0 < u * v)
    {Bpriv ζ : ℚ} {k before fresh : ℕ} {A : Type}
    (mask : Wave3GPrivateTenMask.Mask (u * v))
    (pfx : KalaiCompositeRow.Classes u v ×
      (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) → KalaiCompositeRow.Classes u v) →
      FairStoppedSuffix.Reader A)
    (jobOf : KalaiCompositeRow.Classes u v ×
      (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) → KalaiCompositeRow.Classes u v) →
      A → Option (Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k))
    (x : CofinalIdealWinningFloorCm.Seeded (KalaiCompositeRow.Classes u v)
      (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) (before + fresh))
    (hnot : ¬ cascadeFaultOf rh cg pfx jobOf x)
    (hmissDepth : (CofinalPrivateScreenDebitCm.missing rh cg
      (KalaiCompositeRow.classEquiv.symm x.1)
      (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i))).depth ≤ before + fresh)
    (hA : CofinalPrivateHistoryPlanCm.History) (afterA : List Bool)
    (hcomp : (CofinalIdealPrivatePrefixCm.screens rh cg
      (KalaiCompositeRow.classEquiv.symm x.1)
      (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i))
      CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (.complete hA, afterA))
    (hupper : CofinalPrivateFullQuotaOversampleCm.predicted
      (KalaiCompositeRow.classEquiv.symm x.1)
      (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i)) ≤
      CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) Bpriv ζ)
    (a : A) (mid : List Bool)
    (hpfx : (pfx (x.1, x.2.1)).read (List.ofFn x.2.2) = some (a, mid))
    (job : Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k)
    (hjob : jobOf (x.1, x.2.1) a = some job)
    (rs : List BitXCode.T) (rest : List Bool)
    (hread : job.reader.read mid = some (rs, rest)) :
    (hA.rows.take (CofinalPrivateFullQuotaOversampleCm.ceiling (u * v) Bpriv ζ) = hA.rows ∧
      CofinalPrivateScreenCaptureCm.count mask
        (KalaiCompositeRow.classEquiv.symm x.1)
        (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i)) ≤
        CofinalPrivateOversampleEligibleCm.tally mask hA.rows) ∧
    CofinalMainCappedPrefixDebitCm.charged job.eligible job.rows rs = 0 := by
  -- Step 1: the missing reader completes on the full word
  have hlen : (List.ofFn x.2.2).length = before + fresh := by simp
  obtain ⟨b, used, rem, hsplit, hused, hmissRead⟩ :=
    Wave3GConcreteReaderFubiniCm.reader_read_complete
      (CofinalPrivateScreenDebitCm.missing rh cg
        (KalaiCompositeRow.classEquiv.symm x.1)
        (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i)))
      (List.ofFn x.2.2) (by omega)
  have hb : b = false := by
    by_contra hbne
    have hbtrue : b = true := by cases b <;> simp_all
    apply hnot
    refine Or.inl ?_
    exact ⟨b, rem, hmissRead, hbtrue⟩
  subst hb
  -- Step 2: apply `preserved`
  have hpres := CofinalPrivateOversampleEligibleCm.preserved rh cg pos Bpriv ζ mask
    (KalaiCompositeRow.classEquiv.symm x.1)
    (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i))
    hA hcomp hmissRead hupper
  obtain ⟨htake, hcount⟩ := hpres
  refine ⟨⟨htake, ?_⟩, ?_⟩
  · rwa [htake] at hcount
  -- Step 3: the eligible-job failure reader does not fire
  · have hnotfail : ¬ (0 < CofinalMainCappedPrefixDebitCm.charged job.eligible job.rows rs) := by
      intro hpos
      apply hnot
      refine Or.inr ?_
      refine ⟨true, rest, ?_, rfl⟩
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      refine ⟨a, mid, hpfx, ?_⟩
      rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff]
      refine ⟨true, rest, ?_, rfl⟩
      simp only [eligibleJobFailed, hjob, Reader.execute_bind, hread, Reader.read, decide_eq_true hpos]
    have hnonneg := charged_nonneg job.eligible job.rows rs
    linarith

end Wave3GConcreteCascadePhaseClosedCm

#print axioms Wave3GConcreteCascadePhaseClosedCm.eligibleJobFailed
#print axioms Wave3GConcreteCascadePhaseClosedCm.EligiblePaidUnbounded
#print axioms Wave3GConcreteCascadePhaseClosedCm.cascadeFaultOf
#print axioms Wave3GConcreteCascadePhaseClosedCm.cascade_unconditional_eventual
#print axioms Wave3GConcreteCascadePhaseClosedCm.not_cascadeFaultOf_unpack
