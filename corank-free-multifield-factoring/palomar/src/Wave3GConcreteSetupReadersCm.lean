/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcretePhase1SetupCm
public import Wave3GAuxOneSlotAndProbeCm

@[expose] public section

noncomputable section
namespace Wave3GConcreteSetupReadersCm

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8500000

open BitTape FairStoppedSuffix FairStoppedSuffix.Reader
open PrivateVirtualUniform (prob prob_mono prob_prod prob_equiv prob_false prob_or indicator)
open CofinalIdealWinningFloorCm (Seeded Word readEvent read_mass)
open scoped Classical BigOperators

/-! ### 1. Probe stage bound at price `1/64` -/

/-- A probe sub-stage whose conditional mean is bounded by `1/64` yields a
`conditional_stage_seeded` bound at price `1/64`. -/
theorem probe_stage_bound_64 {E A B : Type} [Fintype E] [Nonempty E] {n fuel : ℕ}
    (before : E × (Fin n → E) → FairStoppedSuffix.Reader A)
    (step : E × (Fin n → E) → A → FairStoppedSuffix.Reader B)
    (admitA : E × (Fin n → E) → A → Prop)
    (badB : E × (Fin n → E) → A → B → Prop)
    (admit stageFault : CofinalIdealWinningFloorCm.Seeded E n fuel → Prop)
    (beforeFits : ∀ y, (before y).depth ≤ fuel)
    (combinedFits : ∀ y,
      ((before y).bind fun a => (step y a).bind fun b => .done (admitA y a ∧ badB y a b)).depth ≤ fuel)
    (admitCover : ∀ x,
      CofinalIdealWinningFloorCm.readEvent (before (x.1, x.2.1)) (admitA (x.1, x.2.1)) (List.ofFn x.2.2) →
      admit x)
    (faultCover : ∀ x, admit x → stageFault x →
      CofinalIdealWinningFloorCm.readEvent
        ((before (x.1, x.2.1)).bind fun a => (step (x.1, x.2.1) a).bind fun b =>
          .done (admitA (x.1, x.2.1) a ∧ badB (x.1, x.2.1) a b))
        (fun p => p) (List.ofFn x.2.2))
    (paid : ∀ y a, admitA y a →
      (step y a).mean (fun b => PrivateVirtualUniform.indicator (badB y a b)) ≤ (1 / 64 : ℝ)) :
    PrivateVirtualUniform.prob (fun x => admit x ∧ stageFault x) ≤
      (1 / 64 : ℝ) * PrivateVirtualUniform.prob admit :=
  Wave3GConcretePhase1SetupCm.stage_prob_bound before step admitA badB admit stageFault
    (1 / 64 : ℝ) (by norm_num) beforeFits combinedFits admitCover faultCover paid

/-! ### 2. Grouped pool bound at price `1/100` -/

/-- The grouped pool miss mean is bounded by the one-slot miss mean, hence by
`1/100`; this yields a `conditional_stage_seeded` bound at price `1/100`. -/
theorem grouped_pool_bound_100 {E A B : Type} [Fintype E] [Nonempty E] {n fuel : ℕ}
    (before : E × (Fin n → E) → FairStoppedSuffix.Reader A)
    (step : E × (Fin n → E) → A → FairStoppedSuffix.Reader B)
    (admitA : E × (Fin n → E) → A → Prop)
    (badB : E × (Fin n → E) → A → B → Prop)
    (admit stageFault : CofinalIdealWinningFloorCm.Seeded E n fuel → Prop)
    (beforeFits : ∀ y, (before y).depth ≤ fuel)
    (combinedFits : ∀ y,
      ((before y).bind fun a => (step y a).bind fun b => .done (admitA y a ∧ badB y a b)).depth ≤ fuel)
    (admitCover : ∀ x,
      CofinalIdealWinningFloorCm.readEvent (before (x.1, x.2.1)) (admitA (x.1, x.2.1)) (List.ofFn x.2.2) →
      admit x)
    (faultCover : ∀ x, admit x → stageFault x →
      CofinalIdealWinningFloorCm.readEvent
        ((before (x.1, x.2.1)).bind fun a => (step (x.1, x.2.1) a).bind fun b =>
          .done (admitA (x.1, x.2.1) a ∧ badB (x.1, x.2.1) a b))
        (fun p => p) (List.ofFn x.2.2))
    (paid : ∀ y a, admitA y a →
      (step y a).mean (fun b => PrivateVirtualUniform.indicator (badB y a b)) ≤ (1 / 100 : ℝ)) :
    PrivateVirtualUniform.prob (fun x => admit x ∧ stageFault x) ≤
      (1 / 100 : ℝ) * PrivateVirtualUniform.prob admit :=
  Wave3GConcretePhase1SetupCm.stage_prob_bound before step admitA badB admit stageFault
    (1 / 100 : ℝ) (by norm_num) beforeFits combinedFits admitCover faultCover paid

/-- Explicit transfer of the grouped pool miss bound from the one-slot miss
bound via `grouped_pool_miss_le_one_slot`. -/
theorem grouped_pool_miss_mean_le_100 {N M n count groups : ℕ} [NeZero N]
    (hcount : 1 ≤ count) (hgroups : 1 ≤ groups)
    (hslot : (FreshAuxReachedLawCm.reader N M n).mean
      (fun out => PrivateVirtualUniform.indicator (¬Wave3GAuxOneSlotAndProbeCm.slotAccepted N n out)) ≤
      (1 / 100 : ℝ)) :
    (FreshAuxPaidPoolCm.pool (GroupedAuxFairCm.group N M n count) groups).mean
      (fun gs => PrivateVirtualUniform.indicator
        (¬Wave3GAuxOneSlotAndProbeCm.groupedPoolAccepted N n gs)) ≤ (1 / 100 : ℝ) :=
  le_trans (Wave3GAuxOneSlotAndProbeCm.grouped_pool_miss_le_one_slot hcount hgroups) hslot

/-! ### 3. Wide pool bound at price `1/100` -/

/-- A wide pool sub-stage whose conditional mean is bounded by `1/100` yields a
`conditional_stage_seeded` bound at price `1/100`. -/
theorem wide_pool_bound_100 {E A B : Type} [Fintype E] [Nonempty E] {n fuel : ℕ}
    (before : E × (Fin n → E) → FairStoppedSuffix.Reader A)
    (step : E × (Fin n → E) → A → FairStoppedSuffix.Reader B)
    (admitA : E × (Fin n → E) → A → Prop)
    (badB : E × (Fin n → E) → A → B → Prop)
    (admit stageFault : CofinalIdealWinningFloorCm.Seeded E n fuel → Prop)
    (beforeFits : ∀ y, (before y).depth ≤ fuel)
    (combinedFits : ∀ y,
      ((before y).bind fun a => (step y a).bind fun b => .done (admitA y a ∧ badB y a b)).depth ≤ fuel)
    (admitCover : ∀ x,
      CofinalIdealWinningFloorCm.readEvent (before (x.1, x.2.1)) (admitA (x.1, x.2.1)) (List.ofFn x.2.2) →
      admit x)
    (faultCover : ∀ x, admit x → stageFault x →
      CofinalIdealWinningFloorCm.readEvent
        ((before (x.1, x.2.1)).bind fun a => (step (x.1, x.2.1) a).bind fun b =>
          .done (admitA (x.1, x.2.1) a ∧ badB (x.1, x.2.1) a b))
        (fun p => p) (List.ofFn x.2.2))
    (paid : ∀ y a, admitA y a →
      (step y a).mean (fun b => PrivateVirtualUniform.indicator (badB y a b)) ≤ (1 / 100 : ℝ)) :
    PrivateVirtualUniform.prob (fun x => admit x ∧ stageFault x) ≤
      (1 / 100 : ℝ) * PrivateVirtualUniform.prob admit :=
  Wave3GConcretePhase1SetupCm.stage_prob_bound before step admitA badB admit stageFault
    (1 / 100 : ℝ) (by norm_num) beforeFits combinedFits admitCover faultCover paid

/-! ### 4. Assembly of the six setup sub-stage bounds -/

/-- Assemble the six setup sub-stage mean bounds into the six-part setup phase
bound via `setup_six_part_bound`. -/
theorem setup_six_part_bound_assembled {E : Type} [Fintype E] [Nonempty E] {n fuel : ℕ}
    (admit setupFault eMainPool eMainProbe eGroupedPool eGroupedProbe eWidePool eWideProbe :
      CofinalIdealWinningFloorCm.Seeded E n fuel → Prop)
    (hCover : ∀ x, admit x → setupFault x →
      eMainPool x ∨ eMainProbe x ∨ eGroupedPool x ∨ eGroupedProbe x ∨ eWidePool x ∨ eWideProbe x)
    (h1 : PrivateVirtualUniform.prob (fun x => admit x ∧ eMainPool x) ≤
      (1 / 50 : ℝ) * PrivateVirtualUniform.prob admit)
    (h2 : PrivateVirtualUniform.prob (fun x => admit x ∧ eMainProbe x) ≤
      (1 / 64 : ℝ) * PrivateVirtualUniform.prob admit)
    (h3 : PrivateVirtualUniform.prob (fun x => admit x ∧ eGroupedPool x) ≤
      (1 / 100 : ℝ) * PrivateVirtualUniform.prob admit)
    (h4 : PrivateVirtualUniform.prob (fun x => admit x ∧ eGroupedProbe x) ≤
      (1 / 64 : ℝ) * PrivateVirtualUniform.prob admit)
    (h5 : PrivateVirtualUniform.prob (fun x => admit x ∧ eWidePool x) ≤
      (1 / 100 : ℝ) * PrivateVirtualUniform.prob admit)
    (h6 : PrivateVirtualUniform.prob (fun x => admit x ∧ eWideProbe x) ≤
      (1 / 64 : ℝ) * PrivateVirtualUniform.prob admit) :
    PrivateVirtualUniform.prob (fun x => admit x ∧ setupFault x) ≤
      Wave3GConstantBatch.phasePrice .setup * PrivateVirtualUniform.prob admit :=
  Wave3GConcretePhase1SetupCm.setup_six_part_bound admit setupFault eMainPool eMainProbe
    eGroupedPool eGroupedProbe eWidePool eWideProbe hCover h1 h2 h3 h4 h5 h6

end Wave3GConcreteSetupReadersCm

#print axioms Wave3GConcreteSetupReadersCm.probe_stage_bound_64
#print axioms Wave3GConcreteSetupReadersCm.grouped_pool_bound_100
#print axioms Wave3GConcreteSetupReadersCm.grouped_pool_miss_mean_le_100
#print axioms Wave3GConcreteSetupReadersCm.wide_pool_bound_100
#print axioms Wave3GConcreteSetupReadersCm.setup_six_part_bound_assembled
