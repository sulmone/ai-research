/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSetupLossCm
public import Wave3GAuxOneSlotAndProbeCm
public import Wave3GConstantBatch

@[expose] public section

noncomputable section
namespace Wave3GConcretePhase1SetupCm

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8500000

open BitTape FairStoppedSuffix FairStoppedSuffix.Reader
open PrivateVirtualUniform (prob prob_mono prob_prod prob_equiv prob_false prob_or indicator)
open CofinalIdealWinningFloorCm (Seeded Word readEvent read_mass)
open scoped Classical BigOperators

/-! ### Part 1: single setup sub-event wrapper -/

/-- Thin wrapper around `Wave3GSetupLossCm.conditional_stage_seeded` for a single
setup sub-event `stageFault` whose conditional mean is bounded by `price`. -/
theorem stage_prob_bound {E A B : Type} [Fintype E] [Nonempty E] {n fuel : ℕ}
    (before : E × (Fin n → E) → FairStoppedSuffix.Reader A)
    (step : E × (Fin n → E) → A → FairStoppedSuffix.Reader B)
    (admitA : E × (Fin n → E) → A → Prop)
    (badB : E × (Fin n → E) → A → B → Prop)
    (admit stageFault : CofinalIdealWinningFloorCm.Seeded E n fuel → Prop)
    (price : ℝ) (hprice : 0 ≤ price)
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
      (step y a).mean (fun b => PrivateVirtualUniform.indicator (badB y a b)) ≤ price) :
    PrivateVirtualUniform.prob (fun x => admit x ∧ stageFault x) ≤
      price * PrivateVirtualUniform.prob admit :=
  Wave3GSetupLossCm.conditional_stage_seeded before step admitA badB admit stageFault
    price hprice beforeFits combinedFits admitCover faultCover paid

/-! ### Part 2: six-part setup union bound -/

/-- Package the six-part `.setup` phase bound from the six individual
`conditional_stage_seeded` bounds and the covering hypothesis. -/
theorem setup_six_part_bound {E : Type} [Fintype E] [Nonempty E] {n fuel : ℕ}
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
  Wave3GSetupLossCm.setup_relative admit setupFault eMainPool eMainProbe eGroupedPool
    eGroupedProbe eWidePool eWideProbe hCover h1 h2 h3 h4 h5 h6

end Wave3GConcretePhase1SetupCm

#print axioms Wave3GConcretePhase1SetupCm.stage_prob_bound
#print axioms Wave3GConcretePhase1SetupCm.setup_six_part_bound
