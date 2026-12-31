/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideEnumeratedContextPlanCm
public import CofinalCommonBaseCm
public import FreshAuxAfterMainCm
public import EnumeratedClosureCm
public import MainPrivatePlanCm
public import PlannedCompactSetupCm
public import PrivateThenSetupCm
import all PrivateThenSetupCm
import all PlannedCompactSetupCm

@[expose] public section

/-! Both entry stages decode the same augmented index. The width
coefficients and private and narrow settings keep their existing ports. -/
noncomputable section
namespace WideEnumeratedCofinalPlanCm

open BitTape BitXCode Filter
open FixedCofinalParametersCm (Parameters)
open WideEnumeratedContextPlanCm (attach attachPlan selectedRates)
open FreshAuxAfterMainCm (saved)

set_option maxRecDepth 35000
set_option maxHeartbeats 7900000

def rates (p : Parameters) (reserve : ℚ) :=
  selectedRates (CofinalCommonBaseCm.query p 1 (by decide)).main reserve

def query (p : Parameters) (reserve : ℚ) (N : ℕ) (positive : 0<N) :=
  attachPlan (CofinalCommonBaseCm.query p N positive) (rates p reserve)

def plan (p : Parameters) (reserve : ℚ) : T :=
  PlannedCompactSetupCm.schedulePlan (query p reserve 1 (by decide)).main

def index (p : Parameters) (reserve : ℚ) (padding : ℕ) :=
  EnumeratedScheduleCm.index (plan p reserve) padding

theorem main_query (p : Parameters) (reserve : ℚ) (N : ℕ) (positive : 0<N) :
    (query p reserve N positive).main=
      attach (CofinalCommonBaseCm.query p N positive).main (rates p reserve) := by rfl

theorem literal (p : Parameters) (reserve : ℚ) (N : ℕ) (positive : 0<N) :
    PlannedCompactSetupCm.schedulePlan (query p reserve N positive).main=plan p reserve := by rfl

theorem tape (p : Parameters) (reserve : ℚ) (N : ℕ) (positive : 0<N) :
    ProbePlanNumbersCm.saved (query p reserve N positive).main=
      EnumeratedScheduleCm.packet N (plan p reserve) := by rfl

theorem entry_index (p : Parameters) (reserve : ℚ) (N : ℕ) (positive : 0<N) (padding : ℕ) :
    let a := query p reserve N positive
    PlannedCompactSetupCm.index a.main padding=index p reserve padding ∧
    MainPrivatePlanCm.index a.privateQuery a.tail padding=index p reserve padding := by
  exact ⟨rfl, rfl⟩

theorem private_plan (p : Parameters) (reserve : ℚ) (N : ℕ) (positive : 0<N) :
    let a := query p reserve N positive
    PlannedPrivateEntryCm.plan a.privateQuery a.main.knobs.tail
      (PrivateThenSetupCm.probeCutoff a.main.a a.main.b) a.tail=plan p reserve := by rfl

theorem main_width (p : Parameters) (reserve : ℚ) (N : ℕ) (positive : 0<N) :
    (query p reserve N positive).main.tail.right.left=
      .pair (num p.base.numerator) (.pair (num p.base.denominator)
        (.pair .nil (WideEnumeratedContextPlanCm.table (rates p reserve)).tree)) := by rfl

theorem selected (p : Parameters) (reserve : ℚ) (N : ℕ) (positive : 0<N) :
    selectedRates (query p reserve N positive).main reserve=rates p reserve := by rfl

theorem wide_geometry (p : Parameters) (reserve : ℚ) (N : ℕ) (positive : 0<N) :
    let q := (query p reserve N positive).main
    let r := rates p reserve
    CofinalWideNumericCm.degree q=ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate r.base) N ∧
    CofinalWideNumericCm.height q=AuxiliaryPrintedScales.height (RetimedWideGeometryCm.degreeRate r.base) N ∧
    CofinalWideNumericCm.base q=WideAuxNumericScheduleCm.algebraicBase r N := by
  intro q r
  have room : 3*q.a≤4*q.b := by
    change 3*p.base.numerator≤4*p.base.denominator
    have bound := p.baseBound
    omega
  exact CofinalWideNumericCm.geometry q room

theorem decoder (p : Parameters) (reserve : ℚ) (N : ℕ) (positive : 0<N) (padding budget : ℕ) :
    let j := BitYBatch.pack (index p reserve padding) budget
    ∃ work, EnumeratedScheduleCm.block.Exec (Compact.source N j budget)
      (FreshSetupBootCm.configured N j budget
        (ProbePlanNumbersCm.saved (query p reserve N positive).main)) work := by
  intro j
  rw [tape p reserve N positive]
  exact EnumeratedScheduleCm.exec N (plan p reserve) padding budget budget

theorem cofinal (p : Parameters) (reserve : ℚ) :
    Tendsto (index p reserve) atTop atTop := EnumeratedClosureCm.index_tendsto (plan p reserve)

theorem late (p : Parameters) (reserve : ℚ) {P : ℕ→Prop} (slack : ℝ) (positive : 0<slack)
    (priced : ∀ᶠ padding : ℕ in atTop,P (index p reserve padding)) :
    ∃ k : ℕ,0<k ∧ (BitYCutoffCm.coefficient k:ℝ)<2*Coppersmith.b_copp+slack/4 ∧ P k :=
  EnumeratedClosureCm.late (plan p reserve) slack positive priced

/-- Both launches use `index p reserve padding`. The plan on the output
port is the one physically retained by Main setup. -/
theorem main_reached (p : Parameters) (reserve : ℚ) (N : ℕ) (positive : 0<N) (padding : ℕ)
    {prior : Store PrivateThenSetupCm.Private Cell} {final : Store FreshSetupEntryCm.Tape Cell}
    {w : Stream} {privateBits setupBits : List Bool} {privateWork setupWork : ℕ}
    (collect : let a := query p reserve N positive
      PlannedPrivateEntryCm.block.Exec
        (PlannedPrivateEntryCm.start a.privateQuery a.main.knobs.tail
          (PrivateThenSetupCm.probeCutoff a.main.a a.main.b) a.tail padding)
        prior privateBits privateWork)
    (ordinary : PrivateEarlyDispatchCm.found (peek prior)=false)
    (complete : NumericPrivateEntryCm.completed (peek prior)=true)
    (original : ∀ i,prior (PlannedPrivateEntryCm.compactPort i)=BoundedBatchCm.input N (index p reserve padding) i)
    (openMain : let q := (query p reserve N positive).main
      PlannedCompactSetupCm.block.Exec (PlannedCompactSetupCm.begin q padding)
        (PlannedCompactSetupCm.store final (ProbeSourceMountCm.saved q) (ProbeSourceMountCm.finish q))
        setupBits setupWork)
    (first : Draw.Covers w 0 privateBits) (second : Draw.Covers (Fair.drop privateBits.length w) 0 setupBits) :
    ∃ out, PrivateThenSetupCm.mainBlock.Exec (PrivateThenSetupCm.input N (index p reserve padding))
      out (privateBits++setupBits) (privateWork+1+(setupWork+2)) ∧
      Draw.Covers w 0 (privateBits++setupBits) ∧
      out saved=TreeIO.tape (EnumeratedScheduleCm.packet N (plan p reserve)) ∧
      ∀ i,out (FreshAuxAfterMainCm.original i)=final (.inl (.inl i)) := by
  let a := query p reserve N positive
  let q := a.main
  obtain ⟨run,covers,seen⟩ := PrivateThenSetupCm.continued PlannedCompactSetupCm.block
    a.privateQuery q.knobs q.a q.b q.denominator q.bounded a.tail padding
    collect ordinary complete original openMain first second
  exact ⟨_,run,covers,seen (.inr (.inl ())),fun i=>seen (.inl (.inl (.inl i)))⟩

end WideEnumeratedCofinalPlanCm

#print axioms WideEnumeratedCofinalPlanCm.decoder
#print axioms WideEnumeratedCofinalPlanCm.main_reached
