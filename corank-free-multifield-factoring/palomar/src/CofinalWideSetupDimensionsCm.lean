/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideResidentGeometryCm
public import WideEnumeratedCofinalPlanCm
public import WideDirectStampCm
public import RetimedWideExecutionArithmeticCm

@[expose] public section

/-! The cofinal setup numerals and the reached resident row agree on
field degree, height, modulus and physical stamp widths. -/
noncomputable section
namespace CofinalWideSetupDimensionsCm

open Filter BitTape BitYBackend
open CofinalWideResidentGeometryCm (Reached resident)
open FixedCofinalParametersCm (Parameters)
open RetimedWideGeometryCm (degreeRate)
open WideEnumeratedCofinalPlanCm (query rates)
open WideAuxJobInputCm (origin)
open BitTape.Public (Field)

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 4400000

theorem dimensions (p : Parameters) (reserve : ℚ) {N : ℕ} (z : Reached N) (positive : 0<N)
    (level : z.input.row.n=CofinalWideNumericCm.level (query p reserve N positive).main)
    (height : z.input.row.height=CofinalWideNumericCm.height (query p reserve N positive).main) :
    (resident z).d=ActualFieldDegree.degree (degreeRate (rates p reserve).base) N ∧
    (resident z).S.height=AuxiliaryPrintedScales.height (degreeRate (rates p reserve).base) N := by
  have dn : (resident z).d=z.input.row.n+2 := by
    obtain ⟨x,same⟩ := z
    cases same
    rfl
  have hn : (resident z).S.height=z.input.row.height := by
    obtain ⟨x,same⟩ := z
    cases same
    rfl
  obtain ⟨degree,heightEq,_⟩ := WideEnumeratedCofinalPlanCm.wide_geometry p reserve N positive
  have atLeast := (ActualFieldDegree.rounding (ActualFieldDegree.target (degreeRate (rates p reserve).base) N)).2.1
  have room : 2 ≤ CofinalWideNumericCm.degree (query p reserve N positive).main := by
    rw [degree]
    exact (by decide : 2≤3).trans atLeast
  exact ⟨by rw [dn,level,CofinalWideNumericCm.level,Nat.sub_add_cancel room,degree],hn.trans (height.trans heightEq)⟩

theorem height_rate {X : ℕ → Type} (r : WideAuxNumericScheduleCm.Rates) (z : ∀ N,X N→Reached N)
    (height : ∀ᶠ N : ℕ in atTop,∀ x,
      (z N x).input.row.height=AuxiliaryPrintedScales.height (degreeRate r.base) N) :
    Rate 0 (fun N x=>(z N x).input.row.height.size) := by
  apply (Rate.bits (X:=X)).mono
  filter_upwards [height,eventually_gt_atTop (0:ℕ)] with N attained positive
  intro x
  rw [attained x]
  exact Nat.size_le_size (RetimedWideExecutionArithmeticCm.heightLe (degreeRate r.base) positive)

theorem stamp_rates {X : ℕ → Type} {a : ℝ} (z : ∀ N,X N→Reached N) (count : Cost X)
    (privateCount : Rate a count)
    (slot : ∀ᶠ N : ℕ in atTop,∀ x,(z N x).input.row.occurrence=1)
    (stamp : ∀ᶠ N : ℕ in atTop,∀ x,(z N x).input.row.ordinal=origin (count N x) N) :
    Rate 0 (fun N x=>(z N x).input.row.occurrence.size) ∧
    Rate 0 (fun N x=>(z N x).input.row.ordinal.size) := by
  refine ⟨(Rate.c 1).mono (slot.mono fun N h x=>by rw [h x]; decide),?_⟩
  apply ((privateCount.size.add (Rate.bits (X:=X))).add (Rate.c 2)).mono
  filter_upwards [stamp] with N saved
  intro x
  rw [saved x]
  unfold origin
  have add := BitYArithmetic.size_add (count N x) (2*N)
  have twice : (2*N).size ≤ N.size+1 := by
    apply Nat.size_le.mpr
    rw [pow_succ]
    have h := Nat.lt_size_self N
    omega
  omega

end CofinalWideSetupDimensionsCm

#print axioms CofinalWideSetupDimensionsCm.dimensions
#print axioms CofinalWideSetupDimensionsCm.height_rate
#print axioms CofinalWideSetupDimensionsCm.stamp_rates
