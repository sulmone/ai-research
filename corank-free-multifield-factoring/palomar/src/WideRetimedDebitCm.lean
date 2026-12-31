/- SPDX-License-Identifier: Apache-2.0 -/
module

public import LateAuxiliarySourceSupply
public import Batteries.Tactic.OpenPrivate
import all LateAuxiliarySourceSupply

@[expose] public section

/-! Pool the marked child losses over a fixed-depth retimed wide
descent. The recurrence takes its losses from the reached readers. -/
noncomputable section
namespace WideRetimedDebitCm

open Filter Real IntegerInputScales
open LateAuxiliaryRowDebit (seed factor)
open LateAuxiliarySourceSupply (majorant)
open private price from LateAuxiliarySourceSupply
open scoped Topology

set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

theorem iteration (N : ℕ) (depth : ℕ) (mass : ℕ → ℝ) (zero : mass 0 ≤ 0)
    (recurrence : ∀ i < depth, mass (i+1) ≤
      (2*factor N)*(seed N + sqrt (mass i))) :
    mass depth ≤ majorant N depth := by
  have factorNonneg : 0 ≤ 2*factor N := by unfold factor; positivity
  induction depth with
  | zero => exact zero
  | succ d ih =>
    have less := ih (fun i hi => recurrence i (hi.trans_le (Nat.le_succ d)))
    have next := recurrence d (Nat.lt_succ_self d)
    exact next.trans (mul_le_mul_of_nonneg_left (add_le_add_right (sqrt_le_sqrt less) (seed N)) factorNonneg)

theorem eventual (depth : ℕ) {C : ℝ} (positive : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∀ mass : ℕ → ℝ, mass 0 ≤ 0 →
      (∀ i < depth+1, mass (i+1) ≤ (2*factor N)*(seed N + sqrt (mass i))) →
      mass (depth+1) ≤ (D N)^(-C) := by
  filter_upwards [price depth positive] with N ready
  intro mass empty step
  exact (iteration N (depth+1) mass empty step).trans (ready depth le_rfl).2

end WideRetimedDebitCm

#print axioms WideRetimedDebitCm.eventual
