/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenScanOverheadCm
import all ConfigurablePrivateScreensCm

@[expose] public section

/-! Recover the visited prefix from a charged physical scan and bound
its exact work by the visited report budgets and local tape work. -/
noncomputable section
namespace TenScreenLocalClockCm

open BitTape
open BitYFeasible (Small)
open MainPrivateScreenReports (State)
open ConfigurablePrivateScreensCm (Window Charged packet answer finishPrice visitPrice reportPrice advance)
open TenScreenNumericCm (window)

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 2600000

private structure Close where
  N : ℕ
  a : ℕ
  fit : a ≤ N
  s : State a

private theorem finish_small : Small (fun v : Close => v.N.size) (fun v => finishPrice v.N v.s + 2) := by
  have start := TenScreenScanOverheadCm.packet_small Close.N Close.s Close.fit (fun _ => []) (fun _ => List.nil_sublist _)
  have ending : Small (fun v : Close => v.N.size) (fun v =>
      TreeIO.width (answer (if v.s.remaining = 1 then some v.s else none))) :=
    ((TenScreenScanOverheadCm.state_small Close.N Close.s Close.fit).add (.const 4)).mono fun v => by
      by_cases done : v.s.remaining = 1
      · simp only [done, ite_true, answer, BitYScreen.stateTree, TreeIO.pair_width]
        have w : TreeIO.width (.bit true) ≤ 3 := by decide
        omega
      · simp only [ite_eq_right done, answer, TreeIO.nil_width]
        omega
  have empty : Small (fun v : Close => v.N.size) (fun _ => TreeIO.width .nil) := Small.const 1
  have h := Suspend.overhead_small (a := fun _ : Close => false) (b := fun _ => false)
    ConfigurablePrivateScreensCm.prepareCode ConfigurablePrivateScreensCm.commitCode
    start empty empty ending (Small.const 20) (Small.const 220)
  exact (h.add (.const 2)).mono fun v => by unfold finishPrice Suspend.roundFee Suspend.overhead; omega

theorem local_exponent : ∃ d : ℕ,
    (∀ {N a : ℕ} (_fit : a ≤ N) (s : State a), finishPrice N s + 2 ≤ (N.size + 2)^d) ∧
    (∀ {N a : ℕ} (_pos : 0 < N) (_fit : a ≤ N) (s : State a) (i : Fin 10)
      (tail : List Window) (_mounted : (window N i :: tail).Sublist (List.ofFn (window N)))
      (report : SmallPart.Tree s.remaining) (_shape : ScreenReport.shape report),
      visitPrice N s (window N i) tail report + 2 ≤
        reportPrice N s.remaining (window N i) + (N.size + 2)^d) := by
  obtain ⟨f, hf⟩ := finish_small
  obtain ⟨v, hv⟩ := TenScreenScanOverheadCm.visit_overhead
  refine ⟨max f v, ?_, ?_⟩
  · intro N a fit s
    exact (hf ⟨N, a, fit, s⟩).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  · intro N a pos fit s i tail mounted report shape
    exact (hv pos fit s i tail mounted report shape).trans
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) (le_max_right _ _)) _)

end TenScreenLocalClockCm

#print axioms TenScreenLocalClockCm.local_exponent
