/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenGatePriceCm
public import TenScreenVisitChargeCm

@[expose] public section

/-! Recover the visited prefix from a charged physical scan and price
those reports and local laps. -/
noncomputable section
namespace TenScreenTracePriceCm

open BitTape
open MainPrivateScreenReports (State)
open ConfigurablePrivateScreensCm (Window Charged finishPrice visitPrice reportPrice)
open TenScreenNumericCm (window)
open TenScreenVisitChargeCm (Opened)

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 430000

private theorem prefix_bound {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {N a : ℕ}
    (fee : Window → ℕ) (overhead : ℕ) (plan : List Window)
    (finish : ∀ (s : State a), finishPrice N s + 2 ≤ overhead)
    (visit : ∀ (s : State a) (j : Window) (tail : List Window),
      (j :: tail).Sublist plan →
      ∀ {coins mid : List Bool} {r : SmallPart.Tree s.remaining},
        ScreenReport.readGate rh grh true (j.job N s.remaining) s.remaining_pos coins = some (r, mid) →
        visitPrice N s j tail r + 2 ≤ fee j + overhead)
    {windows : List Window} (mounted : windows.Sublist plan)
    {s : State a} {coins tail : List Bool} {out : Option (State a)} {work : ℕ}
    (charged : Charged rh grh N windows s coins out tail work) :
    ∃ n, n ≤ windows.length ∧ (∀ i : ℕ, i < n → Opened rh grh N windows s coins i) ∧
      work ≤ ((windows.take n).map fee).sum + (n+1)*overhead := by
  induction charged with
  | finish s coins =>
    exact ⟨0, Nat.zero_le _, by omega, by simpa using finish s⟩
  | @rejected s j rest coins tail report read fail =>
    refine ⟨1, by simp, ?_, ?_⟩
    · intro i earlier
      have eq : i = 0 := by omega
      subst i
      exact .here read
    · have h := visit s j rest mounted read
      simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero]
      omega
  | @next s j rest coins mid tail out work report read pass later ih =>
    have tailMounted := (List.sublist_cons_self j rest).trans mounted
    obtain ⟨n, len, traced, paid⟩ := ih tailMounted
    refine ⟨n+1, by simpa using len, ?_, ?_⟩
    · intro i earlier
      cases i with
      | zero => exact .here read
      | succ i => exact .later read pass (traced i (Nat.lt_of_succ_lt_succ earlier))
    · have h := visit s j rest mounted read
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_mul]
      rw [Nat.add_mul] at paid
      omega

private def windowFee (N : ℕ) (j : Window) : ℕ :=
  (6 * N.size + 4) ^ ScreenReport.degree *
    (LateInternalGatePrices.genus j.base + LateInternalGatePrices.elliptic j.target + 1)

private theorem fee_eq (N : ℕ) (i : Fin 10) :
    windowFee N (window N i) = TenScreenGatePriceCm.reportCap N i := rfl

/-- The charged controller opens a literal prefix of its ten schedule
records. Its work is bounded by those report budgets plus one
polynomial allowance per lap. -/
theorem trace_bound {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {N a : ℕ} (pos : 0 < N) (fit : a ≤ N)
    (d : ℕ) (finish : ∀ (s : State a), finishPrice N s + 2 ≤ (N.size + 2)^d)
    (visit : ∀ (s : State a) (i : Fin 10) (tail : List Window),
      (window N i :: tail).Sublist (List.ofFn (window N)) →
      ∀ (r : SmallPart.Tree s.remaining), ScreenReport.shape r →
        visitPrice N s (window N i) tail r + 2 ≤
          reportPrice N s.remaining (window N i) + (N.size + 2)^d)
    (js : List (Fin 10)) (mounted : (js.map (window N)).Sublist (List.ofFn (window N)))
    {s : State a} {coins tail : List Bool} {out : Option (State a)} {work : ℕ}
    (charged : Charged rh grh N (js.map (window N)) s coins out tail work) :
    ∃ n, n ≤ js.length ∧ (∀ i : ℕ, i < n → Opened rh grh N (js.map (window N)) s coins i) ∧
      work ≤ ((js.take n).map (TenScreenGatePriceCm.reportCap N)).sum + (n+1)*(N.size+2)^d := by
  have price (s : State a) (w : Window) (suffix : List Window)
      (inPlan : (w :: suffix).Sublist (List.ofFn (window N)))
      {coins mid : List Bool} {r : SmallPart.Tree s.remaining}
      (read : ScreenReport.readGate rh grh true (w.job N s.remaining) s.remaining_pos coins = some (r, mid)) :
      visitPrice N s w suffix r + 2 ≤ windowFee N w + (N.size + 2)^d := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (inPlan.subset List.mem_cons_self)
    have remaining := (BitYScreen.limits s).2.2.trans fit
    obtain ⟨shape, _, _, _⟩ := ScreenReport.gate_spec rh grh true ((window N i).job N s.remaining)
      (Nat.size_pos.mpr pos) s.remaining_pos remaining read
    rw [fee_eq]
    exact (visit s i suffix inPlan r shape).trans
      (Nat.add_le_add_right (TenScreenGatePriceCm.report_le pos remaining i) _)
  have h := prefix_bound (windowFee N) ((N.size+2)^d) (List.ofFn (window N)) finish price mounted charged
  simpa only [List.length_map, ← List.map_take, List.map_map, Function.comp_def, fee_eq] using h

end TenScreenTracePriceCm

#print axioms TenScreenTracePriceCm.trace_bound
