/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenTracePriceCm
public import TenScreenLocalClockCm

@[expose] public section

/-! Sum charged numerical scans over the same array whose original
norms have the verified analytical prefix counts. -/
noncomputable section
namespace TenScreenArrayClockCm

open Finset
open KalaiClassLaw (Reduced)
open MainPrivateScreenReports (State)
open ConfigurablePrivateScreensCm (Charged)
open TenScreenNumericCm (window)
open TenScreenGatePriceCm (reportCap)
open TenScreenVisitChargeCm (Opened opened_implies_quotaForms)
open Wave3GPrivateTenCenteredPrefix (quotaForms)
open Wave3GPrivateTenCenteredVisit (before)
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2700000

private theorem sum_prefix (n : ℕ) (bound : n ≤ 10) (prices : Fin 10 → ℕ) :
    (((List.ofFn (fun i : Fin 10 => i)).take n).map prices).sum =
      ∑ i : Fin 10, if i.val < n then prices i else 0 := by
  interval_cases n <;> simp [Fin.sum_univ_succ, List.ofFn_succ]

/-- Every charged array of actual numerical scan traces is priced by
the analytical prefix counts on the original norms. The polynomial
term covers at most ten visits and one close and exit per row. -/
theorem finite_charge : ∃ d : ℕ, ∀ {N rows : ℕ}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (_pos : 0 < N)
    (norm : Fin rows → Reduced N) (_fit : ∀ t, (norm t).a ≤ N) (work : Fin rows → ℕ)
    (_run : ∀ t, ∃ (s : State (norm t).a) (coins : List Bool) (out : Option (State (norm t).a))
      (tail : List Bool), Charged rh grh N (List.ofFn (window N)) s coins out tail (work t)),
    (∑ t : Fin rows, (work t + 1)) ≤
      rows * (11 * (N.size + 2)^d + 1) + ∑ i : Fin 10,
        MainPrivateQuotaRun.count (fun z => z ∈ quotaForms N (before i)) norm * reportCap N i := by
  classical
  obtain ⟨d, finish, cost⟩ := TenScreenLocalClockCm.local_exponent
  refine ⟨d, ?_⟩
  intro N rows rh grh pos norm fit work run
  let js := List.ofFn (fun i : Fin 10 => i)
  have mapped : js.map (window N) = List.ofFn (window N) := by simp [js]
  have lens : js.length = 10 := List.length_ofFn
  have mount : (js.map (window N)).Sublist (List.ofFn (window N)) := by rw [mapped]
  have each (t : Fin rows) : ∃ n : ℕ, n ≤ 10 ∧
      (∀ i : Fin 10, i.val < n → norm t ∈ quotaForms N (before i)) ∧
      work t ≤ ((js.take n).map (reportCap N)).sum + (n+1)*(N.size+2)^d := by
    obtain ⟨s, coins, out, tail, paid⟩ := run t
    rw [← mapped] at paid
    obtain ⟨n, hn, opened, bill⟩ := TenScreenTracePriceCm.trace_bound pos (fit t) d
      (finish (fit t)) (fun s i suffix mounted r shape => cost pos (fit t) s i suffix mounted r shape)
      js mount paid
    rw [lens] at hn
    refine ⟨n, hn, ?_, bill⟩
    intro i reached
    have trace := opened i.val reached
    rw [mapped] at trace
    exact opened_implies_quotaForms pos (norm t) i s trace
  choose n len prior price using each
  let localFee := 11 * (N.size+2)^d + 1
  have point (t : Fin rows) : work t + 1 ≤
      localFee + ∑ i : Fin 10, (if norm t ∈ quotaForms N (before i) then reportCap N i else 0) := by
    have h := price t
    rw [sum_prefix _ (len t)] at h
    have localBound : (n t + 1) * (N.size + 2)^d ≤ 11 * (N.size+2)^d :=
      Nat.mul_le_mul_right _ (by have ht := len t; omega)
    have used : (∑ i : Fin 10, if i.val < n t then reportCap N i else 0) ≤
        ∑ i : Fin 10, if norm t ∈ quotaForms N (before i) then reportCap N i else 0 := by
      apply sum_le_sum
      intro i _
      by_cases earlier : i.val < n t
      · simp only [ite_eq_left earlier, ite_eq_left (prior t i earlier), le_refl]
      · simp only [ite_eq_right earlier, Nat.zero_le]
    unfold localFee
    omega
  calc
    _ ≤ ∑ t : Fin rows, (localFee +
        ∑ i : Fin 10, if norm t ∈ quotaForms N (before i) then reportCap N i else 0) :=
      sum_le_sum fun t _ => point t
    _ = _ := by
      rw [sum_add_distrib, sum_comm]
      have base : (∑ _t : Fin rows, localFee) = rows * localFee := by simp [sum_const]
      rw [base]
      congr 1
      apply sum_congr rfl
      intro i _
      unfold MainPrivateQuotaRun.count
      rw [sum_mul]
      apply sum_congr rfl
      intro t _
      unfold MainPrivateCounterReserve.debit
      split <;> simp_all

end TenScreenArrayClockCm

#print axioms TenScreenArrayClockCm.finite_charge
