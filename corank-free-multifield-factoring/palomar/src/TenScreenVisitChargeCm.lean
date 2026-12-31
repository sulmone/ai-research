/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TenScreenNumericSupplyCm
public import Wave3GPrivateTenCenteredVisit

@[expose] public section

/-! A reached numerical visit implies the earlier analytical quota
events on its original norm. This identifies the visit ceiling with
actual tape activity, without assuming safe reports. -/
noncomputable section
namespace TenScreenVisitChargeCm

open Finset
open MainPrivateScreenReports (State)
open ConfigurablePrivateScreensCm (Window advance)
open TenScreenNumericCm (window)
open TenScreenNumericSupplyCm (window_agree quota_agree)
open Wave3GPrivateTenCenteredVisit (before)
open Wave3GPrivateTenCenteredPrefix (quotaForms)
open BitTape.ScreenReport (readGate)

set_option autoImplicit false

variable {N a : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

inductive Opened (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) {a : ℕ} :
    List Window → State a → List Bool → ℕ → Prop where
  | here {j : Window} {rest : List Window} {s : State a} {coins tail : List Bool}
      {report : SmallPart.Tree s.remaining}
      (read : readGate rh grh true (j.job N s.remaining) s.remaining_pos coins = some (report, tail)) :
      Opened rh grh N (j :: rest) s coins 0
  | later {j : Window} {rest : List Window} {s : State a} {coins tail : List Bool}
      {report : SmallPart.Tree s.remaining} {i : ℕ}
      (read : readGate rh grh true (j.job N s.remaining) s.remaining_pos coins = some (report, tail))
      (pass : j.passed (advance s j.target report) = true)
      (following : Opened rh grh N rest (advance s j.target report) tail i) :
      Opened rh grh N (j :: rest) s coins (i + 1)

theorem Opened.earlier {windows : List Window} {s : State a} {coins : List Bool} {i : ℕ}
    (trace : Opened rh grh N windows s coins i) (k : ℕ) (prior : k < i) :
    ∃ w : Window, ∃ state : State a, windows[k]? = some w ∧ w.passed state = true := by
  induction trace generalizing k with
  | here => omega
  | @later j rest s coins tail report i read pass following ih =>
    cases k with
    | zero => exact ⟨j, advance s j.target report, rfl, pass⟩
    | succ k =>
      obtain ⟨w, state, found, ok⟩ := ih k (Nat.lt_of_succ_lt_succ prior)
      exact ⟨w, state, found, ok⟩

theorem pass_quota {N : ℕ} (pos : 0 < N) (i : Fin 10) (s : State a)
    (passed : (window N i).passed s = true) :
    Wave3GPrivateTenEntropy.count N i ≤ (Wave3GPrivateTenCenteredPrefix.window N a i).card := by
  unfold Window.passed at passed
  have count := of_decide_eq_true passed
  rw [quota_agree pos] at count
  refine count.trans (card_le_card ?_)
  intro p hp
  obtain ⟨existing, member⟩ := mem_filter.mp hp
  obtain ⟨prime, divides⟩ := s.prime_dvd existing
  exact mem_filter.mpr ⟨(window_agree pos prime i).mp member, divides⟩

/-- Before the actual tape opens screen i, its original norm has passed
every analytical quota in the preceding centered windows. -/
theorem opened_implies_quotaForms {N : ℕ} (pos : 0 < N) (z : KalaiClassLaw.Reduced N) (i : Fin 10)
    (s : State z.a) {coins : List Bool}
    (visit : Opened rh grh N (List.ofFn (window N)) s coins i.val) :
    z ∈ quotaForms N (before i) := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro k previous
  have prior : k < i := mem_Iio.mp previous
  obtain ⟨w, state, seen, passed⟩ := visit.earlier k.val prior
  have exactWindow : (List.ofFn (window N))[k.val]? = some (window N k) := by
    rw [List.getElem?_ofFn, dite_eq_left k.isLt]
  have eq : w = window N k := Option.some.inj (seen.symm.trans exactWindow)
  subst w
  exact pass_quota pos k state passed

theorem visit_count_le {N slots : ℕ} (pos : 0 < N) (norm : Fin slots → KalaiClassLaw.Reduced N)
    (doesOpen : Fin slots → Prop) (i : Fin 10)
    (actual : ∀ t, doesOpen t → ∃ (s : State (norm t).a) (coins : List Bool),
      Opened rh grh N (List.ofFn (window N)) s coins i.val) :
    MainPrivateQuotaRun.count doesOpen id ≤
      MainPrivateQuotaRun.count (fun z => z ∈ quotaForms N (before i)) norm := by
  unfold MainPrivateQuotaRun.count
  refine sum_le_sum fun t _ => MainPrivateCounterReserve.debit_mono ?_
  intro openT
  obtain ⟨s, coins, tracked⟩ := actual t openT
  exact opened_implies_quotaForms pos (norm t) i s tracked

end TenScreenVisitChargeCm

#print axioms TenScreenVisitChargeCm.opened_implies_quotaForms
#print axioms TenScreenVisitChargeCm.visit_count_le
