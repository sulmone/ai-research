/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPrivateQuotaHistoryJoinCm
public import NumericPrivateParityRoomCm

@[expose] public section

/-! Recompute the certified parity width of each reached private report.
Draws, screen responses and retained history are preserved. -/
noncomputable section
namespace CofinalPrivateParityNormalizeCm

open KalaiClassLaw (Reduced)
open ScheduledPrivateTraceCm (Visit)
open NumericFullPrivateTraceCm (Trace)
open NumericPrivateExtractionCm (Fixed parityWidth parity_fits)
open CofinalPrivateHistoryPlanCm (History)
open CofinalPrivateQuotaHistoryJoinCm (visitsCount debit_eq_visits)
open MainPrivateCounterReserve (debit)
open CofinalBoundedPrivatePlanCm (mark)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6900000

def normalized {N : ℕ} {I : Reduced N} (v : Visit I) : Visit I :=
  ⟨v.remaining,v.launched,v.counts,v.draw,v.row,v.endpoint,v.positive,v.fits,
    v.response,parityWidth v.response,parity_fits v.response⟩

theorem width {N : ℕ} {I : Reduced N} (v : Visit I) :
    (normalized v).parityWidth ≤ 2*N.size := by
  change parityWidth v.response ≤ 2*N.size
  cases response : v.response with
  | none => simp [parityWidth]
  | some confirmed =>
    unfold parityWidth
    apply Finset.sup_le
    intro entry member
    exact NumericPrivateParityRoomCm.entries_fit confirmed v.fits entry (List.mem_toFinset.mp member)

theorem fixed {N : ℕ} {I : Reduced N} (visits : List (Visit I)) (run : Fixed visits) :
    Fixed (visits.map normalized) := by
  intro v member
  obtain ⟨old,found,rfl⟩ := List.mem_map.mp member
  exact run old found

theorem trace {N raw : ℕ} {I : Reduced N} {caps : MainPrivateScreenScan.Caps}
    {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {visits : List (Visit I)}
    {input output : List Bool} (run : Trace rh grh raw I caps visits input output) :
    Trace rh grh raw I caps (visits.map normalized) input output := by
  induction run with
  | done bits => exact .done bits
  | @step v _ before middle tail after eligible margin sample report later ih =>
    exact .step (v:=normalized v) eligible margin sample report ih

theorem history {N : ℕ} {I : Reduced N} (start : History) (visits : List (Visit I)) :
    start.after (visits.map normalized) = start.after visits := by
  induction visits generalizing start with
  | nil => rfl
  | cons v vs ih =>
    change (start.record v.row v.response).after (vs.map normalized) =
      (start.record v.row v.response).after vs
    exact ih _

theorem bill_width {N : ℕ} {I : Reduced N} (visits : List (Visit I))
    (bill : List (Visit I × ℕ)) (same : bill.map Prod.fst = visits.map normalized) :
    ∀ entry ∈ bill,entry.1.parityWidth ≤ 2*N.size := by
  intro entry member
  have visit : entry.1 ∈ visits.map normalized := by
    rw [←same]
    exact List.mem_map.mpr ⟨entry,member,rfl⟩
  obtain ⟨old,_,mapped⟩ := List.mem_map.mp visit
  rw [←mapped]
  exact width old

theorem quota {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)] {I : Reduced (u*v)}
    (visits : List (Visit I)) (j : Fin 10) :
    visitsCount (u:=u) (v:=v) (visits.map normalized) j = visitsCount (u:=u) (v:=v) visits j := by
  rw [←debit_eq_visits,←debit_eq_visits,List.map_map]
  rfl

end CofinalPrivateParityNormalizeCm

#print axioms CofinalPrivateParityNormalizeCm.trace
#print axioms CofinalPrivateParityNormalizeCm.history
#print axioms CofinalPrivateParityNormalizeCm.bill_width
#print axioms CofinalPrivateParityNormalizeCm.quota
