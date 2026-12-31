/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedCRTCompactCm
public import TenScreenArrayRateCm
public import ScheduledPrivateTraceCm

@[expose] public section

/-! The actual numerical endpoint carries the canonical square-product
class used by the ten-window quota counts. -/
noncomputable section
namespace NumericPrivateVisitNormCm

open BitTape KalaiClassLaw KalaiCompositeRow RamifiedTranslation
open PrivateCanonicalProduct (PairCode exactEndpoint)
open PrivateChronological (canonPair canonPair_class canonPair_unique)
open ScheduledPrivateTraceCm (Visit)
open Wave3GPrivateTenCenteredPrefix (quotaForms)
open Wave3GPrivateTenCenteredVisit (before)
open scoped Classical BigOperators

set_option maxRecDepth 30000
set_option maxHeartbeats 4800000

variable {u v : ℕ} [Fact (2 < u)] [Fact (2 < v)]

def norm (I J : Reduced (u*v)) : Reduced (u*v) :=
  classEquiv.symm (classEquiv I * (classEquiv J)^2)

theorem endpoint (I J : Reduced (u*v)) (row : PrivateChronological.Row (u*v))
    (hit : BitTape.Private.Endpoint.result I J = .accepted row) :
    row.endpoint = .ofAccepted (norm I J) := by
  let A := canonPair (classEquiv I)
  let B := canonPair (classEquiv J)
  let C := canonPair (classEquiv I * (classEquiv J)^2)
  have order : disc (u*v) = PrivateChronological.orderDisc u v := by
    dsimp [disc,PrivateChronological.orderDisc]
    ring
  obtain ⟨Y,reduced,_,_,_,_,classEq⟩ := exactEndpoint PrivateChronological.orderNegative A B
  have same : Y = C := by
    rw [← canonPair_unique Y,classEq]
    simp only [A,B,C,canonPair_class]
  have printed : PairCode.ofAccepted C = PairCode.ofAccepted (norm I J) := by
    simpa only [norm,C,Equiv.apply_symm_apply] using ReachedCRTCompactCm.canonical_code (norm I J)
  have reduce : (PairCode.reduce (disc (u*v)) (.ofAccepted I) (.ofAccepted J)).1 =
      PairCode.ofAccepted (norm I J) := by
    calc
      _ = (PairCode.reduce (PrivateChronological.orderDisc u v) (.ofAccepted I) (.ofAccepted J)).1 :=
        congrArg (fun D : ℤ => (PairCode.reduce D (PairCode.ofAccepted I) (PairCode.ofAccepted J)).1) order
      _ = _ := by
        rw [← ReachedCRTCompactCm.canonical_code I,← ReachedCRTCompactCm.canonical_code J]
        exact reduced.trans ((congrArg PairCode.ofAccepted same).trans printed)
  unfold BitTape.Private.Endpoint.result PrivateChronological.step PrivateChronological.stepCore at hit
  dsimp only at hit
  rw [reduce] at hit
  cases first : PrivateChronological.guard (u*v) (PairCode.ofAccepted J).a with
  | some d => simp [first] at hit
  | none =>
    cases second : PrivateChronological.guard (u*v) (PairCode.ofAccepted (norm I J)).a <;>
      simp only [first,second,PrivateChronological.Slot.accepted.injEq,reduceCtorEq] at hit
    cases hit
    rfl

theorem visit {I : Reduced (u*v)} (visited : Visit I) :
    visited.row.endpoint = .ofAccepted (norm I visited.draw) :=
  endpoint I visited.draw visited.row visited.endpoint

theorem quota_count {n : ℕ} {I : Reduced (u*v)} (visits : Fin n → Visit I) (j : Fin 10) :
    MainPrivateQuotaRun.count (fun z => z ∈ quotaForms (u*v) (before j)) (fun t => norm I (visits t).draw) =
      MainPrivateQuotaRun.count
        (fun T : Classes u v => classEquiv.symm (classEquiv I * T^2) ∈ quotaForms (u*v) (before j))
        (fun t => classEquiv (visits t).draw) := by rfl

theorem count_mono {α : Type*} {n m : ℕ} (test : α → Prop) (short : Fin n → α) (long : Fin m → α)
    (embed : Fin n ↪ Fin m) (same : ∀ t, short t = long (embed t)) :
    MainPrivateQuotaRun.count test short ≤ MainPrivateQuotaRun.count test long := by
  unfold MainPrivateQuotaRun.count
  calc
    _ = ∑ i : Fin n, MainPrivateCounterReserve.debit (test (long (embed i))) :=
      Finset.sum_congr rfl (fun i _ => by rw [same i])
    _ = ∑ j ∈ (Finset.univ : Finset (Fin n)).image embed, MainPrivateCounterReserve.debit (test (long j)) := by
      rw [Finset.sum_image]
      intro a _ b _ eq
      exact embed.injective eq
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem quota_prefix {n m : ℕ} {I : Reduced (u*v)} (visits : Fin n → Visit I)
    (draws : Fin m → Reduced (u*v)) (embed : Fin n ↪ Fin m) (same : ∀ t, (visits t).draw = draws (embed t))
    (j : Fin 10) :
    MainPrivateQuotaRun.count (fun z => z ∈ quotaForms (u*v) (before j)) (fun t => norm I (visits t).draw) ≤
      MainPrivateQuotaRun.count
        (fun T : Classes u v => classEquiv.symm (classEquiv I * T^2) ∈ quotaForms (u*v) (before j))
        (fun t => classEquiv (draws t)) := by
  rw [quota_count]
  exact count_mono _ _ _ embed (fun t => congrArg classEquiv (same t))

end NumericPrivateVisitNormCm

#print axioms NumericPrivateVisitNormCm.endpoint
#print axioms NumericPrivateVisitNormCm.visit
#print axioms NumericPrivateVisitNormCm.quota_prefix
