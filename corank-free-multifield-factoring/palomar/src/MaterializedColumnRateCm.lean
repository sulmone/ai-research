module

public import BatchPriceBudgetCm

@[expose] public section

/-! Price row surplus from the distinct columns actually observed in
the materialized ledger. The auxiliary residual need only be counted
on returned words. -/
noncomputable section
namespace MaterializedColumnRateCm

open BitYBackend Filter

theorem covered_card {C : Type} [DecidableEq C]
    (actual : Finset C) (cover : List C) (contains : actual ⊆ cover.toFinset) :
    actual.card ≤ cover.length :=
  (Finset.card_le_card contains).trans (List.toFinset_card_le cover)

theorem column_rate {X : ℕ → Type} {B η : ℝ} {rational terminal fields ideals characters actual : Cost X}
    (rationalRate : Rate B rational) (terminalRate : Rate B terminal)
    (fieldRate : Rate η fields) (idealRate : Rate (B - η) ideals)
    (charRate : Rate 0 characters)
    (contains : ∀ᶠ N : ℕ in atTop, ∀ x : X N, actual N x ≤
      rational N x + terminal N x + fields N x * (ideals N x + characters N x)) :
    Rate B actual := by
  have each := idealRate.add (charRate.widen idealRate.sign)
  have all : Rate B (fun N x => fields N x * (ideals N x + characters N x)) :=
    (fieldRate.mul each).widen (by linarith)
  exact ((rationalRate.add terminalRate).add all).mono contains

theorem target_rate {X : ℕ → Type} {B : ℝ} {actual : Cost X}
    (columns : Rate B actual) :
    Rate B (fun N x => 32 * actual N x) :=
  (Rate.c 32).left columns

theorem target_fits {X : ℕ → Type} {k : ℕ} (S : BatchScheduleCm.Schedule k) {actual : Cost X}
    (columns : Rate S.base actual) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N, 32 * actual N x ≤ BitYCutoffCm.f k N := by
  have positive : 0 < BatchScheduleCm.precision k := by unfold BatchScheduleCm.precision; positivity
  exact BatchPriceBudgetCm.fits S (target_rate columns) (by linarith [columns.sign])

end MaterializedColumnRateCm

#print axioms MaterializedColumnRateCm.column_rate
#print axioms MaterializedColumnRateCm.target_fits
