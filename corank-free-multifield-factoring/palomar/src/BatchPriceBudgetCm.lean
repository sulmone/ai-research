module

public import BatchScheduleCm
public import DriverOfStagesCm

@[expose] public section

/-! Fit all reached physical phase prices into the schedule's proved
Coppersmith cutoff, with a separate allowance for finite control work. -/
noncomputable section
namespace BatchPriceBudgetCm

open BitYBackend Filter
open scoped BigOperators

theorem sum_rate {X : ℕ → Type} {I : Type} [DecidableEq I] {a : ℝ}
    (positive : 0 ≤ a) (stages : Finset I) {work : I → Cost X}
    (bounded : ∀ i ∈ stages, Rate a (work i)) :
    Rate a (fun N x => ∑ i ∈ stages, work i N x) := by
  induction stages using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Rate.c (X := X) 0).widen positive
  | @insert i rest excluded ih =>
    have one := bounded i (Finset.mem_insert_self i rest)
    have others := ih (fun j hj => bounded j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert excluded] using one.add others

theorem fits {X : ℕ → Type} {k : ℕ} (S : BatchScheduleCm.Schedule k)
    {a : ℝ} {price : Cost X} (rate : Rate a price) (room : a < 2 * S.base + BatchScheduleCm.precision k) :
    ∀ᶠ N : ℕ in atTop, ∀ w : X N, price N w ≤ BitYCutoffCm.f k N := by
  let slack := 2 * S.base + BatchScheduleCm.precision k - a
  have positive : 0 < slack := sub_pos.mpr room
  have same : a + slack = 2 * S.base + BatchScheduleCm.precision k := by dsimp only [slack]; ring
  filter_upwards [rate.bound slack positive, S.fits] with N priceFits cutoff
  intro w
  have cost := priceFits w
  rw [same] at cost
  exact_mod_cast cost.trans cutoff

theorem five_phases {X : ℕ → Type} {k : ℕ} (S : BatchScheduleCm.Schedule k)
    (work : BatchStageTraceCm.Phase → Cost X) (overhead : Cost X)
    (prices : ∀ i, Rate (2 * S.base) (work i)) (control : Rate 0 overhead) :
    ∀ᶠ N : ℕ in atTop, ∀ w : X N, overhead N w +
      (∑ phase ∈ (Finset.univ : Finset BatchStageTraceCm.Phase), work phase N w) ≤ BitYCutoffCm.f k N := by
  classical
  have base := (prices .setup).sign
  have total := sum_rate base Finset.univ (fun i _ => prices i)
  have precision : 0 < BatchScheduleCm.precision k := by unfold BatchScheduleCm.precision; positivity
  exact fits S ((control.widen base).add total) (by linarith)

end BatchPriceBudgetCm

#print axioms BatchPriceBudgetCm.fits
#print axioms BatchPriceBudgetCm.five_phases
