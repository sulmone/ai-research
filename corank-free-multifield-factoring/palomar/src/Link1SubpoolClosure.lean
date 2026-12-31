/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Link1AcceptedClosure
public import PhysicalAcceptedMoments
import all PhysicalAcceptedMoments

@[expose] public section

namespace Link1SubpoolClosure

open FiniteExpectation OriginalFieldLaw
open scoped Classical
set_option maxHeartbeats 1400000

/-- Apply Brown's physical coefficient guard before smooth conditioning.
A deletion bound priced against the ordinary smooth probability gives
the divisor bound on the doubly conditioned law. -/
theorem physical_guard_divisor_bound {N n M Q r : ℕ} [NeZero N]
    {b : Polynomial (ZMod 2)} (base : FifthIncomingPublic.BaseFamily N n M b)
    (hQ : Q ∈ FifthIncoming.fieldPrimes M) (hr : r ∈ FifthIncoming.offsets M)
    (hUnit : IsUnit (Q : ZMod N)) (hOdd : Odd N)
    {ι : Type*} [Fintype ι] (g : CompatibleFiniteRoots.System ι (n + 2))
    (hCop : g.modulus.Coprime N) (j σ : ℕ)
    (hLarge : 64 ≤ j) (hSigma : 0 < σ) (hDegree : n + 2 ≤ j)
    (hFlat : 2 ≤ (σ : ℝ) / g.modulus)
    (hWidth : Real.log (1024 * (((n + 2 : ℕ) : ℝ) + 1)) ≤ Real.pi * ((σ : ℝ) / g.modulus)^2)
    (hIndex : (g.index : ℝ) ≤ Real.exp ((j : ℝ)^2))
    (Y : ℝ) (hY : 0 < Y) (hRough : ∀ p : ℕ, p.Prime → p ∣ N → Y ≤ p)
    (smooth divisor : List (Option ℤ) → Prop) {q C : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C) :
    let law := PhysicalAcceptedMoments.rootLaw g σ j hSigma
      ((by decide : 0 < 64).trans_le hLarge)
    let accepts := PhysicalAcceptedMoments.accept (N:=N) Q r (base.form Q r)
    0 < law.prob smooth →
    PhysicalAcceptedMoments.debit N σ j g.modulus Y ≤ law.prob smooth / 2 →
    (conditioned law smooth).prob divisor ≤ C / q →
    (conditioned (conditioned law smooth) accepts).prob divisor ≤ 2 * C / q := by
  intro law accepts positive paid rate
  have loss := PhysicalAcceptedMoments.rejection base hQ hr hUnit hOdd g hCop
    j σ hLarge hSigma hDegree hFlat hWidth hIndex Y hY hRough
  change 1 - law.prob accepts ≤ PhysicalAcceptedMoments.debit N σ j g.modulus Y at loss
  have hComplement := AcceptedCountTransfer.complement law accepts
  have exactLoss : law.prob (fun ω => ¬ accepts ω) ≤ (1/2 : ℝ) * law.prob smooth := by
    linarith only [loss.trans paid, hComplement, show (1/2 : ℝ) * law.prob smooth = law.prob smooth/2 by ring]
  have keep := Link1AcceptedClosure.probe_retention_of_deletion law smooth accepts positive exactLoss
  have keepHalf : (1/2 : ℝ) ≤ (conditioned law smooth).prob accepts := by
    linarith only [keep]
  have bound := Link1AcceptedClosure.accepted_divisor_bound law smooth accepts divisor
    hq hC (by norm_num : (0:ℝ) < 1/2) keepHalf rate
  convert bound using 2
  ring

universe u

/-- The product law uses explicitly independent draws of the same
finite sub-pool setup. -/
def Pool (Ω : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => Tape Ω (Pool Ω n)

noncomputable def independent {Ω : Type*} (p : Law Ω) : (n : ℕ) → Law (Pool Ω n)
  | 0 => by
    change Law PUnit
    exact ⟨{PUnit.unit}, fun _ => 1, by simp, by simp⟩
  | n + 1 => joint p (fun _ => independent p n)

def allBad {Ω : Type*} (bad : Ω → Prop) : (n : ℕ) → Pool Ω n → Prop
  | 0, _ => True
  | n + 1, x => bad x.1 ∧ allBad bad n x.2

/-- There are no hidden independence assumptions in the amplification:
the law is the finite product just constructed. -/
theorem all_bad_probability {Ω : Type*} (p : Law Ω) (bad : Ω → Prop) (n : ℕ) :
    (independent p n).prob (allBad bad n) = (p.prob bad)^n := by
  induction n with
  | zero =>
    change _ = 1
    change (independent p 0).mean _ = 1
    simp [allBad, Law.mean_const]
  | succ n ih =>
    change (joint p (fun _ => independent p n)).prob
      (fun x : Tape Ω (Pool Ω n) => bad x.1 ∧ allBad bad n x.2) = _
    rw [Law.prob, jointMean, pow_succ, mul_comm ((p.prob bad)^n)]
    rw [← ih, mul_comm (p.prob bad)]
    change _ = (independent p n).prob (allBad bad n) * p.mean (fun x => if bad x then 1 else 0)
    rw [← p.mean_scale]
    apply p.congr
    intro x _
    by_cases hx : bad x
    · simp [hx, Law.prob]
    · simp [hx, Law.mean_const]

/-- Exponential reserve in the averaged slope error pays for selecting a
good sampled sub-pool. Failure across the independent pool is the power
of the one-draw tail. -/
theorem all_subpools_bad {Ω : Type*} (p : Law Ω) (badMass : Ω → ℝ)
    (hNonneg : ∀ x ∈ p.support, 0 ≤ badMass x) (rate reserve H : ℝ) (n : ℕ)
    (hMean : p.mean badMass ≤ Real.exp (-(rate + reserve) * H)) :
    (independent p n).prob (allBad (fun x => Real.exp (-rate * H) < badMass x) n) ≤
      Real.exp (-(n : ℝ) * reserve * H) := by
  rw [all_bad_probability]
  have tail := Link1AcceptedClosure.subpool_tail p badMass hNonneg rate reserve H hMean
  have zero : 0 ≤ p.prob (fun x => Real.exp (-rate * H) < badMass x) := by
    unfold Law.prob
    exact p.mean_nonneg fun x _ => by split <;> norm_num
  apply (pow_le_pow_left₀ zero tail n).trans_eq
  rw [← Real.exp_nat_mul]
  congr 1
  ring

end Link1SubpoolClosure

#print axioms Link1SubpoolClosure.physical_guard_divisor_bound
#print axioms Link1SubpoolClosure.all_bad_probability
#print axioms Link1SubpoolClosure.all_subpools_bad
