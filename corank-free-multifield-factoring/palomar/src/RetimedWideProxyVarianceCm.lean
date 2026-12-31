/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideOrdinaryVarianceCm
public import AuxiliaryClosePairs
import all AuxiliaryClosePairs

@[expose] public section

/-! Separate the two quantitative obligations of the printed
variance proof on the retimed ordinary count: proxy error and
transport of the oscillating residual. -/
noncomputable section
namespace RetimedWideProxyVarianceCm

open Real Finset
open AuxiliaryCompletedLaw (expectation missing)
open AuxiliarySquareExpansion (mass)
open RetimedWideOrdinaryCountCm (Point)
open RetimedWideOrdinaryVarianceCm (points rand fails)
open scoped Classical BigOperators

set_option maxHeartbeats 4200000
set_option maxRecDepth 19500

variable {N n q Q r : ℕ}

theorem lower_tail (p Y y M V : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (size : 0 < N.size) (mp : 0 < mass (Q:=Q) (r:=r) N f s)
    (proxy : Option (Fin (n+2)→ℤ)→ℝ) {reference errProxy errResidual : ℝ}
    (target : 0 < reference)
    (proxyPaid : expectation (Q:=Q) (r:=r) N f s (fun x => (proxy x-reference)^2) ≤ errProxy*reference^2)
    (residualPaid : expectation (Q:=Q) (r:=r) N f s
      (fun x => (rand (Q:=Q) (r:=r) p Y y M V f s x-proxy x)^2) ≤ errResidual*reference^2) :
    expectation (Q:=Q) (r:=r) N f s
      (fails (rand (Q:=Q) (r:=r) p Y y M V f s) (reference/2)) ≤ 8*(errProxy+errResidual) := by
  let Z := rand (Q:=Q) (r:=r) p Y y M V f s
  have point (x) :
      (reference/2)^2*fails Z (reference/2) x ≤
        2*((proxy x-reference)^2+(Z x-proxy x)^2) := by
    have split : (Z x-reference)^2 ≤ 2*((proxy x-reference)^2+(Z x-proxy x)^2) := by
      nlinarith only [sq_nonneg ((proxy x-reference)-(Z x-proxy x))]
    apply le_trans _ split
    unfold fails
    by_cases h : Z x < reference/2
    · rw [ite_eq_left h,mul_one]
      have loss : reference/2 ≤ reference-Z x := by linarith only [h]
      nlinarith only [pow_le_pow_left₀ (half_pos target).le loss 2]
    · rw [ite_eq_right h,mul_zero]
      exact sq_nonneg _
  have paid := AuxiliaryCompletedLaw.mono (Q:=Q) (r:=r) size f s mp point
  rw [AuxiliaryCompletedLaw.scale, AuxiliaryCompletedLaw.scale, AuxiliaryCompletedLaw.add] at paid
  have both := paid.trans (mul_le_mul_of_nonneg_left (add_le_add proxyPaid residualPaid) (by norm_num))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (half_pos target))
  exact both.trans_eq (by ring)

theorem close_pairs {p y M V : ℕ} (pp : 0 < p) (vpos : 0 < V) (hQ : Q ∈ FifthIncoming.fieldPrimes M)
    (hr : r ∈ FifthIncoming.offsets M) (s : ZMod q) (grid : 0 < FifthOwnRationalPopulation.mesh N) :
    let S := points (Q:=Q) (r:=r) p y M V s
    ((FifthChildSlopeGrid.pairSet (ShortDescent.angleBins N) S).card:ℝ) ≤
      13*(FifthOwnRationalPopulation.mesh N:ℝ)*∑ i ∈ range (FifthOwnRationalPopulation.mesh N),
        ∑ k ∈ range (FifthOwnRationalPopulation.mesh N),
          (AuxiliaryGridMoment.cellSize q p y (FifthOwnRationalPopulation.mesh N) M V Q i k (r,s))^2 := by
  intro S
  have h := AuxiliaryClosePairs.physical (N:=N) (y:=y) pp hQ (r,s) hr vpos grid
  have same : FifthChildSlopeGrid.pairSet (ShortDescent.angleBins N) S =
      FifthOwnFieldCount.closePairs N S := by
    unfold FifthChildSlopeGrid.pairSet FifthOwnFieldCount.closePairs
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  rw [same]
  exact h

end RetimedWideProxyVarianceCm

#print axioms RetimedWideProxyVarianceCm.lower_tail
#print axioms RetimedWideProxyVarianceCm.close_pairs
