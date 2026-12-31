/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideOrdinaryCountCm
public import OriginalMainWeightedAggregate
import all OriginalMainWeightedAggregate

@[expose] public section

/-! Decompose the actual ordinary-count variance on one retimed
coefficient fibre. Missing unmarked tape mass remains in the estimate.
The covariance envelopes are stated on the real gated indicators. -/
noncomputable section
namespace RetimedWideOrdinaryVarianceCm

open Real Finset
open AuxiliarySquareExpansion (mass)
open AuxiliaryFiniteTransfer (finite)
open AuxiliaryCompletedLaw (expectation observed missing)
open RetimedWideOrdinaryCountCm (hits indicator indicator_range Point)
open scoped Classical BigOperators

set_option maxRecDepth 17500
set_option maxHeartbeats 4400000

variable {N n q Q r : ℕ}

def points (p y M V : ℕ) (s : ZMod q) : Finset Point := AuxiliaryTaggedPoints.points q p y M V Q r s

def centered (Y : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (v : Point) (x : Fin (n+2) → ℤ) :=
  indicator q Q r Y f v x - finite (Q:=Q) (r:=r) N f s (indicator q Q r Y f v)

def mean (p Y y M V : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q) :=
  finite (Q:=Q) (r:=r) N f s (hits (Q:=Q) (r:=r) p Y y M V f s)

def rand (p Y y M V : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q) :=
  observed (hits (Q:=Q) (r:=r) p Y y M V f s)

def variance (p Y y M V : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q) :=
  expectation (Q:=Q) (r:=r) N f s
    (fun x => (rand (Q:=Q) (r:=r) p Y y M V f s x - mean (N:=N) (Q:=Q) (r:=r) p Y y M V f s)^2)

theorem variance_eq (p Y y M V : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q) :
    variance (N:=N) (Q:=Q) (r:=r) p Y y M V f s =
      finite (Q:=Q) (r:=r) N f s (fun x =>
        (∑ v ∈ points (Q:=Q) (r:=r) p y M V s, centered (N:=N) (Q:=Q) (r:=r) Y f s v x)^2) +
      missing (Q:=Q) (r:=r) N f s * (mean (N:=N) (Q:=Q) (r:=r) p Y y M V f s)^2 := by
  have eq : ∀ x, rand (Q:=Q) (r:=r) p Y y M V f s (some x) -
      mean (N:=N) (Q:=Q) (r:=r) p Y y M V f s =
        ∑ v ∈ points (Q:=Q) (r:=r) p y M V s, centered (N:=N) (Q:=Q) (r:=r) Y f s v x := by
    intro x
    unfold rand observed mean hits centered points
    rw [sum_sub_distrib, AuxiliarySquareExpansion.sum]
    rfl
  have zero : rand (Q:=Q) (r:=r) p Y y M V f s none = 0 := rfl
  unfold variance expectation
  simp only [eq, zero, zero_sub, neg_sq]

theorem covariance_bound (p Y y M V : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (size : 0 < N.size) (mp : 0 < mass (Q:=Q) (r:=r) N f s) {near far : ℝ} (farNonneg : 0 ≤ far)
    (nearProof : ∀ v ∈ points (Q:=Q) (r:=r) p y M V s, ∀ w ∈ points (Q:=Q) (r:=r) p y M V s,
      FifthChildSlopeGrid.close (ShortDescent.angleBins N) v w →
      finite (Q:=Q) (r:=r) N f s (fun x =>
        centered (N:=N) (Q:=Q) (r:=r) Y f s v x * centered (N:=N) (Q:=Q) (r:=r) Y f s w x) ≤ near)
    (farProof : ∀ v ∈ points (Q:=Q) (r:=r) p y M V s, ∀ w ∈ points (Q:=Q) (r:=r) p y M V s,
      v ≠ w → 1/(ShortDescent.angleBins N:ℝ) ≤ |(w.1:ℝ)/w.2-(v.1:ℝ)/v.2| →
      finite (Q:=Q) (r:=r) N f s (fun x =>
        centered (N:=N) (Q:=Q) (r:=r) Y f s v x * centered (N:=N) (Q:=Q) (r:=r) Y f s w x) ≤ far) :
    let S := points (Q:=Q) (r:=r) p y M V s
    variance (N:=N) (Q:=Q) (r:=r) p Y y M V f s ≤
      (S.card:ℝ) + near*(FifthChildSlopeGrid.pairSet (ShortDescent.angleBins N) S).card +
      far*(S.card:ℝ)^2 + missing (Q:=Q) (r:=r) N f s * (mean (N:=N) (Q:=Q) (r:=r) p Y y M V f s)^2 := by
  intro S
  have diag (v : Point) (_ : v ∈ S) :
      finite (Q:=Q) (r:=r) N f s (fun x =>
        centered (N:=N) (Q:=Q) (r:=r) Y f s v x * centered (N:=N) (Q:=Q) (r:=r) Y f s v x) ≤ 1 := by
    let μ := finite (Q:=Q) (r:=r) N f s (indicator q Q r Y f v)
    have zero : 0 ≤ μ := by
      have h := AuxiliarySquareExpansion.mono (Q:=Q) (r:=r) size f s mp.le
        (fun x => (indicator_range q Q r Y f v x).1)
      have zeroed := AuxiliaryCompletedLaw.finiteScale (N:=N) (Q:=Q) (r:=r) f s 0 (fun _ => 1)
      simp only [zero_mul] at zeroed
      rw [zeroed] at h
      exact h
    have one : μ ≤ 1 :=
      (AuxiliarySquareExpansion.mono (Q:=Q) (r:=r) size f s mp.le
        (fun x => (indicator_range q Q r Y f v x).2)).trans
        (AuxiliarySquareExpansion.constant (Q:=Q) (r:=r) size f s mp (by norm_num))
    have per (x : Fin (n+2) → ℤ) :
        centered (N:=N) (Q:=Q) (r:=r) Y f s v x * centered (N:=N) (Q:=Q) (r:=r) Y f s v x ≤ 1 := by
      change (indicator q Q r Y f v x-μ)*(indicator q Q r Y f v x-μ) ≤ 1
      have t := indicator_range q Q r Y f v x
      have lo : -1 ≤ indicator q Q r Y f v x-μ := by linarith only [t.1,one]
      have hi : indicator q Q r Y f v x-μ ≤ 1 := by linarith only [t.2,zero]
      have nn := mul_nonneg (sub_nonneg.mpr hi) (show 0≤1+(indicator q Q r Y f v x-μ) by linarith only [lo])
      nlinarith only [nn]
    exact (AuxiliarySquareExpansion.mono (Q:=Q) (r:=r) size f s mp.le per).trans
      (AuxiliarySquareExpansion.constant (Q:=Q) (r:=r) size f s mp (by norm_num))
  have paid := OriginalMainWeightedAggregate.squareByPairs (ShortDescent.angleBins N)
    (finite (Q:=Q) (r:=r) N f s) S (centered (N:=N) (Q:=Q) (r:=r) Y f s)
    1 near far (AuxiliarySquareExpansion.sum N f s) farNonneg diag nearProof farProof
  rw [variance_eq]
  exact add_le_add (by simpa only [one_mul] using paid) le_rfl

def fails {d : ℕ} (Z : Option (Fin d → ℤ) → ℝ) (threshold : ℝ) :=
  fun x => if Z x < threshold then (1:ℝ) else 0

theorem lower_tail (p Y y M V : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (size : 0 < N.size) (mp : 0 < mass (Q:=Q) (r:=r) N f s) {levels t : ℝ}
    (levelsPos : 0 < levels)
    (lower : levels ≤ mean (N:=N) (Q:=Q) (r:=r) p Y y M V f s)
    (paid : variance (N:=N) (Q:=Q) (r:=r) p Y y M V f s ≤ t*levels^2) :
    expectation (Q:=Q) (r:=r) N f s
      (fails (rand (Q:=Q) (r:=r) p Y y M V f s) (levels/2)) ≤ 4*t := by
  let Z := rand (Q:=Q) (r:=r) p Y y M V f s
  let μ := mean (N:=N) (Q:=Q) (r:=r) p Y y M V f s
  have point (x : Option (Fin (n+2) → ℤ)) :
      (levels/2)^2 * fails Z (levels/2) x ≤ (Z x-μ)^2 := by
    unfold fails
    split
    · rename_i bad
      rw [mul_one]
      have e : levels/2 ≤ μ-Z x := by linarith only [bad, lower]
      nlinarith only [pow_le_pow_left₀ (div_nonneg levelsPos.le (by norm_num)) e 2]
    · simpa only [mul_zero] using sq_nonneg (Z x-μ)
  have compared := AuxiliaryCompletedLaw.mono (Q:=Q) (r:=r) size f s mp point
  rw [AuxiliaryCompletedLaw.scale] at compared
  change (levels/2)^2 * expectation (Q:=Q) (r:=r) N f s (fails Z (levels/2)) ≤
    variance (N:=N) (Q:=Q) (r:=r) p Y y M V f s at compared
  have factor : 0 < (levels/2)^2 := sq_pos_of_pos (half_pos levelsPos)
  apply le_of_mul_le_mul_left _ factor
  exact (compared.trans paid).trans_eq (by ring)

end RetimedWideOrdinaryVarianceCm

#print axioms RetimedWideOrdinaryVarianceCm.covariance_bound
#print axioms RetimedWideOrdinaryVarianceCm.lower_tail
