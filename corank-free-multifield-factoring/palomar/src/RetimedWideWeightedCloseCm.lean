/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideGridProbabilityCm
public import AuxiliaryClosePairs
import all AuxiliaryClosePairs

@[expose] public section

/-! Convert the exact grid-cell cap to a close-pair cost with the
actual point-reference weights on a good rational fibre. -/
noncomputable section
namespace RetimedWideWeightedCloseCm

open Filter Real Finset FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryGridMoment
open scoped Topology Classical BigOperators

set_option maxRecDepth 18000
set_option maxHeartbeats 6200000

theorem field {N q p y M V Q r : ℕ} (pp : 0<p) (vp : 0<V)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (jp : 0 < mesh N)
    (s : ZMod q) (w : (ℕ×ℕ)→ℝ) (G : ℝ) (G0 : 0≤G) :
    let S := AuxiliaryTaggedPoints.points q p y M V Q r s
    let m := AuxiliaryTaggedPopulation.reference q p y M V
    0 < m → m/2≤S.card →
    RetimedWideGridProbabilityCm.bad p y (mesh N) M V Q (r,s)=0 →
    (∀ u∈S,0≤w u) → (∀ u∈S,∀ v∈S,w u≤G*w v) →
    (∑ u∈FifthChildSlopeGrid.pairSet (ShortDescent.angleBins N) S,w u.1*w u.2) ≤
      52*(2097154:ℝ)^2*G^2*(∑ v∈S,w v)^2/(mesh N:ℝ) := by
  intro S m mp many good w0 compare
  let J := mesh N
  let C : ℝ := 2097154
  let A := ∑ v∈S,w v
  let K := FifthChildSlopeGrid.pairSet (ShortDescent.angleBins N) S
  let T := fun i k => cellSize q p y J M V Q i k (r,s)
  have jr : 0<(J:ℝ) := Nat.cast_pos.mpr jp
  have A0 : 0≤A := sum_nonneg w0
  have caps (i k : ℕ) (hi : i∈range J) (hk : k∈range J) : T i k≤C*m/(J:ℝ)^2 := by
    apply le_of_not_gt
    intro large
    have bad : RetimedWideGridProbabilityCm.bad p y J M V Q (r,s)=1 := by
      unfold RetimedWideGridProbabilityCm.bad
      rw [ite_eq_left ⟨i,hi,k,hk,large⟩]
    linarith only [good,bad]
  have squares : (∑ i∈range J,∑ k∈range J,(T i k)^2)≤C^2*m^2/(J:ℝ)^2 := by
    have e := sum_le_sum (s:=range J) (fun i hi => sum_le_sum (s:=range J) (fun k hk =>
      pow_le_pow_left₀ (Nat.cast_nonneg _ : 0≤T i k) (caps i k hi hk) 2))
    apply e.trans_eq
    simp only [sum_const,card_range,nsmul_eq_mul]
    field_simp [jr.ne']
  have count : (K.card:ℝ)≤13*C^2*m^2/(J:ℝ) := by
    have bound := AuxiliaryClosePairs.physical (N:=N) (y:=y) pp hQ (r,s) hr vp jp
    have same : K=FifthOwnFieldCount.closePairs N S := by
      unfold K FifthChildSlopeGrid.pairSet FifthOwnFieldCount.closePairs
      exact Finset.filter_congr (fun _ _ => Iff.rfl)
    change ((FifthOwnFieldCount.closePairs N S).card:ℝ)≤
      13*(J:ℝ)*∑ i∈range J,∑ k∈range J,(T i k)^2 at bound
    rw [←same] at bound
    exact bound.trans ((mul_le_mul_of_nonneg_left squares (mul_nonneg (by norm_num) jr.le)).trans_eq
      (by field_simp [jr.ne']))
  have pop : 0<(S.card:ℝ) := (half_pos mp).trans_le many
  have density (u : ℕ×ℕ) (hu : u∈S) : w u≤G*A/S.card := by
    have b := sum_le_sum (s:=S) (fun v hv => compare u hu v hv)
    rw [sum_const,nsmul_eq_mul,←mul_sum] at b
    exact (le_div_iff₀ pop).mpr (by simpa only [mul_comm (w u)] using b)
  have pay : G*A/S.card≤2*(G*A)/m := by
    have b := div_le_div_of_nonneg_left (mul_nonneg G0 A0) (half_pos mp) many
    exact b.trans_eq (by ring)
  have localCap (u : (ℕ×ℕ)×(ℕ×ℕ)) (hu : u∈K) :
      w u.1*w u.2≤(2*(G*A)/m)^2 := by
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hu).1
    rw [pow_two]
    exact mul_le_mul ((density _ h1).trans pay) ((density _ h2).trans pay)
      (w0 _ h2) (by positivity)
  have bound := sum_le_sum (s:=K) localCap
  rw [sum_const,nsmul_eq_mul] at bound
  exact bound.trans ((mul_le_mul_of_nonneg_right count (sq_nonneg _)).trans_eq
    (by dsimp only [C,A,J]; field_simp [jr.ne',mp.ne']; ring))

end RetimedWideWeightedCloseCm

#print axioms RetimedWideWeightedCloseCm.field
