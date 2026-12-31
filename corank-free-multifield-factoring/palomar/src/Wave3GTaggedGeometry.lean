/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GSourceMoments

@[expose] public section

namespace Wave3GTaggedGeometry

open Filter Real Finset FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales
open scoped Topology

private theorem room {κ W : ℝ} (κ0 : 0<κ) (W0 : 0<W) :
    ∀ᶠ N : ℕ in atTop, alphabet κ W N≤3*height κ N/4 := by
  filter_upwards [AuxiliaryFieldGeometry.alphabetPower κ κ W (1/2) κ0 κ0 W0 (by norm_num),
    (AuxiliaryRationalReference.alphTop κ W κ0 W0).eventually_ge_atTop 2] with N bound two
  rw [←sqrt_eq_rpow] at bound
  have h := (le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp bound
  have fit : (alphabet κ W N)^2≤height κ N := by exact_mod_cast h
  have twice : 2*(alphabet κ W N)≤(alphabet κ W N)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right (alphabet κ W N) two
  omega

/-- Reach the tagged rational carrier without changing its coprimality
contract. The division's tag has its own unit check and can exceed
the rational cofactor cutoff. -/
theorem taggedPoint {κ W : ℝ} (κ0 : 0<κ) (W0 : 0<W) :
    ∀ᶠ N : ℕ in atTop, ∀(n q p y Q r : ℕ) (s : ZMod q) (v : ℕ×ℕ)
      (f : FieldIncidences.Form (n+2)),
      let M := height κ N
      let V := alphabet κ W N
      0<p → N.Coprime p → (∀ l : ℕ,l.Prime → l≤y → ¬l∣N) →
      Q∈fieldPrimes M → r∈offsets M → v∈AuxiliaryTaggedPoints.points q p y M V Q r s →
      FieldIncidences.evaluation f (r,Q)=(N:ℤ) →
      IsCoprime (FieldIncidences.evaluation f v) (2:ℤ) →
      PointData q (max y p) M V Q r s v ∧
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) := by
  filter_upwards [room κ0 W0] with N space
  intro n q p y Q r s v f M V pp unit rough hQ hr hv root parity
  have vd : PointData q (max y p) M V Q r s v := by
    with_reducible exact pointData s hQ hr (AuxiliaryTaggedPoints.physicalWithTag s pp hQ hr hv)
  have cop := AuxiliaryTaggedPoints.coprimeHeight s pp unit rough hv
  exact ⟨vd, by rw [FifthSourceUnit.step]
                exact (FifthChildPointCase.unitOfCoprimeHeight space hQ s vd f cop root parity).neg_right⟩

end Wave3GTaggedGeometry

#print axioms Wave3GTaggedGeometry.taggedPoint
