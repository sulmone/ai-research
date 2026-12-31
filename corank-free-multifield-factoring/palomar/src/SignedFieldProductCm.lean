/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedPeelingWordCm

@[expose] public section

/-! Separate signed field factors into the positive product and a
denominator. The latter fits the existing squared-denominator port. -/
noncomputable section
namespace SignedFieldProductCm

variable {G A : Type} [CommGroup G]

def negative (e : ℤ) : ℕ := if e < 0 then e.natAbs else 0

theorem magnitude (e : ℤ) :
    (e.natAbs : ℤ) - 2 * (negative e : ℤ) = e := by
  cases e with
  | ofNat n => simp [negative]
  | negSucc n => simp [negative]; omega

theorem one (x : G) (e : ℤ) : x ^ e = x ^ e.natAbs * (x ^ negative e)⁻¹ ^ 2 := by
  have h := congrArg (x ^ ·) (magnitude e)
  rw [zpow_sub, mul_comm (2 : ℤ), zpow_mul] at h
  simp only [zpow_natCast] at h
  simpa only [zpow_two, pow_two, mul_inv_rev] using h.symm

def unsigned (read : A → G) (atoms : List (A × ℤ)) :=
  (atoms.map (fun pair => read pair.1 ^ pair.2.natAbs)).prod

def denominator (read : A → G) (atoms : List (A × ℤ)) :=
  (atoms.map (fun pair => read pair.1 ^ negative pair.2)).prod

def value (read : A → G) (atoms : List (A × ℤ)) :=
  (atoms.map (fun pair => read pair.1 ^ pair.2)).prod

theorem normalize (read : A → G) (atoms : List (A × ℤ)) :
    value read atoms = unsigned read atoms * (denominator read atoms)⁻¹ ^ 2 := by
  induction atoms with
  | nil => simp [value, unsigned, denominator]
  | cons e atoms ih =>
    simp only [value, unsigned, denominator, List.map_cons, List.prod_cons]
    change read e.1 ^ e.2 * value read atoms =
      read e.1 ^ e.2.natAbs * unsigned read atoms *
        ((read e.1 ^ negative e.2) * denominator read atoms)⁻¹ ^ 2
    rw [one, ih, mul_inv_rev, mul_pow]
    simp only [mul_assoc, mul_left_comm, mul_comm]

theorem negative_le (e : ℤ) : negative e ≤ e.natAbs := by
  unfold negative
  split
  · exact le_rfl
  · exact Nat.zero_le _

theorem denominator_size (atoms : List (A × ℤ)) :
    (atoms.map (fun pair => negative pair.2)).sum ≤ (atoms.map (fun pair => pair.2.natAbs)).sum :=
  List.sum_le_sum (fun pair _ => negative_le pair.2)

end SignedFieldProductCm

#print axioms SignedFieldProductCm.normalize
