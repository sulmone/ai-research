/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Link1PrimeStripGRHGlue
public import FifthChildRationalPopulation
import all FifthChildRationalPopulation

@[expose] public section

namespace Link1DeterminantPairs

open Finset FifthIncoming
open scoped Classical

/-- Three distinct primes above the shell floor cannot divide any
nonzero determinant below the cube of the least possible prime. -/
theorem at_most_two_primes {primes : Finset ℕ} {m D : ℕ}
    (hPrime : ∀ q ∈ primes, q.Prime ∧ m < q) (hD : 0 < D)
    (hCap : D < (m + 1)^3) :
    (primes.filter (· ∣ D)).card ≤ 2 := by
  by_contra! bad
  obtain ⟨p, q, r, hp, hq, hr, pq, pr, qr⟩ := two_lt_card_iff.mp bad
  obtain ⟨hp, pd⟩ := mem_filter.mp hp
  obtain ⟨hq, qd⟩ := mem_filter.mp hq
  obtain ⟨hr, rd⟩ := mem_filter.mp hr
  obtain ⟨pP, pm⟩ := hPrime p hp
  obtain ⟨qP, qm⟩ := hPrime q hq
  obtain ⟨rP, rm⟩ := hPrime r hr
  have pqc := (Nat.coprime_primes pP qP).mpr pq
  have prc := (Nat.coprime_primes pP rP).mpr pr
  have qrc := (Nat.coprime_primes qP rP).mpr qr
  have mulD := (Nat.coprime_mul_iff_left.mpr ⟨prc, qrc⟩).mul_dvd_of_dvd_of_dvd
    (pqc.mul_dvd_of_dvd_of_dvd pd qd) rd
  have leD := Nat.le_of_dvd hD mulD
  have leMul : (m + 1)^3 ≤ p * q * r := by
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul pm qm) rm
  exact (not_le_of_gt hCap) (leMul.trans leD)

private theorem primitive_det_ne {x y : ℕ × ℕ} (xPrim : x.1.Coprime x.2)
    (yPrim : y.1.Coprime y.2) (xPos : 0 < x.2) (hne : x ≠ y) :
    sourceDet x y ≠ 0 := by
  intro hz
  have eq : x.1 * y.2 = y.1 * x.2 := by
    have e := sub_eq_zero.mp hz
    exact_mod_cast e
  have d₁ : x.2 ∣ y.2 := xPrim.symm.dvd_of_dvd_mul_left ⟨y.1, eq.trans (mul_comm _ _)⟩
  have d₂ : y.2 ∣ x.2 := yPrim.symm.dvd_of_dvd_mul_left ⟨x.1, eq.symm.trans (mul_comm _ _)⟩
  have same := Nat.dvd_antisymm d₁ d₂
  rw [← same] at eq
  exact hne (Prod.ext (Nat.eq_of_mul_eq_mul_right xPos eq) same)

/-- The source fibre on a canonical finite slope, with zero
denominators modulo the shell prime excluded. -/
noncomputable def fibre (S : Finset (ℕ × ℕ)) (q s : ℕ) : Finset (ℕ × ℕ) :=
  S.filter fun x => (x.2 : ZMod q) ≠ 0 ∧ (x.1 : ZMod q) = (s : ZMod q) * (x.2 : ZMod q)

private theorem same_fibre_dvd {S : Finset (ℕ × ℕ)} {q s : ℕ} {x y : ℕ × ℕ}
    (hx : x ∈ fibre S q s) (hy : y ∈ fibre S q s) :
    q ∣ (sourceDet x y).natAbs := by
  have hd : (q : ℤ) ∣ sourceDet x y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold sourceDet
    push_cast
    rw [(mem_filter.mp hx).2.2, (mem_filter.mp hy).2.2]
    ring
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd

private theorem distinct_fibres {S : Finset (ℕ × ℕ)} {q : ℕ} (hq : q.Prime)
    {s t : ℕ} (hs : s < q) (ht : t < q) (hne : s ≠ t) :
    Disjoint (fibre S q s) (fibre S q t) := by
  let : Fact q.Prime := ⟨hq⟩
  apply disjoint_left.mpr
  intro x hx hy
  have e : (s : ZMod q) = (t : ZMod q) :=
    mul_right_cancel₀ (mem_filter.mp hx).2.1
      ((mem_filter.mp hx).2.2.symm.trans (mem_filter.mp hy).2.2)
  have val := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt hs, ZMod.val_natCast_of_lt ht] at val
  exact hne val

set_option maxHeartbeats 1400000 in
/-- For any collection of bad residue bins, every distinct source
pair can contribute at most twice to the ordered occupancy sum. -/
theorem ordered_source_pair_budget (S : Finset (ℕ × ℕ)) (primes : Finset ℕ)
    (bad : ℕ → Finset ℕ) {m : ℕ}
    (hPrime : ∀ q ∈ primes, q.Prime ∧ m < q)
    (hBad : ∀ q ∈ primes, ∀ s ∈ bad q, s < q)
    (hSource : ∀ x ∈ S, x.1.Coprime x.2 ∧ 0 < x.2)
    (hCap : ∀ x ∈ S, ∀ y ∈ S, (sourceDet x y).natAbs < (m + 1)^3) :
    (∑ q ∈ primes, ∑ s ∈ bad q, (fibre S q s).card * ((fibre S q s).card - 1)) ≤
      2 * S.card * (S.card - 1) := by
  have eqOff (T : Finset (ℕ × ℕ)) : T.offDiag.card = T.card * (T.card - 1) := by
    rw [offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  have slice (q : ℕ) (hq : q ∈ primes) :
      (∑ s ∈ bad q, (fibre S q s).offDiag.card) ≤
        (S.offDiag.filter (fun xy => q ∣ (sourceDet xy.1 xy.2).natAbs)).card := by
    rw [← card_biUnion]
    · apply card_le_card
      intro xy hxy
      obtain ⟨s, _, hp⟩ := mem_biUnion.mp hxy
      obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hp
      exact mem_filter.mpr ⟨Finset.mem_offDiag.mpr
        ⟨(mem_filter.mp hx).1, (mem_filter.mp hy).1, hne⟩, same_fibre_dvd hx hy⟩
    · intro s hs t ht hne
      apply disjoint_left.mpr
      intro xy hxy hxy'
      exact disjoint_left.mp (distinct_fibres (hPrime q hq).1 (hBad q hq s hs) (hBad q hq t ht) hne)
        (Finset.mem_offDiag.mp hxy).1 (Finset.mem_offDiag.mp hxy').1
  simp_rw [← eqOff]
  calc
    _ ≤ ∑ q ∈ primes, (S.offDiag.filter (fun xy => q ∣ (sourceDet xy.1 xy.2).natAbs)).card :=
      sum_le_sum slice
    _ = ∑ xy ∈ S.offDiag, (primes.filter (· ∣ (sourceDet xy.1 xy.2).natAbs)).card := by
      calc
        _ = ∑ q ∈ primes, ∑ xy ∈ S.offDiag,
            (if q ∣ (sourceDet xy.1 xy.2).natAbs then 1 else 0 : ℕ) := by
          apply sum_congr rfl
          intro q _
          exact (sum_boole (R := ℕ) (fun xy => q ∣ (sourceDet xy.1 xy.2).natAbs) S.offDiag).symm
        _ = ∑ xy ∈ S.offDiag, ∑ q ∈ primes,
            (if q ∣ (sourceDet xy.1 xy.2).natAbs then 1 else 0 : ℕ) := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro xy _
          exact sum_boole (R := ℕ) _ primes
    _ ≤ ∑ _xy ∈ S.offDiag, (2 : ℕ) := by
      apply sum_le_sum
      intro xy h
      obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp h
      exact at_most_two_primes hPrime
        (Int.natAbs_pos.mpr (primitive_det_ne (hSource _ hx).1 (hSource _ hy).1 (hSource _ hx).2 hne))
        (hCap _ hx _ hy)
    _ = _ := by rw [sum_const, nsmul_eq_mul, eqOff]; simp only [Nat.cast_id]; ac_rfl

/-- Brown's actual rational source box meets the source-pair hypotheses
when the prime shell floor exceeds the cube-root of the determinant cap. -/
theorem physical_box_ordered_source_pair_budget {q₀ y M V Q r : ℕ} (root : ZMod q₀)
    (primes : Finset ℕ) (bad : ℕ → Finset ℕ) {m : ℕ}
    (hPrime : ∀ q ∈ primes, q.Prime ∧ m < q)
    (hBad : ∀ q ∈ primes, ∀ s ∈ bad q, s < q) (hScale : V^2 < (m + 1)^3) :
    let S := childBox q₀ y M V Q r root
    (∑ q ∈ primes, ∑ s ∈ bad q, (fibre S q s).card * ((fibre S q s).card - 1)) ≤
      2 * S.card * (S.card - 1) := by
  intro S
  have data (x : ℕ × ℕ) (hx : x ∈ S) :
      x.1.Coprime x.2 ∧ 0 < x.2 ∧ x.1 ≤ V ∧ x.2 ≤ V := by
    obtain ⟨mem, _, _, _, _, cop, _⟩ := mem_filter.mp
      (show x ∈ childBox q₀ y M V Q r root from hx)
    obtain ⟨ha, hb⟩ := mem_product.mp mem
    exact ⟨cop, (denominatorData hb).1.pos, (mem_range.mp ha).le, denominatorLe hb⟩
  apply ordered_source_pair_budget S primes bad hPrime hBad
    (fun x hx => ⟨(data x hx).1, (data x hx).2.1⟩)
  intro x hx z hz
  have upper (u v : ℕ × ℕ) (hu : u ∈ S) (hv : v ∈ S) :
      (u.1 : ℤ) * v.2 ≤ (V : ℤ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (data u hu).2.2.1 (data v hv).2.2.2
  have h : |sourceDet x z| ≤ (V : ℤ)^2 := by
    unfold sourceDet
    rw [abs_le]
    constructor <;> linarith only [upper x z hx hz, upper z x hz hx,
      show 0 ≤ (x.1 : ℤ) * z.2 by positivity, show 0 ≤ (z.1 : ℤ) * x.2 by positivity]
  rw [Int.abs_eq_natAbs] at h
  exact lt_of_le_of_lt (by exact_mod_cast h) hScale

end Link1DeterminantPairs

#print axioms Link1DeterminantPairs.at_most_two_primes
#print axioms Link1DeterminantPairs.ordered_source_pair_budget
#print axioms Link1DeterminantPairs.physical_box_ordered_source_pair_budget
