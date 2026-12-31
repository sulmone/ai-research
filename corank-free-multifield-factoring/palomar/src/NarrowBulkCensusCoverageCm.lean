/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandRationalCarrierCm
public import Wave3GPhysicalSourceObs
public import FifthChildRationalPopulation
import all FifthChildRationalPopulation

@[expose] public section

/-! Cover all marked bulk witnesses with two unmarked strip censuses.
An eligible marked norm also passes the full upper smoothness screen. -/
noncomputable section
namespace NarrowBulkCensusCoverageCm

open Finset FifthIncoming
open FifthChildRationalPopulation (rawBox)
open SmoothIntervals (smooth)

set_option maxRecDepth 25000
set_option maxHeartbeats 4100000

theorem covers {q y M V Q r : ℕ} {s : ZMod q} (wide : 4≤V) {v : ℕ×ℕ}
    (witness : v ∈ childBox q y M V Q r s) :
    (v ∈ rawBox 2 M V Q r 0 ∨ v ∈ rawBox 2 M V Q r 1) ∧
      smooth y (r*v.2-Q*v.1) := by
  obtain ⟨shape,pos,low,high,small,primitive,marked⟩ := mem_filter.mp witness
  obtain ⟨av,bv⟩ := mem_product.mp shape
  obtain ⟨span,prime⟩ := mem_filter.mp bv
  have large := (mem_Ioc.mp span).1
  have noTwo : ¬ 2 ∣ v.2 := by
    intro dvd
    have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp dvd
    omega
  have nonzero : (v.2 : ZMod 2) ≠ 0 :=
    fun h => noTwo ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have one : (v.2 : ZMod 2)=1 := (BitYSparseCode.bits_cases _).resolve_left nonzero
  have mem (label : ZMod 2) (id : (v.1:ZMod 2)=label) : v ∈ rawBox 2 M V Q r label := by
    exact mem_filter.mpr ⟨mem_product.mpr ⟨av,span⟩,pos,low,high,
      (id.trans (mul_one label).symm).trans (by rw [one]),noTwo⟩
  exact ⟨(BitYSparseCode.bits_cases (v.1:ZMod 2)).imp (mem 0) (mem 1),small⟩

theorem full_smooth {lo hi q n : ℕ} (window : lo≤hi) (prime : q.Prime) (bounded : q≤hi)
    (hit : ScalarPopulations.hit lo q n) : smooth hi n := by
  obtain ⟨dvd,cofactor⟩ := hit
  have exact := Nat.mul_div_cancel' dvd
  rw [←exact]
  apply Nat.mem_smoothNumbers'.mpr
  intro p primeP found
  rcases (primeP.dvd_mul.mp found) with left | right
  · have eq := (Nat.prime_dvd_prime_iff_eq primeP prime).mp left
    exact Nat.lt_succ_iff.mpr (eq.symm ▸ bounded)
  · exact (Nat.mem_smoothNumbers'.mp cofactor p primeP right).trans_le (Nat.succ_le_succ window)

theorem marked_from_full {lo hi q n : ℕ} {fs : SmallPart.Factors}
    (marked : ScalarPopulations.hit lo q n) (qPrime : q.Prime)
    (reported : FifthPrintedGateWiring.accepts hi n fs) :
    ∃ e, (q,e) ∈ fs ∧ 0<e := by
  have legal := reported.2.1
  have value := reported.2.2
  have seen : q ∣ SmallPart.value fs := value.symm ▸ marked.1
  clear reported value marked
  induction fs with
  | nil =>
    have impossible := Nat.eq_one_of_dvd_one seen
    exact (qPrime.ne_one impossible).elim
  | cons a tail ih =>
    have prime := (legal a List.mem_cons_self).1
    have multiplicity := (legal a List.mem_cons_self).2.2
    change q ∣ a.1^a.2*SmallPart.value tail at seen
    rcases qPrime.dvd_mul.mp seen with head | rest
    · have power := qPrime.dvd_of_dvd_pow head
      have eq := (Nat.prime_dvd_prime_iff_eq qPrime prime).mp power
      exact ⟨a.2,eq ▸ List.mem_cons_self,multiplicity⟩
    · obtain ⟨e,mem,pos⟩ := ih (fun z h => legal z (List.mem_cons_of_mem _ h)) rest
      exact ⟨e,List.mem_cons_of_mem _ mem,pos⟩

end NarrowBulkCensusCoverageCm

#print axioms NarrowBulkCensusCoverageCm.covers
#print axioms NarrowBulkCensusCoverageCm.full_smooth
#print axioms NarrowBulkCensusCoverageCm.marked_from_full
