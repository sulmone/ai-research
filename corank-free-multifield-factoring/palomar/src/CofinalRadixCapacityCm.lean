/- SPDX-License-Identifier: Apache-2.0 -/
module

public import DescendantInstalledRadixMaskCm
public import PrivateRadixQueriesCm
public import CofinalMeasuredRadixWidthCm
public import WideMainDemandCm

@[expose] public section

/-! State the exact numerical capacity at the radix reader. Prime
magnitudes and ticket population do not substitute for a bound on
serialized per-row request widths. -/
noncomputable section
namespace CofinalRadixCapacityCm

open BitTape BitXCode BitTape.Packing
open PrivateRadixQueriesCm (keys rowKeys primeKey boundaryKey)

set_option autoImplicit false
set_option maxRecDepth 25500
set_option maxHeartbeats 3200000

theorem ticket_count (rs : List (List ℕ)) (base : ℕ) :
    (keys rs base).length=(rs.map List.length).sum+rs.length := by
  induction rs generalizing base with
  | nil=>rfl
  | cons r rs ih =>
    rw [PrivateRadixQueriesCm.keys_cons,List.length_append,ih]
    simp only [rowKeys,List.length_append,List.length_map,List.length_cons,List.length_nil,List.map_cons,List.sum_cons]
    omega

theorem origin (rs : List (List ℕ)) (base x : ℕ) (hit : x∈keys rs base) :
    (∃ r∈rs,∃ p∈r,x=primeKey p) ∨ (∃ i<base+rs.length,x=boundaryKey i) := by
  induction rs generalizing base with
  | nil=>cases hit
  | cons r rs ih =>
    rw [PrivateRadixQueriesCm.keys_cons] at hit
    rcases List.mem_append.mp hit with front|later
    · rcases List.mem_append.mp front with prime|index
      · obtain ⟨p,mem,eq⟩ := List.mem_map.mp prime
        exact Or.inl ⟨r,List.mem_cons_self,p,mem,eq.symm⟩
      · have same : x=boundaryKey base := List.mem_singleton.mp index
        exact Or.inr ⟨base,by simp only [List.length_cons]; omega,same⟩
    · rcases ih (base+1) later with narrow|boundary
      · obtain ⟨row,mem,p,prime,eq⟩ := narrow
        exact Or.inl ⟨row,List.mem_cons_of_mem _ mem,p,prime,eq⟩
      · obtain ⟨i,le,eq⟩ := boundary
        exact Or.inr ⟨i,by simp only [List.length_cons]; omega,eq⟩

structure Fit (N M : ℕ) (rs : List (List ℕ)) (certs : List PrivateCompletionMaskCm.Certificate) : Prop where
  rowWidth : Survey.largest rs ≤ N.size
  numericWidth : N.size ≤ M
  queries : ∀ v∈keys rs 0,v<2^N.size
  tickets : (keys rs 0).length≤2^N.size
  certificates : ∀ c∈certs,primeKey c.1<2^N.size ∧ TreeIO.width (PrivateCompletionDictionaryCm.record c)≤M

theorem fit (N M P : ℕ) (rs : List (List ℕ)) (certs : List PrivateCompletionMaskCm.Certificate)
    (perRow : ∀ row∈rs,Survey.wr row≤N.size) (numeric : N.size≤M)
    (scale : 2*P+1≤N) (boundaries : 2*rs.length≤N)
    (population : (rs.map List.length).sum+rs.length≤N)
    (primes : ∀ row∈rs,∀ p∈row,p≤P)
    (certified : ∀ c∈certs,c.1≤P ∧ TreeIO.width (PrivateCompletionDictionaryCm.record c)≤M) :
    Fit N M rs certs := by
  have large := Nat.lt_size_self N
  have prime (p : ℕ) (bp : p≤P) : primeKey p<2^N.size := by
    have small : primeKey p≤N := by unfold primeKey; omega
    exact small.trans_lt large
  refine ⟨Survey.largest_le.mpr perRow,numeric,?_,?_,?_⟩
  · intro v hit
    rcases origin rs 0 v hit with available|boundary
    · obtain ⟨row,mem,p,listed,rfl⟩ := available
      exact prime p (primes row mem p listed)
    · obtain ⟨i,le,rfl⟩ := boundary
      have small : boundaryKey i≤N := by unfold boundaryKey; omega
      exact small.trans_lt large
  · rw [ticket_count]
    exact population.trans large.le
  · intro c inList
    have known := certified c inList
    exact ⟨prime c.1 known.1,known.2⟩

/-- With the measured row width in the radix controls, no hypothesis
`Survey.largest rs ≤ N.size` is needed. The modulus-width capacity
for keys and tickets remains a sufficient numerical envelope. -/
theorem measured_fit (N M P : ℕ) (rs : List (List ℕ)) (certs : List PrivateCompletionMaskCm.Certificate)
    (info : Survey.Before.Info) (exactWidth : info.d=Survey.largest rs)
    (rowEnvelope : info.d≤M) (numeric : N.size≤M)
    (primeEnvelope : 2*P+1≤N) (boundaries : 2*rs.length≤N)
    (population : (rs.map List.length).sum+rs.length≤N)
    (primes : ∀ row∈rs,∀ p∈row,p≤P)
    (certified : ∀ c∈certs,c.1≤P ∧ TreeIO.width (PrivateCompletionDictionaryCm.record c)≤M) :
    let w := CofinalMeasuredRadixWidthCm.chosen ⟨info,N.size⟩
    Survey.largest rs≤w ∧ w≤M ∧
      (∀ v∈keys rs 0,v<2^w) ∧ (keys rs 0).length≤2^w ∧
      ∀ c∈certs,primeKey c.1<2^w ∧ TreeIO.width (PrivateCompletionDictionaryCm.record c)≤M := by
  intro w
  have bits : N.size≤w := le_max_right _ _
  have exponent : 2^N.size≤2^w := Nat.pow_le_pow_right (by decide) bits
  have large := (Nat.lt_size_self N).trans_le exponent
  have prime (p : ℕ) (hp : p≤P) : primeKey p<2^w := by
    have small : primeKey p≤N := by unfold primeKey; omega
    exact small.trans_lt large
  refine ⟨exactWidth ▸ (show info.d≤w from le_max_left _ _),max_le rowEnvelope numeric,?_,?_,?_⟩
  · intro v hit
    rcases origin rs 0 v hit with used|boundary
    · obtain ⟨row,mem,p,listed,rfl⟩ := used
      exact prime _ (primes row mem p listed)
    · obtain ⟨i,le,rfl⟩ := boundary
      have small : boundaryKey i≤N := by unfold boundaryKey; omega
      exact small.trans_lt large
  · rw [ticket_count]
    exact population.trans large.le
  · intro c mem
    exact ⟨prime _ (certified c mem).1,(certified c mem).2⟩

theorem measured_envelope {N : ℕ} (lower upper limit : ℕ)
    (rs : List (CappedPrivateDescendantDemandCm.Record N)) (size : N.size ≤ limit)
    (localFit : ∀ r∈rs,Survey.wr (HistoryDemandSurveyCm.mainKeys lower upper r)≤limit) :
    CofinalMeasuredRadixWidthCm.chosen ⟨WideMainDemandCm.info lower upper rs,N.size⟩≤limit := by
  apply max_le _ size
  apply Survey.largest_le.mpr
  intro tags mem
  obtain ⟨r,present,rfl⟩ := List.mem_map.mp mem
  exact localFit r present

end CofinalRadixCapacityCm

#print axioms CofinalRadixCapacityCm.ticket_count
#print axioms CofinalRadixCapacityCm.fit
#print axioms CofinalRadixCapacityCm.measured_fit
#print axioms CofinalRadixCapacityCm.measured_envelope
