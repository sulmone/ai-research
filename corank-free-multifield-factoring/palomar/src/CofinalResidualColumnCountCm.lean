/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPhysicalIdealCoverCm
public import CofinalTypedTerminalAtomCm

@[expose] public section

/-! Count residual keys once across each reached field. A bad prime
uses its actual roots and a possible zero slope. Probe keys use the
finite index range of the resident book. -/
noncomputable section
namespace CofinalResidualColumnCountCm

open Finset Polynomial Filter
open Wave3GCRTParityLabels (Column code)
open CofinalPhysicalIdealCoverCm (exceptional)
open CofinalSparseTerminalCoverCm (ideals ideal_count)
open SparseParityRuns (Entry)
open BitYBackend (Rate Cost)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 35500
set_option maxHeartbeats 7500000

def probes (field n : ℕ) : Finset ℕ := (Finset.range n).image (fun j=>code (.character field j))

theorem probe_mem {field n j : ℕ} (atIndex : j<n) :
    code (.character field j)∈probes field n :=
  Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr atIndex,rfl⟩

theorem direct_probes (r : MainTerminalCharacterCm.Input) {e : Entry Column}
    (found : e∈MainTerminalCharacterCm.characters r) :
    code e.1∈probes r.source.key.occurrence r.source.count := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp found
  exact probe_mem i.isLt

theorem corrected_probe (r : CorrectedArchiveFrameCm.Request) {field j : ℕ} {e : ZMod 2}
    (found : (.character field j,e)∈(CorrectedArchiveFrameCm.request r).other) :
    code (.character field j)∈probes r.archive.field r.count := by
  obtain ⟨x,mem,lift⟩ := List.mem_filterMap.mp found
  change x∈BandArchiveIdealParityCm.ideals r.archive ++ BandArchiveCharacterParityCm.characters r at mem
  rcases List.mem_append.mp mem with ideal|character
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp ideal
    cases lift
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp character
    have same : (Column.character r.archive.field i.val, BandArchiveCharacterParityCm.value r i)=
        (.character field j,e) := Option.some.inj lift
    have first := congrArg Prod.fst same
    have fieldEq : r.archive.field = field := by
      have := congrArg (fun c : Column => match c with | .character f _ => f | _ => 0) first
      simpa using this
    have indexEq : i.val = j := by
      have := congrArg (fun c : Column => match c with | .character _ k => k | _ => 0) first
      simpa using this
    subst fieldEq
    rw [←indexEq]
    exact probe_mem i.isLt

theorem probe_count (field n : ℕ) : (probes field n).card ≤ n :=
  Finset.card_image_le.trans_eq (Finset.card_range n)

def extra (field : ℕ) (f : ℤ[X]) (bad : ℤ) (count : ℕ) : Finset ℕ :=
  insert (code (.denominator field)) (probes field count ∪ exceptional field f bad)

theorem extra_count (field : ℕ) (f : ℤ[X]) (bad : ℤ) (count : ℕ) (valid : bad≠0) :
    (extra field f bad count).card ≤ count+(f.natDegree+1)*bad.natAbs.size+1 := by
  unfold extra
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (probe_count field count) (CofinalPhysicalIdealCoverCm.exceptional_count field f bad valid))) 1)

def narrow (field : ℕ) (f : ℤ[X]) (bad : ℤ) (maxPrime count : ℕ) : Finset ℕ :=
  ideals field f maxPrime ∪ extra field f bad count

private theorem prime_count (Y : ℕ) : Nat.primeCounting Y ≤ Y := by
  rw [←Nat.primesLE_card_eq_primeCounting]
  have inside : Nat.primesLE Y⊆Finset.Icc 1 Y := by
    intro p hp
    obtain ⟨top,prime⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨prime.one_le,top⟩
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using Finset.card_le_card inside

theorem narrow_count (field : ℕ) (f : ℤ[X]) (bad : ℤ) (maxPrime count : ℕ) (valid : bad≠0) :
    (narrow field f bad maxPrime count).card≤
      f.natDegree*maxPrime+(count+(f.natDegree+1)*bad.natAbs.size+1) :=
  (Finset.card_union_le _ _).trans
    (Nat.add_le_add ((ideal_count field f maxPrime).trans
      (Nat.mul_le_mul_left _ (prime_count maxPrime))) (extra_count field f bad count valid))

def reserved : Finset ℕ := {0,code .sign}

theorem reserved_count : reserved.card≤2 := by
  unfold reserved
  exact (Finset.card_insert_le _ _).trans (by simp)

def residual (first second : Finset ℕ) (fields : Finset ℕ) (auxiliary : ℕ→Finset ℕ) : Finset ℕ :=
  reserved ∪ (first ∪ (second ∪ fields.biUnion auxiliary))

theorem residual_count (first second : Finset ℕ) (fields : Finset ℕ) (auxiliary : ℕ→Finset ℕ)
    (room : ℕ) (small : ∀ i∈fields,(auxiliary i).card ≤ room) :
    (residual first second fields auxiliary).card≤2+first.card+second.card+fields.card*room := by
  have aux : (fields.biUnion auxiliary).card ≤ fields.card*room := by
    apply (Finset.card_biUnion_le ..).trans
    have sumBound : (∑ i ∈ fields, (auxiliary i).card) ≤ ∑ _i ∈ fields, room :=
      Finset.sum_le_sum small
    rw [Finset.sum_const, nsmul_eq_mul] at sumBound
    exact sumBound
  have two := (Finset.card_union_le second (fields.biUnion auxiliary)).trans
    (Nat.add_le_add_left aux _)
  have one := (Finset.card_union_le first (second ∪ fields.biUnion auxiliary)).trans (Nat.add_le_add_left two _)
  unfold residual
  exact (Finset.card_union_le _ _).trans
    ((Nat.add_le_add reserved_count one).trans_eq (by omega))

/-- Numerical counters may be measured directly from the reached
field archive. A strict rate reserve is needed only for the product
of the kept field count and its per-field smoothness envelope. -/
theorem rate {X : ℕ→Type} {a b : ℝ} {others n d y bad probes terminal : Cost X}
    (fields : Rate a n) (degree : Rate 0 d) (alphabet : Rate b y)
    (badBits : Rate 0 bad) (probeCount : Rate 0 probes) (terminalRoom : Rate 0 terminal)
    (size : ∀ᶠ N : ℕ in atTop,∀ x,
      others N x≤2+terminal N x+
        n N x*(d N x*y N x+(probes N x+(d N x+1)*bad N x+1))) :
    Rate (a+b) others := by
  have ordinary := degree.left alphabet
  have localExtra := (probeCount.add ((degree.add (.c 1)).left badBits)).add (.c 1)
  have localTotal := ordinary.add (localExtra.widen alphabet.sign)
  have bulk := fields.mul localTotal
  have prefixRoom := ((Rate.c 2).add terminalRoom).widen bulk.sign
  exact (prefixRoom.add bulk).mono size

end CofinalResidualColumnCountCm

#print axioms CofinalResidualColumnCountCm.direct_probes
#print axioms CofinalResidualColumnCountCm.corrected_probe
#print axioms CofinalResidualColumnCountCm.residual_count
#print axioms CofinalResidualColumnCountCm.rate
