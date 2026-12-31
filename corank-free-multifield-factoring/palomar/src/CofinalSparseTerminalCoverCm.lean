/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalFormedSparseQuotaCm
public import ProbeRootEnumeration
public import Mathlib.NumberTheory.PrimeCounting
import all ProbeRootEnumeration

@[expose] public section

/-! Count only roots over actual rational primes in each terminal
field's support. Other represented flags have a separate bound. -/

noncomputable section
namespace CofinalSparseTerminalCoverCm

open Finset Polynomial
open SignedCertificates (Probe)
open Wave3GCRTParityLabels (code)
open CofinalFormedSparseQuotaCm (Cover)
open ExpandedLedgerSurveyCm (Record)
open LatePrivateCutoffs (units)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 5300000

def idealCode {f : ℤ[X]} (field : ℕ) (q : Probe f) :=
  code (.ideal field (RetainedColumnCodes.label ⟨q.p, q.r⟩))

def ideals (field : ℕ) (f : ℤ[X]) (Y : ℕ) : Finset ℕ :=
  (Nat.primesLE Y).biUnion (fun p => (ProbeRootEnumeration.roots f p).toFinset.image (idealCode field))

def rational (Y : ℕ) : Finset ℕ := (Nat.primesLE Y).image (fun p => code (.prime p))

def terminal (field : ℕ) (f : ℤ[X]) (Y : ℕ) : Finset ℕ := ideals field f Y ∪ rational Y

theorem ideal_mem {f : ℤ[X]} (field Y : ℕ) (q : Probe f) (small : q.p ≤ Y)
    (leading : (f.leadingCoeff : ZMod q.p) ≠ 0) :
    idealCode field q ∈ terminal field f Y :=
  mem_union_left _ (mem_biUnion.mpr ⟨q.p, Nat.mem_primesLE.mpr ⟨small, q.prime⟩,
    mem_image.mpr ⟨q, List.mem_toFinset.mpr (ProbeRootEnumeration.complete_of_leading_unit f q leading), rfl⟩⟩)

theorem prime_mem (f : ℤ[X]) (field Y p : ℕ) (small : p ≤ Y) (prime : p.Prime) :
    code (.prime p) ∈ terminal field f Y :=
  mem_union_right _ (mem_image.mpr ⟨p, Nat.mem_primesLE.mpr ⟨small, prime⟩, rfl⟩)

theorem ideal_count (field : ℕ) (f : ℤ[X]) (Y : ℕ) :
    (ideals field f Y).card ≤ f.natDegree * Nat.primeCounting Y := by
  apply (card_biUnion_le ..).trans
  have each (p : ℕ) : ((ProbeRootEnumeration.roots f p).toFinset.image (idealCode field)).card ≤ f.natDegree :=
    card_image_le.trans ((List.toFinset_card_le _).trans (ProbeRootEnumeration.length_le_degree f p))
  simpa only [sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting, Nat.mul_comm, Nat.cast_id] using
    (sum_le_sum (s := Nat.primesLE Y) (fun p _ => each p))

theorem count (field : ℕ) (f : ℤ[X]) (Y d : ℕ) (degree : f.natDegree ≤ d) :
    (terminal field f Y).card ≤ (d + 1) * Nat.primeCounting Y := by
  have roots := (ideal_count field f Y).trans (Nat.mul_le_mul_right (Nat.primeCounting Y) degree)
  have primes : (rational Y).card ≤ Nat.primeCounting Y := card_image_le.trans_eq (Nat.primesLE_card_eq_primeCounting Y)
  exact (card_union_le _ _).trans (by rw [Nat.add_mul, Nat.one_mul]; exact add_le_add roots primes)

def cover {rs : List Record} (main wide : ℤ[X]) (Y : ℕ) (other : Finset ℕ) (marker : 0 ∈ other)
    (nonzero : ∀ r ∈ rs, ∀ k, SparseParityRuns.weight id k r.expanded.terms ≠ 0 →
      k ∈ terminal 0 main Y ∨ k ∈ terminal 1 wide Y ∨ k ∈ other) : Cover rs :=
  ⟨terminal 0 main Y, terminal 1 wide Y, other, marker, nonzero⟩

theorem covers_count {N : ℕ} {B : ℚ} {δ wideDegree : ℝ} {rs : List Record} (main wide : ℤ[X])
    (other : Finset ℕ) (marker : 0 ∈ other)
    (nonzero : ∀ r ∈ rs, ∀ k, SparseParityRuns.weight id k r.expanded.terms ≠ 0 →
      k ∈ terminal 0 main (units B N) ∨ k ∈ terminal 1 wide (units B N) ∨ k ∈ other)
    (mainBound : main.natDegree ≤ ActualFieldDegree.degree δ N)
    (wideBound : wide.natDegree ≤ ActualFieldDegree.degree wideDegree N) :
    (cover main wide (units B N) other marker nonzero).main.card ≤ CofinalColumnVolumeCm.terminal δ B N ∧
    (cover main wide (units B N) other marker nonzero).wide.card ≤ CofinalColumnVolumeCm.terminal wideDegree B N :=
  ⟨count 0 main _ _ mainBound, count 1 wide _ _ wideBound⟩

end CofinalSparseTerminalCoverCm

#print axioms CofinalSparseTerminalCoverCm.ideal_mem
#print axioms CofinalSparseTerminalCoverCm.count
#print axioms CofinalSparseTerminalCoverCm.covers_count
