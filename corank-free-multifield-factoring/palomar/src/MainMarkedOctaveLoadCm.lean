/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOrdinaryClosedCm
public import AuxiliaryActualIncidence
public import Wave3GMainRetimedLoadDebit
import all AuxiliaryActualIncidence

@[expose] public section

/-! The weighted cofactor incidences at an actual Main marked child
are bounded by the reached complete-band count on that same field. -/
noncomputable section
namespace MainMarkedOctaveLoadCm

open Finset Filter Real FifthIncoming FifthIncomingPublic
open FieldIncidences (Point incoming)
open MainParentChildIncidences (carrier tapeForm onMark)
open OriginalMainCalibration (Mode)
open OriginalFieldLaw
open PhysicalPointTest
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 6500000

def load {n q : ℕ} (y M V Y P Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (s : ZMod q) (xs : List (Option ℤ)) (w : ℕ→ℝ) : ℝ :=
  ∑ p∈CompleteBandMoment.band P,∑ t∈range p,w p*
    (FieldIncidences.X (tapeForm Q r f xs) (carrier y M V Q r) Y p t q s.val:ℝ)

def count {n q e : ℕ} (y M V Q r : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q)
    (xs : List (Option ℤ)) (o : Request e) : ℝ :=
  ∑v∈childBox q y M V Q r s,
    (test o).read (FifthChildPointCase.value q Q r f v (PhysicalFiniteSampler.decode (n+2) xs))

theorem nonnegative {n q : ℕ} (y M V Y P Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (s : ZMod q) (xs : List (Option ℤ)) (w : ℕ→ℝ) (w0 : ∀ p∈CompleteBandMoment.band P,0≤w p) :
    0≤load y M V Y P Q r f s xs w :=
  sum_nonneg (fun p hp => sum_nonneg (fun _ _ => mul_nonneg (w0 p hp) (Nat.cast_nonneg _)))

theorem envelope {n q y M V Q r e e' P : ℕ} [Fact q.Prime]
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (s : ZMod q)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    (root : FieldIncidences.isRoot (tapeForm Q r f xs) q s.val)
    (lo : 2^e'≤P) (hi : 2*P≤2^e) (w : ℕ→ℝ) (C : ℝ) (C0 : 0≤C)
    (cap : ∀ p∈CompleteBandMoment.band P,w p≤C) :
    let o : Mode e e' 1 (by norm_num) := .octave P (fun _=>1) lo hi (fun _ _=>⟨le_rfl,le_rfl⟩)
    load y M V (2^e') P Q r f s xs w ≤ C*count y M V Q r f s xs o.ask := by
  intro o
  let F := tapeForm Q r f xs
  let S := carrier y M V Q r
  let I := fun p t => (FieldIncidences.X F S (2^e') p t q s.val:ℝ)
  have box : childBox q y M V Q r s = incoming F S q s.val := MainParentActualCandidates.box s F hQ hr root
  have pay : (∑p∈CompleteBandMoment.band P,∑t∈range p,I p t)≤count y M V Q r f s xs o.ask := by
    have h := FieldIncidences.incomingBand F S (CompleteBandMoment.band P) (2^e') q s.val
      (fun _ => (1:ℝ)) (fun _ hp => (mem_filter.mp hp).2.pos) (fun _ _ => (by norm_num : (0:ℝ)≤1))
    simp only [one_mul] at h
    apply h.trans_eq
    unfold count
    rw [box]
    apply sum_congr rfl
    intro v hv
    have cofactor := AuxiliaryActualIncidence.nativeValue f xs v (mem_filter.mp hv).2.2.2
    rw [cofactor]
    rfl
  unfold load
  calc
    _ ≤ ∑ p∈CompleteBandMoment.band P,∑t∈range p,C*I p t :=
      sum_le_sum (fun p hp => sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_right (cap p hp) (Nat.cast_nonneg _)))
    _ = C*(∑p∈CompleteBandMoment.band P,∑t∈range p,I p t) := by simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left pay C0

theorem pointwise_square {n q y M V Q r e e' P : ℕ} [Fact q.Prime]
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (s : ZMod q)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    (root : FieldIncidences.isRoot (tapeForm Q r f xs) q s.val)
    (lo : 2^e'≤P) (hi : 2*P≤2^e) (w : ℕ→ℝ) (C : ℝ) (C0 : 0≤C)
    (weights : ∀ p∈CompleteBandMoment.band P,0≤w p) (cap : ∀ p∈CompleteBandMoment.band P,w p≤C) :
    let o : Mode e e' 1 (by norm_num) := .octave P (fun _=>1) lo hi (fun _ _=>⟨le_rfl,le_rfl⟩)
    (load y M V (2^e') P Q r f s xs w)^2 ≤ C^2*(count y M V Q r f s xs o.ask)^2 := by
  intro o
  exact (pow_le_pow_left₀ (nonnegative y M V (2^e') P Q r f s xs w weights)
    (envelope f xs s hQ hr root lo hi w C C0 cap) 2).trans_eq (mul_pow C _ 2)

end MainMarkedOctaveLoadCm

#print axioms MainMarkedOctaveLoadCm.envelope
#print axioms MainMarkedOctaveLoadCm.pointwise_square
